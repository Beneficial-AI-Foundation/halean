#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["pyyaml", "websockets>=13", "tzdata"]
# ///
"""Thin, unverified I/O shell between Home Assistant and the Lean engine.

  HA (WebSocket API) --state_changed / events--> bridge --JSON lines--> halean
  HA <--call_service / fire_event---------------- bridge <--batches----- halean

Everything that decides *what* to do lives in the Lean engine. This file only
moves messages, stamps them with the current time and translates errors.

Usage:
  export HA_URL=ws://homeassistant.local:8123/api/websocket
  export HA_TOKEN=<long-lived access token>
  uv run bridge/bridge.py path/to/automations.yaml [--scripts scripts.yaml] [--dry-run]
                          [--status-entity input_text.x]

--status-entity makes the engine's activity visible inside HA: the entity's
value is set to each run the engine starts (numbered), and to warnings, so
its history in the logbook is a feed of what the engine did. This is display
only; it never feeds back into the engine's decisions.

Automations the engine does not support are reported and left to HA. For the
ones it runs, turn the HA copy off (automation.turn_off) so they don't run twice.
The bridge itself leaves two kinds in HA (they are reported like the others):
an automation with `initial_state`, because HA sets its own copy on or off
again at every start, and one with a webhook trigger (see below).

HA_TOKEN must belong to an admin user: HA lets only admins subscribe to all
events. If HA refuses the subscription the bridge stops with an error.

When HA cannot be reached, or the connection to it closes (HA restarts on
every update), the bridge keeps trying to connect again, waiting 1 s, 2 s, ...
up to 30 s between tries, and then starts over with a new engine and HA's
current states. If HA is still starting when it connects, it waits for HA to
finish (`homeassistant_started`), as HA's own automations do. It exits only on
an error that trying again cannot fix (a refused token, a refused
subscription, an engine that rejects the configuration).

Times are in HA's time zone (`time_zone` of its configuration), not in the
zone of the machine the bridge runs on.

MQTT triggers are fed through HA's MQTT connection: the bridge subscribes with
`mqtt/subscribe` (needs an admin token). Webhook triggers cannot be fed: HA
receives the HTTP request itself and its WebSocket API does not pass it on, so
an automation or script with a webhook trigger stays in HA.

--scripts runs scripts.yaml in the same engine (halean-script): the engine's
automations then call these scripts, not HA's. HA's WebSocket API cannot
register services, so HA itself (the UI, its own automations) cannot call
them; remove the scripts HALean runs from HA's scripts.yaml. Their entity
states (on/off, last_triggered, current, ...) are written to HA over its REST
API (POST /api/states/<entity_id> at HA_REST_URL, by default HA_URL's host),
so they show up in HA as plain states.
"""

from __future__ import annotations

import argparse
import asyncio
import itertools
import json
import logging
import os
import sys
import time
import urllib.parse
import urllib.request
from datetime import UTC, datetime, timedelta, tzinfo
from pathlib import Path
from zoneinfo import ZoneInfo

import websockets

from protocol import is_placeholder_refusal, label, protocol_automations, protocol_scripts
import yaml

ROOT = Path(__file__).resolve().parent.parent


def _default_exe(name: str) -> Path:
    """bin/ of a release download, else the lake build output of a checkout."""
    for d in (ROOT / "bin", ROOT / "LEAN" / ".lake" / "build" / "bin"):
        for p in (d / name, d / f"{name}.exe"):
            if p.exists():
                return p
    return ROOT / "LEAN" / ".lake" / "build" / "bin" / name


ENGINE = Path(os.environ.get("HALEAN_ENGINE") or _default_exe("halean-automation"))
# automations and scripts in one engine (--scripts)
SCRIPT_ENGINE = Path(os.environ.get("HALEAN_SCRIPT_ENGINE") or _default_exe("halean-script"))
_LOG = logging.getLogger("halean.bridge")

# HA WebSocket error codes -> engine ErrKind (see SRC/LEAN/CODE/HALean/Automation/Script.lean
# `ErrKind`). `invalid` stands for script.py's CONFIGURATION_ERRORS, which
# `continue_on_error` never swallows: probatio.Invalid (`invalid_format`) and
# ServiceNotFound (`not_found`: the called service does not exist).
ERROR_KIND = {
    "invalid_format": "invalid",
    "not_found": "invalid",
    "home_assistant_error": "ha_error",
    "service_validation_error": "ha_error",
    "unauthorized": "ha_error",
}

# Configuration errors HA reports with another code, told apart by the
# translation key: `_async_step_call_service` raises probatio.Invalid before
# calling a service whose response support doesn't match the step (the
# WebSocket API reports the same mismatch with the first two keys), and a
# ServiceNotFound raised by a service the called one calls is reported as
# `home_assistant_error` / `child_service_not_found`; in a script run it is
# still a ServiceNotFound.
INVALID_TRANSLATION_KEYS = {"service_does_not_support_response", "service_lacks_response_request",
                            "child_service_not_found"}


class HAClosed(Exception):
    """Home Assistant closed the connection."""


class Lost(Exception):
    """Home Assistant could not be reached, or the connection to it closed:
    `main` connects again. `started`: the engine was running by then."""

    def __init__(self, message: str, started: bool = False) -> None:
        super().__init__(message)
        self.started = started


# seconds between two tries to connect: doubled after each failed try, back
# to the first value once the engine has started
RETRY_FIRST, RETRY_MAX = 1, 30


# Home Assistant's time zone (`use_time_zone`); None: this machine's zone
_ZONE: tzinfo | None = None


def use_time_zone(name) -> None:
    """Use Home Assistant's configured time zone for the UTC offset the engine
    gets with every input. A `time` trigger at 07:00 means 07:00 there, not on
    the machine the bridge runs on (a server or container is often on UTC)."""
    global _ZONE
    if not isinstance(name, str) or not name:
        _LOG.warning("Home Assistant did not report its time zone: using this machine's zone, "
                     "so times are wrong if the two differ")
        return
    try:
        _ZONE = ZoneInfo(name)
    except (OSError, ValueError) as e:  # ZoneInfoNotFoundError is a KeyError
        raise SystemExit(f"cannot use Home Assistant's time zone {name!r}: {e}") from None
    except KeyError:
        raise SystemExit(f"Home Assistant's time zone {name!r} is not in this machine's time zone "
                         "database: install the Python package `tzdata`") from None


def now_fields() -> dict:
    t = time.time()
    local = datetime.fromtimestamp(t, _ZONE) if _ZONE else datetime.fromtimestamp(t).astimezone()
    off = local.utcoffset()
    return {"now": int(t * 1000), "tz": int(off.total_seconds()) if off else 0}


def iso_ms(value: str | None) -> int:
    if not value:
        return 0
    return int(datetime.fromisoformat(value).timestamp() * 1000)


_EPOCH = datetime(1970, 1, 1, tzinfo=UTC)


def iso_us(value: str | None) -> int | None:
    """Exact microseconds since the epoch (templates print them)."""
    if not value:
        return None
    return (datetime.fromisoformat(value) - _EPOCH) // timedelta(microseconds=1)


def to_engine_state(s: dict | None) -> dict | None:
    if s is None:
        return None
    return {
        "entity_id": s["entity_id"],
        "state": s["state"],
        "attributes": s.get("attributes", {}),
        "last_changed": iso_ms(s.get("last_changed")),
        "last_changed_us": iso_us(s.get("last_changed")),
        "last_updated_us": iso_us(s.get("last_updated")),
    }


class Engine:
    """The Lean process. One request line in, one batch line out."""

    def __init__(self, path: Path = ENGINE) -> None:
        self.path = path
        self.proc: asyncio.subprocess.Process | None = None
        self.lock = asyncio.Lock()

    async def start(self) -> None:
        # one reply is one line, and the reply to `init` names every refused
        # automation with its reason: far more than asyncio's 64 KiB default
        self.proc = await asyncio.create_subprocess_exec(
            str(self.path), stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
            limit=1 << 30)

    async def stop(self) -> None:
        """Close the engine's pipes and wait for it, while the event loop is
        still running (otherwise Python warns about unclosed transports)."""
        proc, self.proc = self.proc, None
        if proc is None:
            return
        if proc.stdin and not proc.stdin.is_closing():
            proc.stdin.close()
        try:
            await asyncio.wait_for(proc.wait(), 2)
        except TimeoutError:
            proc.kill()
            await proc.wait()

    async def send(self, msg: dict, required: bool = False) -> list[dict]:
        """One input, the engine's commands back. An input the engine rejects
        is logged and gives no commands; with `required` (the `init`) it is an
        error, since nothing would be running."""
        assert self.proc and self.proc.stdin and self.proc.stdout
        async with self.lock:
            self.proc.stdin.write((json.dumps(msg) + "\n").encode())
            await self.proc.stdin.drain()
            line = await self.proc.stdout.readline()
        if not line:
            raise RuntimeError("engine exited")
        out = json.loads(line)
        if out.get("type") == "error":
            if required:
                raise SystemExit(f"the engine rejected '{msg.get('type')}', so nothing is running: "
                                 f"{out['message']}")
            _LOG.error("engine rejected input: %s", out["message"])
            return []
        return out["cmds"]


class Bridge:
    def __init__(self, ws, engine: Engine, dry_run: bool, status_entity: str | None = None) -> None:
        self.ws = ws
        self.status_entity = status_entity
        self.runs = 0
        self.engine = engine
        self.dry_run = dry_run
        self.ids = itertools.count(1)
        self.pending: dict[int, asyncio.Future] = {}
        # ids of our `mqtt/subscribe` subscriptions
        self.mqtt_ids: set[int] = set()
        self.closed = False
        self.tasks: set[asyncio.Task] = set()
        # Until the engine has its `init`, HA's events do not go to it. Those
        # that arrive before the result of `get_states` are dropped (the
        # states already include them); those after it wait in `backlog`.
        self.live = False
        self.states_id: int | None = None
        self.backlog: list[dict] | None = None
        # set at `homeassistant_started`, and when the connection closes
        self.ha_started = asyncio.Event()

    def spawn(self, coro) -> None:
        """Run `coro` in the background. The task is kept until it is done (the
        event loop holds tasks weakly), and a failure is logged; a request cut
        off because HA closed the connection is not, since `main` reports
        the close."""
        task = asyncio.create_task(coro)
        self.tasks.add(task)

        def done(t: asyncio.Task) -> None:
            self.tasks.discard(t)
            if not t.cancelled() and (err := t.exception()) is not None and not isinstance(
                    err, (HAClosed, websockets.exceptions.ConnectionClosed)):
                _LOG.error("background task failed", exc_info=err)

        task.add_done_callback(done)

    async def request(self, payload: dict) -> dict:
        if self.closed:
            raise HAClosed("Home Assistant closed it")
        msg_id = next(self.ids)
        fut = asyncio.get_running_loop().create_future()
        self.pending[msg_id] = fut
        await self.ws.send(json.dumps({"id": msg_id, **payload}))
        return await fut

    def announce(self, status: str) -> None:
        """Show engine activity in HA via the status entity. Fire and forget."""
        if not self.status_entity or self.dry_run:
            return
        self.spawn(self.request({"type": "call_service",
            "domain": self.status_entity.split(".")[0], "service": "set_value",
            "service_data": {"value": status[:255]},
            "target": {"entity_id": self.status_entity}}))

    async def handle_cmds(self, cmds: list[dict]) -> None:
        for c in cmds:
            kind = c["type"]
            if kind == "call_service":
                self.spawn(self.call_service(c))
            elif kind == "fire_event":
                if self.dry_run:
                    _LOG.info("[dry-run] fire_event %s %s", c["event_type"], c["data"])
                else:
                    # a task, not an await: this may run inside reader(), which
                    # is the coroutine that resolves the request's result
                    self.spawn(self.request({"type": "fire_event",
                        "event_type": c["event_type"], "event_data": c["data"]}))
            elif kind == "log":
                level = getattr(logging, c["level"].upper(), logging.INFO)
                _LOG.log(level, "%s", c["message"])
                if level >= logging.WARNING:
                    self.announce(f"{c['level']}: {c['message']}")
            elif kind == "automation_triggered":
                _LOG.info("triggered %s (%s)", c["name"], c["source"])
                self.runs += 1
                self.announce(f"#{self.runs} {c['name']}")
            elif kind == "unsupported":
                # after a `reload`; the refusals of the `init` are reported by `_start`
                _LOG.warning("%s stays in HA: %s", c["id"], c["reason"])
            elif kind == "set_state":
                # a script entity the engine owns (--scripts)
                if self.dry_run:
                    _LOG.info("[dry-run] set_state %s %s", c["entity_id"], c["state"])
                else:
                    self.spawn(self.set_state(c))
            elif kind == "call_done":
                pass  # answers to `call` inputs, which the bridge does not send

    async def set_state(self, c: dict) -> None:
        """Write a state over HA's REST API (the WebSocket API cannot)."""
        base = os.environ.get("HA_REST_URL")  # default: HA_URL's host, over http(s)
        if not base:
            u = urllib.parse.urlsplit(os.environ["HA_URL"])
            base = f"{'https' if u.scheme == 'wss' else 'http'}://{u.netloc}"
        url = f"{base.rstrip('/')}/api/states/{urllib.parse.quote(c['entity_id'])}"
        body = json.dumps({"state": c["state"], "attributes": c["attributes"]}).encode()
        req = urllib.request.Request(url, data=body, method="POST", headers={
            "Authorization": f"Bearer {os.environ['HA_TOKEN']}", "Content-Type": "application/json"})
        try:
            await asyncio.to_thread(lambda: urllib.request.urlopen(req, timeout=10).read())
        except Exception as err:  # display only: never feeds back into the engine
            _LOG.warning("could not write %s: %s", c["entity_id"], err)

    async def call_service(self, c: dict) -> None:
        """Blocking service call; report the outcome back to the engine."""
        if self.dry_run:
            _LOG.info("[dry-run] %s.%s target=%s data=%s", c["domain"], c["service"],
                      c["target"], c["data"])
            res = {"success": True}
        else:
            req = {"type": "call_service", "domain": c["domain"], "service": c["service"],
                   "service_data": c["data"], "target": c["target"]}
            if c.get("return_response"):
                req["return_response"] = True
            res = await self.request(req)
        msg = {"type": "service_result", "call_id": c["call_id"], "ok": res.get("success", False),
               **now_fields()}
        if msg["ok"]:
            if c.get("return_response"):
                msg["response"] = (res.get("result") or {}).get("response")
        else:
            err = res.get("error", {})
            msg["error_kind"] = ("invalid" if err.get("translation_key") in INVALID_TRANSLATION_KEYS
                                 else ERROR_KIND.get(err.get("code", ""), "other"))
            msg["message"] = err.get("message", "")
        await self.handle_cmds(await self.engine.send(msg))

    async def subscribe_mqtt(self, filters: list[tuple[str, int]]) -> None:
        """`mqtt/subscribe` (admin only): HA forwards every message on these
        filters, retained ones included, which the engine dispatches to its
        mqtt triggers. A refused subscription stops the bridge: the engine
        already runs the automations with mqtt triggers, and they would
        never fire."""
        for topic, qos in filters:
            msg_id = next(self.ids)
            self.mqtt_ids.add(msg_id)
            fut = asyncio.get_running_loop().create_future()
            self.pending[msg_id] = fut
            await self.ws.send(json.dumps({"id": msg_id, "type": "mqtt/subscribe",
                                           "topic": topic, "qos": qos}))
            res = await fut
            if not res.get("success"):
                raise SystemExit(
                    f"Home Assistant refused mqtt/subscribe {topic}, so the automations with mqtt "
                    "triggers would never fire (is the MQTT integration set up, and does HA_TOKEN "
                    f"belong to an admin user?): {res.get('error')}")

    async def reader(self) -> None:
        """Read HA's messages until the connection closes, then fail every
        request still waiting for its result."""
        try:
            await self._read()
        finally:
            self.closed = True
            pending, self.pending = self.pending, {}
            for fut in pending.values():
                if not fut.done():
                    fut.set_exception(HAClosed("Home Assistant closed it"))
            self.ha_started.set()  # wakes `wait_until_started`, which then sees `closed`

    async def get_states(self) -> list[dict]:
        """HA's states. Events HA sends after this result are kept for the
        engine (`backlog`): they are changes the states do not include."""
        self.states_id = next(self.ids)
        fut = asyncio.get_running_loop().create_future()
        self.pending[self.states_id] = fut
        await self.ws.send(json.dumps({"id": self.states_id, "type": "get_states"}))
        return (await fut)["result"]

    async def wait_until_started(self) -> None:
        """Wait for `homeassistant_started` (the event subscription must be
        active)."""
        await self.ha_started.wait()
        if self.closed:
            raise HAClosed("Home Assistant closed it")

    async def go_live(self) -> None:
        """After `init`: give the engine the events kept since `get_states`,
        in order, then let the reader feed it directly."""
        while self.backlog:
            out = self.backlog.pop(0)
            await self.handle_cmds(await self.engine.send({**out, **now_fields()}))
        self.live = True

    async def feed(self, out: dict) -> None:
        """One input from HA for the engine."""
        if self.live:
            await self.handle_cmds(await self.engine.send(out))
        elif self.backlog is not None:
            self.backlog.append(out)

    async def _read(self) -> None:
        async for raw in self.ws:
            msg = json.loads(raw)
            if msg.get("type") == "result" and msg.get("id") in self.pending:
                if msg["id"] == self.states_id:
                    self.backlog = []
                self.pending.pop(msg["id"]).set_result(msg)
            elif msg.get("type") == "event" and msg.get("id") in self.mqtt_ids:
                m = msg["event"]
                out = {"type": "mqtt", "topic": m["topic"], "payload": m["payload"],
                       "qos": m.get("qos", 0), "retain": m.get("retain", False), **now_fields()}
                await self.feed(out)
            elif msg.get("type") == "event":
                ev = msg["event"]
                if ev["event_type"] == "homeassistant_started":
                    self.ha_started.set()
                if ev["event_type"] == "state_changed":
                    d = ev["data"]
                    out = {"type": "state_changed", "entity_id": d["entity_id"],
                           "old_state": to_engine_state(d.get("old_state")),
                           "new_state": to_engine_state(d.get("new_state")), **now_fields()}
                else:
                    out = {"type": "event", "event_type": ev["event_type"],
                           "data": ev.get("data", {}), **now_fields()}
                await self.feed(out)

    async def ticker(self) -> None:
        while True:
            await asyncio.sleep(1 - (time.time() % 1) + 0.005)  # just after each second
            await self.handle_cmds(await self.engine.send({"type": "tick", **now_fields()}))


def _triggers(node, platform: str) -> list[dict]:
    """Every trigger config of a platform in automations or scripts
    (wait_for_trigger too)."""
    found = []
    if isinstance(node, dict):
        if (node.get("trigger") or node.get("platform")) == platform:
            found.append(node)
        for v in node.values():
            found += _triggers(v, platform)
    elif isinstance(node, list):
        for v in node:
            found += _triggers(v, platform)
    return found


def bridge_refusal(config) -> str | None:
    """Why the bridge leaves an automation or script in HA although the engine
    could load it, or None.

    * `initial_state`: at every start HA sets its own copy on (`true`) or off
      (`false`) again, whatever it was before. The engine has no on/off
      state, so it would act next to HA's copy, or while HA keeps it off.
    * a webhook trigger (also in a `wait_for_trigger`): the bridge cannot
      feed it, so running the automation's other triggers here would either
      act twice (HA's copy left on for the webhook) or lose the webhook."""
    if not isinstance(config, dict):
        return None
    if "initial_state" in config:
        return ("it sets `initial_state`: Home Assistant turns its own copy on or off at every "
                "start, which the engine cannot follow")
    if _triggers(config, "webhook"):
        return "it has a webhook trigger, which the bridge cannot feed"
    return None


def mqtt_filters(automations, scripts) -> list[tuple[str, int]]:
    """What the bridge subscribes to when there are mqtt triggers: `#`, plus
    `<level>/#` for each `$` top level a trigger names (`#` does not match
    topics starting with `$`), at the highest qos a trigger asks for."""
    trigs = _triggers([automations, scripts], "mqtt")
    if not trigs:
        return []
    def qos_of(t: dict) -> int:
        q = str(t.get("qos", 0)).strip()  # `isdigit` alone also accepts "²", which int() refuses
        return int(q) if q.isascii() and q.isdigit() else 0

    qos = max(qos_of(t) for t in trigs)
    dollar = sorted({str(t["topic"]).split("/")[0] for t in trigs
                     if str(t.get("topic", "")).startswith("$")})
    return [("#", qos)] + [(f"{level}/#", qos) for level in dollar]


async def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("automations", type=Path, help="automations.yaml (or a JSON list)")
    p.add_argument("--scripts", type=Path, help="scripts.yaml to run in the same engine")
    p.add_argument("--dry-run", action="store_true", help="log service calls instead of sending them")
    p.add_argument("--status-entity", help="input_text entity that shows engine activity in HA")
    args = p.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")

    # one line, not a traceback, for the mistakes a first run makes
    url, token = os.environ.get("HA_URL"), os.environ.get("HA_TOKEN")
    if not url or not token:
        raise SystemExit("set HA_URL (ws://<host>:8123/api/websocket) and HA_TOKEN "
                         "(a long-lived access token) in the environment")
    try:
        automations = yaml.safe_load(args.automations.read_text(encoding="utf-8")) or []
        scripts = (yaml.safe_load(args.scripts.read_text(encoding="utf-8")) or {}) if args.scripts else None
    except (OSError, UnicodeError, yaml.YAMLError) as e:  # UnicodeError: a file that is not UTF-8
        raise SystemExit(f"cannot read the configuration: {e}") from None
    # a file of the wrong shape runs nothing of its own; the other file still runs
    if isinstance(automations, dict):
        automations = [automations]  # one automation, as HA's `ensure_list` reads it
    elif not isinstance(automations, list):
        _LOG.error("%s is not a list of automations: none of them is run", args.automations)
        automations = []
    if scripts is not None and not isinstance(scripts, dict):
        _LOG.error("%s is not a mapping of scripts (`object_id: config`): none of them is run, "
                   "keep them in HA", args.scripts)
        scripts = {}
    # Connect, and run until the connection is lost; then connect again and
    # start over, with a new engine and HA's current states (the runs that
    # were in progress are lost, as HA's own are when it restarts).
    delay = RETRY_FIRST
    while True:
        try:
            await _session(url, token, args, automations, scripts)
        except Lost as e:
            if e.started:
                delay = RETRY_FIRST
            _LOG.warning("%s. Trying again in %d s", e, delay)
            await asyncio.sleep(delay)
            delay = min(delay * 2, RETRY_MAX)


async def _session(url: str, token: str, args, automations, scripts) -> None:
    """One connection to HA with its own engine. Raises `Lost` when HA cannot
    be reached or the connection closes, `SystemExit` on an error that
    trying again cannot fix."""
    engine = Engine(SCRIPT_ENGINE if scripts is not None else ENGINE)
    try:
        await engine.start()
    except OSError as e:
        raise SystemExit(f"cannot start the engine {engine.path}: {e}") from None
    progress = {"started": False}
    try:
        try:
            ws = await websockets.connect(url, max_size=None)
        except websockets.exceptions.InvalidURI as e:
            raise SystemExit(f"HA_URL is not a WebSocket address (ws://<host>:8123/api/websocket): "
                             f"{_why(e)}") from None
        except (OSError, TimeoutError, websockets.exceptions.WebSocketException) as e:
            raise Lost(f"cannot reach Home Assistant at {url}: {_why(e)}") from None
        try:
            async with ws:
                await _run(ws, engine, args, token, automations, scripts, progress)
        except (websockets.exceptions.ConnectionClosed, HAClosed) as e:
            raise Lost(f"the connection to Home Assistant at {url} closed: {_why(e)}",
                       progress["started"]) from None
    finally:
        await engine.stop()


def _why(e: BaseException) -> str:
    if isinstance(e, ConnectionRefusedError):
        return "connection refused"
    if isinstance(e, TimeoutError):
        return "timed out"
    return str(e) or type(e).__name__


async def _run(ws, engine: Engine, args, token: str, automations, scripts, progress: dict) -> None:
    json.loads(await ws.recv())  # auth_required
    await ws.send(json.dumps({"type": "auth", "access_token": token}))
    auth = json.loads(await ws.recv())
    if auth.get("type") != "auth_ok":
        raise SystemExit(f"authentication failed: {auth}")

    bridge = Bridge(ws, engine, args.dry_run, args.status_entity)
    tasks = [asyncio.create_task(bridge.reader())]
    try:
        await _start(bridge, engine, automations, scripts)
        progress["started"] = True
        tasks.append(asyncio.create_task(bridge.ticker()))
        await asyncio.wait(tasks, return_when=asyncio.FIRST_COMPLETED)
        for t in tasks:
            if t.done():
                t.result()  # the error that ended it, if any
        # the reader ended without an error: HA closed the connection cleanly,
        # as it does when it stops or restarts
        raise HAClosed("Home Assistant closed it")
    finally:
        for t in tasks:
            t.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)


async def _start(bridge: Bridge, engine: Engine, automations, scripts) -> None:
    """Subscribe to HA's events, wait until HA has started, load the engine
    with HA's states and the configuration, and report what runs.

    The order matters. HA answers on its WebSocket early in its start-up,
    while its integrations are still creating their entities; its own
    automations listen only once it has started, so that they do not fire on
    entities coming up. The bridge does the same: it reads the states only
    after `homeassistant_started`. Subscribing before reading the states
    means no change between the two is lost."""
    # all events. HA allows this to admin users only; without it no event
    # reaches the engine and no automation runs
    sub = await bridge.request({"type": "subscribe_events"})
    if not sub.get("success"):
        raise SystemExit("Home Assistant refused the event subscription, so no automation would "
                         f"run (HA_TOKEN must belong to an admin user): {sub.get('error')}")
    config = (await bridge.request({"type": "get_config"})).get("result") or {}
    # `state` is HA's CoreState: NOT_RUNNING, STARTING, RUNNING, STOPPING, ...
    waited = config.get("state", "RUNNING") != "RUNNING"
    if waited:
        _LOG.info("Home Assistant is not running yet (state %s): waiting for it to finish starting",
                  config["state"])
        await bridge.wait_until_started()
        _LOG.info("Home Assistant has started")
        config = (await bridge.request({"type": "get_config"})).get("result") or {}
    use_time_zone(config.get("time_zone"))
    states = await bridge.get_states()
    if waited:
        # the engine's `homeassistant` start triggers fire on this event, as
        # HA's do at the end of its start-up
        bridge.backlog.insert(0, {"type": "event", "event_type": "homeassistant_started", "data": {}})
    # an automation (or script) the bridge cannot send as JSON, or leaves in
    # HA itself (`bridge_refusal`), is refused on its own, like one the engine
    # reports `unsupported`: the others still run
    autos_out: list[list[str]] = []  # [label, reason] of each automation not run
    scripts_out: list[list[str]] = []
    sent = protocol_automations(automations, autos_out, bridge_refusal)
    held = len(autos_out)  # automations replaced by a placeholder
    init = {"type": "init", "automations": sent,
            "states": [to_engine_state(s) for s in states], **now_fields(),
            # HA's location, for the sun trigger
            "location": {k: config.get(k) for k in ("latitude", "longitude", "elevation")}}
    if scripts is not None:
        init["scripts"] = protocol_scripts(scripts, scripts_out, bridge_refusal)
    replies = await engine.send(init, required=True)
    # the engine refuses each placeholder; the bridge has reported those itself
    cmds = [c for c in replies if not is_placeholder_refusal(c)]
    if len(replies) - len(cmds) != held:
        raise SystemExit(f"the engine did not refuse the {held} automations the bridge left out "
                         f"(it refused {len(replies) - len(cmds)}), so nothing is running")
    # the engine says what each refusal is (`kind`) and, for an automation,
    # its position (`index`): an id may be missing, or equal to a script's key
    for c in cmds:
        if c["type"] == "unsupported":
            if c.get("kind") == "script":
                scripts_out.append([str(c["id"]), c["reason"]])
            else:
                i = c["index"]
                autos_out.append([label(automations[i], i), c["reason"]])
    for name, reason in autos_out:
        _LOG.warning("%s stays in HA: %s", name, reason)
    for name, reason in scripts_out:
        _LOG.warning("script %s stays in HA: %s", name, reason)
    await bridge.handle_cmds([c for c in cmds if c["type"] != "unsupported"])
    await bridge.go_live()
    refused = [name for name, _ in autos_out]
    running = len(automations) - len(refused)
    # from what was sent: what stays in HA needs no subscription
    if filters := mqtt_filters(sent, init.get("scripts")):
        await bridge.subscribe_mqtt(filters)
    counts = f"{running} of {len(automations)} automations"
    if scripts is not None:
        counts += f" and {len(scripts) - len(scripts_out)} of {len(scripts)} scripts"
    _LOG.info("engine running %s", counts)
    if refused:
        _LOG.warning("not run by the engine, keep these on in HA: %s", ", ".join(refused))
    if scripts_out:
        _LOG.warning("scripts not run by the engine, keep these in HA's scripts.yaml: %s",
                     ", ".join(name for name, _ in scripts_out))
    status = f"engine started with {counts}"
    if refused or scripts_out:
        full = status + "; not run: " + ", ".join(refused + [f"script {n}" for n, _ in scripts_out])
        # the status entity holds 255 characters: never show a list cut short
        status = full if len(full) <= 255 else (
            status + f"; {len(refused) + len(scripts_out)} not run: see the bridge's log")
    bridge.announce(status)


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        print("stopped", file=sys.stderr)
        sys.exit(130)
