#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["websockets>=13", "pyyaml", "tzdata"]
# ///
"""Start-up and connection tests of bridge.py's `main()`, run as a process
against a fake Home Assistant WebSocket server.

1. Automations Home Assistant controls stay in HA: one with a webhook trigger
   beside another trigger, and ones with `initial_state` (true and false), are
   reported as not run and do not act; the automation after them keeps its
   position (`automation 3`), and the count says 1 of 4.
2. A refused event subscription (the token of a non-admin user) stops the
   bridge with an error; it does not report a start.
3. After a clean close of the connection (what HA does when it restarts) the
   bridge connects again and starts over: it does not exit, and the
   automation runs on the new connection.
4. After a connection dropped without a close frame it does the same.
5. Times follow Home Assistant's time zone, not the bridge machine's: with
   the bridge on UTC and HA in Asia/Kathmandu (+05:45), a `time` trigger set
   a few seconds ahead on HA's clock fires.
6. A refused `mqtt/subscribe` stops the bridge with an error.
7. No single entry stops the others: beside ordinary event data that looks
   like an mqtt trigger with `qos: "²"`, `choose: 1`, a YAML alias that
   contains itself, a mapping keyed by a number, a date and a refusal reason
   longer than 64 KiB, the healthy automations still run.
8. A `choose` written as one mapping renders its `variables` in the order
   they are written, as a one-element list does.
9. The startup report: automations and scripts are counted apart, a refused
   automation whose id is a script's key is still listed, and a refused
   automation without an id is named by its alias and position.
10. A file of the wrong shape (an automations file holding `7`) runs nothing
    of its own, and the scripts file still loads.
11. A not-run list too long for the status entity is replaced by a count.
12. With no Home Assistant to reach at first, the bridge keeps trying and
    starts once HA answers.
13. While Home Assistant is still starting (`state` of `get_config` is not
    `RUNNING`) nothing runs: not on an entity that comes up `on`, not on an
    event. After `homeassistant_started` the bridge reads the states and
    starts; a `homeassistant` start trigger fires then, and so does a change
    HA sends between its states and the engine's start.
"""

from __future__ import annotations

import asyncio
import json
import os
import socket
import sys
import tempfile
from datetime import datetime, timedelta
from pathlib import Path
from zoneinfo import ZoneInfo

import websockets

ROOT = Path(__file__).resolve().parent.parent
GO = {"trigger": "event", "event_type": "go"}
UNAUTHORIZED = {"code": "unauthorized", "message": "Unauthorized"}


class Result:
    def __init__(self) -> None:
        self.code: int | None = None  # the bridge's exit code; None: still running at the end
        self.log = ""
        self.calls: list[dict] = []  # call_service requests "HA" received
        self.events: list[dict] = []  # fire_event requests "HA" received
        self.started = False  # the bridge logged a start


async def run_bridge(automations: list | str, *, time_zone: str | None = "UTC", subscribe_ok: bool = True,
                     mqtt_ok: bool = True, after_subscribe: str = "go", wait: float = 3.0,
                     until_event: str | None = None, bridge_tz: str | None = None,
                     scripts: str | None = None, status_entity: str | None = None,
                     late: float = 0, starting: bool = False) -> Result:
    """Run the bridge on `automations` (a list, or the text of a YAML file;
    `scripts` is the text of a scripts file) against a fake HA. Once the
    bridge has subscribed to events and read the states, "HA" sends the event
    `go` (`after_subscribe="go"`), closes the connection cleanly (`"close"`),
    drops it (`"drop"`) or does nothing (`"nothing"`); on a later connection
    it always sends `go`. The bridge is given `wait` seconds after that (or
    until it exits, or until it fires `until_event`), then terminated.

    `late`: "HA" starts listening that many seconds after the bridge starts.
    `starting`: "HA" is still starting (see `start_up`)."""
    res = Result()
    subscribed = asyncio.Event()
    seen = asyncio.Event()
    connections = 0
    door = {"entity_id": "binary_sensor.door", "state": "on", "attributes": {},
            "last_changed": "2026-01-01T00:00:00+00:00", "last_updated": "2026-01-01T00:00:00+00:00"}

    async def start_up(ws, sub: int) -> None:
        """What HA sends while it starts: an entity that comes up `on`, an
        event, and at the end `homeassistant_started`."""
        def event(event_type: str, data: dict) -> str:
            return json.dumps({"id": sub, "type": "event", "event": {"event_type": event_type, "data": data}})
        await ws.send(event("state_changed", {"entity_id": door["entity_id"], "old_state": None,
                                              "new_state": door}))
        await ws.send(event("go", {}))
        await asyncio.sleep(1)
        await ws.send(event("homeassistant_started", {}))

    async def handler(ws):
        nonlocal connections
        connections += 1
        first = connections == 1
        state = "STARTING" if starting else "RUNNING"
        sub = None
        try:
            await ws.send(json.dumps({"type": "auth_required"}))
            assert json.loads(await ws.recv())["access_token"] == "test-token"
            await ws.send(json.dumps({"type": "auth_ok"}))
            async for raw in ws:
                msg = json.loads(raw)
                ok = {"id": msg["id"], "type": "result", "success": True}
                if msg["type"] == "get_states":
                    await ws.send(json.dumps({**ok, "result": [door] if starting else []}))
                    if starting:
                        # a change after the states were read, before the engine has them
                        closed_door = {**door, "state": "off"}
                        for old, new in ((door, closed_door), (closed_door, door)):
                            await ws.send(json.dumps({"id": sub, "type": "event", "event": {
                                "event_type": "state_changed",
                                "data": {"entity_id": door["entity_id"], "old_state": old, "new_state": new}}}))
                    after = after_subscribe if first else "go"
                    if after == "go":
                        await asyncio.sleep(0.3)
                        await ws.send(json.dumps({"id": sub, "type": "event", "event": {
                            "event_type": "go", "data": {}}}))
                    elif after == "close":
                        await asyncio.sleep(0.3)
                        await ws.close(1001)
                        return
                    elif after == "drop":
                        await asyncio.sleep(0.3)
                        ws.transport.abort()
                        return
                elif msg["type"] == "get_config":
                    conf = {"latitude": 52.37, "longitude": 4.89, "elevation": 0, "state": state}
                    if time_zone:
                        conf["time_zone"] = time_zone
                    await ws.send(json.dumps({**ok, "result": conf}))
                    if state != "RUNNING":
                        await start_up(ws, sub)
                        state = "RUNNING"
                elif msg["type"] == "subscribe_events":
                    if not subscribe_ok:
                        await ws.send(json.dumps({**ok, "success": False, "error": UNAUTHORIZED}))
                        subscribed.set()
                        continue
                    sub = msg["id"]
                    await ws.send(json.dumps(ok))
                    subscribed.set()
                elif msg["type"] == "mqtt/subscribe":
                    if mqtt_ok:
                        await ws.send(json.dumps(ok))
                    else:
                        await ws.send(json.dumps({**ok, "success": False, "error": UNAUTHORIZED}))
                else:
                    if msg["type"] == "call_service":
                        res.calls.append(msg)
                    elif msg["type"] == "fire_event":
                        res.events.append(msg)
                        if msg["event_type"] == until_event:
                            seen.set()
                    await ws.send(json.dumps({**ok, "result": {}}))
        except websockets.ConnectionClosed:
            pass  # the bridge exited or was terminated

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "automations.yaml"
        path.write_text(automations if isinstance(automations, str) else json.dumps(automations))
        args = [str(path)]
        if scripts is not None:
            (Path(tmp) / "scripts.yaml").write_text(scripts)
            args += ["--scripts", str(Path(tmp) / "scripts.yaml")]
        if status_entity:
            args += ["--status-entity", status_entity]
        with socket.socket() as s:  # a free port, so that the bridge can start before "HA"
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        env = {**os.environ, "HA_URL": f"ws://127.0.0.1:{port}", "HA_TOKEN": "test-token",
               # script states are written over REST: nothing listens there,
               # which the bridge only logs
               "HA_REST_URL": "http://127.0.0.1:9"}
        if bridge_tz:
            env["TZ"] = bridge_tz
        bridge = server = None
        log = exited = None
        try:
            if not late:
                server = await websockets.serve(handler, "127.0.0.1", port)
            bridge = await asyncio.create_subprocess_exec(
                "uv", "run", str(ROOT / "bridge" / "bridge.py"), *args, env=env,
                stderr=asyncio.subprocess.PIPE)
            log = asyncio.create_task(bridge.stderr.read())
            exited = asyncio.create_task(bridge.wait())
            if late:
                await asyncio.wait({exited}, timeout=late)
                server = await websockets.serve(handler, "127.0.0.1", port)
            try:
                for event, timeout in ((subscribed, 90), (seen, wait)):
                    waiter = asyncio.create_task(event.wait())
                    await asyncio.wait({waiter, exited}, timeout=timeout,
                                       return_when=asyncio.FIRST_COMPLETED)
                    waiter.cancel()
            finally:
                if exited.done():
                    res.code = exited.result()
                else:
                    bridge.terminate()
                    await exited
                res.log = (await log).decode(errors="replace")
        finally:
            if server is not None:
                server.close()
                await server.wait_closed()
    res.started = "engine running" in res.log
    return res


def report(name: str, ok: bool, res: Result) -> bool:
    print(f"PASS {name}" if ok else
          f"FAIL {name}: exit {res.code}, calls {res.calls}, events {res.events}\n{res.log}")
    return ok


async def held_in_ha() -> bool:
    action = {"action": "light.toggle", "target": {"entity_id": "light.k"}}
    res = await run_bridge([
        {"id": "hook", "triggers": [{"trigger": "webhook", "webhook_id": "hook1",
                                     "allowed_methods": ["POST"], "local_only": True}, GO],
         "actions": [action]},
        {"id": "kept_on", "initial_state": True, "triggers": [GO], "actions": [action]},
        {"alias": "Kept off", "initial_state": False, "triggers": [GO], "actions": [action]},
        # no alias: its name is its position, which the three above must not shift
        {"triggers": [GO], "actions": [{"event": "observed", "event_data": {
            "name": "{{ this.attributes.friendly_name }}", "entity": "{{ this.entity_id }}"}}]},
    ], until_event="observed", wait=10)
    await asyncio.sleep(0)
    observed = [e for e in res.events if e["event_type"] == "observed"]
    ok = (res.code is None and not res.calls and len(observed) == 1
          and observed[0]["event_data"] == {"name": "automation 3", "entity": "automation.automation_3"}
          and "engine running 1 of 4 automations" in res.log
          and "hook stays in HA: it has a webhook trigger" in res.log
          and "kept_on stays in HA: it sets `initial_state`" in res.log
          and '"Kept off" (automation #2) stays in HA: it sets `initial_state`' in res.log
          and 'keep these on in HA: hook, kept_on, "Kept off" (automation #2)' in res.log
          and "halean_bridge_refused" not in res.log)
    return report("automations Home Assistant controls stay in HA", ok, res)


async def subscription_refused() -> bool:
    res = await run_bridge([{"id": "ok", "triggers": [GO], "actions": [{"event": "ran"}]}],
                           subscribe_ok=False, wait=10)
    ok = (res.code not in (None, 0) and not res.started and not res.events
          and "refused the event subscription" in res.log and "admin" in res.log)
    return report("a refused event subscription stops the bridge", ok, res)


async def closed(how: str) -> bool:
    res = await run_bridge([{"id": "ok", "triggers": [GO], "actions": [{"event": "ran"}]}],
                           after_subscribe=how, wait=10)
    ok = (res.code is None and [e["event_type"] for e in res.events] == ["ran"]
          and "closed" in res.log and "Trying again in 1 s" in res.log
          and res.log.count("engine running 1 of 1 automations") == 2)
    return report(f"after a connection HA {'closes' if how == 'close' else 'drops'} the bridge "
                  "connects again", ok, res)


async def ha_not_there_yet() -> bool:
    res = await run_bridge([{"id": "ok", "triggers": [GO], "actions": [{"event": "ran"}]}],
                           late=6, until_event="ran", wait=10)
    ok = (res.code is None and [e["event_type"] for e in res.events] == ["ran"]
          and "cannot reach Home Assistant" in res.log and "Trying again in 2 s" in res.log
          and res.log.count("engine running 1 of 1 automations") == 1)
    return report("the bridge keeps trying until Home Assistant answers", ok, res)


async def ha_still_starting() -> bool:
    def fires(name: str, trigger: dict) -> dict:
        return {"id": name, "triggers": [trigger], "actions": [{"event": "ran", "event_data": {"by": name}}]}
    res = await run_bridge([
        fires("door", {"trigger": "state", "entity_id": "binary_sensor.door", "to": "on"}),
        fires("go", GO),
        fires("start", {"trigger": "homeassistant", "event": "start"}),
        {"id": "end", "triggers": [{"trigger": "event", "event_type": "ran",
                                    "event_data": {"by": "go"}}], "actions": [{"event": "done"}]},
    ], starting=True, until_event="done", wait=10)
    await asyncio.sleep(0)
    by = [e["event_data"]["by"] for e in res.events if e["event_type"] == "ran"]
    waited = res.log.find("waiting for it to finish starting")
    # during the start-up: nothing. After it: the start trigger, the door
    # closing and opening again, then the `go` "HA" sends once it runs
    ok = (res.code is None and by == ["start", "door", "go"]
          and 0 <= waited < res.log.find("engine running 4 of 4 automations"))
    return report("nothing runs while Home Assistant is still starting", ok, res)


async def ha_time_zone() -> bool:
    zone = "Asia/Kathmandu"  # +05:45: no machine zone or UTC gives the same wall clock
    at = (datetime.now(ZoneInfo(zone)) + timedelta(seconds=15)).strftime("%H:%M:%S")
    res = await run_bridge([{"id": "wake", "triggers": [{"trigger": "time", "at": at}],
                             "actions": [{"event": "woke"}]}],
                           time_zone=zone, bridge_tz="UTC", after_subscribe="nothing",
                           until_event="woke", wait=100)
    ok = res.code is None and [e["event_type"] for e in res.events] == ["woke"]
    return report("a time trigger follows Home Assistant's time zone", ok, res)


async def mqtt_refused() -> bool:
    res = await run_bridge([{"id": "door", "triggers": [{"trigger": "mqtt", "topic": "home/door"}],
                             "actions": [{"event": "ran"}]}],
                           mqtt_ok=False, after_subscribe="nothing", wait=10)
    ok = res.code not in (None, 0) and not res.started and "refused mqtt/subscribe" in res.log
    return report("a refused mqtt subscription stops the bridge", ok, res)


async def one_entry_alone() -> bool:
    res = await run_bridge("""
- id: looks_like_mqtt
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: report, event_data: {trigger: mqtt, qos: "²"}}]
- id: choose_number
  triggers: [{trigger: event, event_type: go}]
  actions: [{choose: 1}]
- id: loop
  variables: &v {self: *v}
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: never}]
- id: number_key
  variables: {rules: {1: true}}
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: never}]
- id: dated
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: never, event_data: {when: 2026-10-04}}]
- id: long_reason
  mode: """ + "x" * 70000 + """
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: never}]
- id: ok
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: ran}]
""", until_event="ran", wait=10)
    await asyncio.sleep(0)
    ok = (res.code is None and sorted(e["event_type"] for e in res.events) == ["ran", "report"]
          and "engine running 2 of 7 automations" in res.log
          and "keep these on in HA: loop, number_key, dated, choose_number, long_reason" in res.log
          and "number_key stays in HA: cannot be sent to the engine as JSON: a mapping key is not text: 1"
          in res.log)
    return report("one entry does not stop the others", ok, res)


async def choose_as_one_mapping() -> bool:
    light = {"target": {"entity_id": "light.k"}}
    option = {"conditions": [], "sequence": [
        # in order: `a` sees the `z` set just before it, so it is false
        {"variables": {"z": False, "a": "{{ z }}"}},
        {"if": "{{ a }}", "then": [{"action": "light.turn_on", **light}],
         "else": [{"action": "light.turn_off", **light}]}]}
    ok = True
    for choose in (option, [option]):
        res = await run_bridge([{"id": "order", "variables": {"z": True}, "triggers": [GO],
                                 "actions": [{"choose": choose}]}], wait=5)
        ok = ok and res.code is None and [(c["domain"], c["service"]) for c in res.calls] == [
            ("light", "turn_off")]
    return report("a choose written as one mapping keeps the order of its variables", ok, res)


async def startup_report() -> bool:
    res = await run_bridge("""
- id: night
  max_exceeded: silent
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: never}]
- id: ""
  alias: Kitchen
  max_exceeded: silent
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: never}]
- id: 7
  max_exceeded: silent
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: never}]
- id: ok
  triggers: [{trigger: event, event_type: go}]
  actions: [{event: ran}]
""", scripts="""
night: {sequence: [{event: night_ran}]}
5: {sequence: [{event: five_ran}]}
loud: {max_exceeded: silent, sequence: [{event: loud_ran}]}
""", until_event="ran", wait=10)
    ok = (res.code is None and [e["event_type"] for e in res.events if e["event_type"] != "script_started"] == ["ran"]
          and "engine running 1 of 4 automations and 1 of 3 scripts" in res.log
          and 'keep these on in HA: night, "Kitchen" (automation #1), 7' in res.log
          and "keep these in HA's scripts.yaml: 5, loud" in res.log)
    return report("the startup report counts and names what does not run", ok, res)


async def wrong_shape() -> bool:
    res = await run_bridge("7\n", scripts="night: {sequence: [{event: night_ran}]}\n",
                           after_subscribe="nothing", wait=3)
    ok = (res.code is None and "is not a list of automations" in res.log
          and "engine running 0 of 0 automations and 1 of 1 scripts" in res.log)
    return report("a file of the wrong shape leaves the other file running", ok, res)


async def long_status() -> bool:
    refused = [{"id": f"{i}-" + "x" * 41, "initial_state": True, "triggers": [GO], "actions": []}
               for i in range(7)]
    res = await run_bridge(refused + [{"id": "ok", "triggers": [GO], "actions": [{"event": "ran"}]}],
                           status_entity="input_text.halean", until_event="ran", wait=10)
    await asyncio.sleep(0)
    shown = [c["service_data"]["value"] for c in res.calls if c["domain"] == "input_text"]
    ok = (res.code is None and bool(shown) and all(len(v) <= 255 for v in shown)
          and shown[0] == "engine started with 1 of 8 automations; 7 not run: see the bridge's log"
          and all(r["id"] in res.log for r in refused))
    return report("a long not-run list is shown as a count", ok, res)


async def main() -> int:
    results = [await held_in_ha(), await subscription_refused(), await closed("close"),
               await closed("drop"), await ha_time_zone(), await mqtt_refused(),
               await one_entry_alone(), await choose_as_one_mapping(), await startup_report(),
               await wrong_shape(), await long_status(), await ha_not_there_yet(),
               await ha_still_starting()]
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(asyncio.run(main()))
