#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["pyyaml"]
# ///
"""Run tests/scenarios/*.yaml through the engine binary.

Each scenario has `automations`, initial `states`, and `steps`. A step sends
one input (`at` seconds after t0 plus the message) and lists the commands it
expects, in order. Only call_service / fire_event / automation_triggered are
compared unless a step sets `logs: true`; expected dicts match as subsets.

These encode upstream behaviour as read from the Python source. They are
regression tests for the Lean engine, not yet differential tests against a
running Home Assistant (see README, "Next steps").
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "bridge"))
from protocol import is_placeholder_refusal, protocol_automations, webhook_input  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
ENGINE = ROOT / "LEAN" / ".lake" / "build" / "bin" / "halean-automation"
# HA's location (`hass.config`), the default of pytest-homeassistant-custom-component
LOCATION = {"latitude": 32.87336, "longitude": -117.22743, "elevation": 0}
T0 = 1_700_000_000_000  # 2023-11-14T22:13:20Z, a Tuesday


def subset(want, got) -> bool:
    if isinstance(want, dict):
        return isinstance(got, dict) and all(k in got and subset(v, got[k]) for k, v in want.items())
    return want == got


def state(eid: str, st: str, attrs: dict | None = None, changed: int = T0) -> dict:
    return {"entity_id": eid, "state": st, "attributes": attrs or {}, "last_changed": changed}


class EngineReplyError(Exception):
    """The engine did not answer every input with one batch of commands."""


def engine_outputs(sc: dict) -> list[list[dict]]:
    """Run a parsed scenario through the engine; one command list per input
    (index 0 is init, then one per step)."""
    lines, _, _ = build(sc)
    proc = subprocess.run([str(ENGINE)], input="\n".join(json.dumps(l) for l in lines) + "\n",
                          capture_output=True, text=True, check=True)
    # exactly one `batch` per input: a silent engine, an `error` reply, a
    # missing or an extra reply is a failure, never an empty command list
    replies = [json.loads(l) for l in proc.stdout.splitlines()]
    if len(replies) != len(lines):
        raise EngineReplyError(f"{len(lines)} inputs but {len(replies)} replies from the engine")
    for i, r in enumerate(replies):
        if not isinstance(r, dict) or r.get("type") != "batch" or not isinstance(r.get("cmds"), list):
            raise EngineReplyError(f"reply {i} ({'init' if i == 0 else f'step {i}'}) is not a batch "
                                   f"of commands: {json.dumps(r)[:300]}")
    outs = [r["cmds"] for r in replies]
    # automations the bridge could not send as JSON (`protocol_automations`):
    # reported with the init, like the ones the engine refuses
    not_sent: list = []
    protocol_automations(sc["automations"], not_sent)
    if outs:
        # the engine's own refusals of the placeholders sent in their place are dropped
        outs[0] = [{"type": "unsupported", "id": i, "reason": why} for i, why in not_sent] + [
            c for c in outs[0] if not is_placeholder_refusal(c)]
    return outs


def run(path: Path) -> list[str]:
    sc = yaml.safe_load(path.read_text())
    _, expects, logs = build(sc)
    try:
        outs = [{"cmds": c} for c in engine_outputs(sc)]
    except (EngineReplyError, subprocess.CalledProcessError) as err:
        return [f"  {err}"]
    return compare(sc, expects, logs, outs)


def build(sc: dict) -> tuple[list[dict], list, list[bool]]:
    tz = sc.get("tz", 0)
    current = {s["entity_id"]: state(s["entity_id"], s["state"], s.get("attributes"))
               for s in sc.get("states", [])}
    lines = [{"type": "init", "now": T0, "tz": tz, "automations": protocol_automations(sc["automations"], []),
              "states": list(current.values()), "location": sc.get("location", LOCATION)}]
    expects = [sc.get("expect_init", [])]
    logs = [False]
    for st in sc["steps"]:
        now = T0 + int(st["at"] * 1000)
        if "set" in st:  # shorthand for a state change
            eid, val = st["set"]
            attrs = st.get("attributes", {})
            old = current.get(eid)
            if old is not None and old["state"] == val and old["attributes"] == attrs:
                # `async_set` with the same state and attributes fires no
                # state_changed (only state_reported), so the engine gets
                # nothing but the passing time
                msg = {"type": "tick"}
            else:
                changed = now if old is None or old["state"] != val else old["last_changed"]
                new = state(eid, val, attrs, changed)
                msg = {"type": "state_changed", "entity_id": eid, "old_state": old, "new_state": new}
                current[eid] = new
        elif st["send"]["type"] == "webhook":
            # the raw request (method, headers, body, query string), as the
            # shell turns it into the engine's input
            msg = webhook_input(**{k: v for k, v in st["send"].items() if k != "type"})
        else:
            msg = dict(st["send"])
        msg.update(now=now, tz=tz)
        lines.append(msg)
        expects.append(st.get("expect", []))
        logs.append(st.get("logs", False))
    return lines, expects, logs


def compare(sc: dict, expects: list, logs: list[bool], outs: list[dict]) -> list[str]:
    failures = []
    if len(outs) != len(expects):
        return [f"  {len(expects)} inputs but {len(outs)} replies"]
    for i, (want, out, keep_logs) in enumerate(zip(expects, outs, logs)):
        got = [c for c in out.get("cmds", [])
               if keep_logs or c["type"] not in ("log",)]
        if want == "any":
            continue
        if len(got) != len(want) or not all(subset(w, g) for w, g in zip(want, got)):
            label = "init" if i == 0 else f"step {i} (at={sc['steps'][i-1]['at']})"
            failures.append(f"  {label}\n    want: {json.dumps(want)}\n    got:  {json.dumps(got)}")
    return failures


def raw_io_failures(engine: Path, name: str, scripts: bool = False) -> list[str]:
    """What the scenarios cannot see, on the engine's raw text: every input
    line gets exactly one reply line (an empty line and a line that is not
    JSON get an `error` line that says so), a float whose fraction is zero
    keeps it (`43.0`, as HA sends it; an int stays an int), and `--version`,
    `--help` and an unknown argument. `scripts`: the engine is halean-script."""
    auto = {"id": "f", "triggers": [{"trigger": "event", "event_type": "go"}],
            "actions": [{"event": "out", "event_data": {
                "a": "{{ states('sensor.t') | float * 2 }}", "b": "{{ 7 // 2 }}"}}]}
    init = {"type": "init", "now": T0, "tz": 0, "states": [state("sensor.t", "21.5")],
            "automations": protocol_automations([auto])}
    init.update({"scripts": []} if scripts else {"location": LOCATION})
    go = {"type": "event", "event_type": "go", "data": {}, "now": T0 + 1000, "tz": 0}
    text = "\n".join([json.dumps(init), "", "not json", json.dumps(go)]) + "\n"
    out = subprocess.run([str(engine)], input=text, capture_output=True, text=True).stdout.splitlines()
    fails = []
    if len(out) != 4:
        fails.append(f"  4 input lines, {len(out)} reply lines: {out}")
    else:
        if '"type":"error"' not in out[1] or "empty input line" not in out[1]:
            fails.append(f"  empty line: {out[1]}")
        if '"type":"error"' not in out[2] or "input line is not valid JSON" not in out[2]:
            fails.append(f"  not JSON: {out[2]}")
        if '"data":{"a":43.0,"b":3}' not in out[3]:
            fails.append(f"  floats: want \"a\":43.0 and \"b\":3 in {out[3]}")
    # the version it prints is the one in lakefile.toml
    version = re.search(r'^version = "([^"]+)"', (ROOT / "LEAN" / "lakefile.toml").read_text(), re.M)[1]
    for args, code, start in ((["--version"], 0, f"{name} {version}\n"), (["--help"], 0, "usage: " + name),
                              (["--no-such-option"], 2, None)):
        p = subprocess.run([str(engine), *args], input="", capture_output=True, text=True)
        if p.returncode != code or (start is not None and not p.stdout.startswith(start)):
            fails.append(f"  {' '.join(args)}: exit {p.returncode}, output {p.stdout[:80]!r}")
    return fails


def main() -> int:
    files = sorted((ROOT / "tests" / "scenarios").glob("*.yaml"))
    bad = 0
    for f in files:
        fails = run(f)
        print(f"{'PASS' if not fails else 'FAIL'}  {f.stem}")
        for msg in fails:
            print(msg)
        bad += bool(fails)
    fails = raw_io_failures(ENGINE, "halean-automation")
    print(f"{'PASS' if not fails else 'FAIL'}  (raw input and output)")
    for msg in fails:
        print(msg)
    bad += bool(fails)
    print(f"\n{len(files) + 1 - bad}/{len(files) + 1} scenarios passed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
