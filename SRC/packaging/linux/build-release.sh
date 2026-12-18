#!/bin/sh
# Builds, checks and packs the Linux release of HALean, offline and reproducibly.
#   SRC/packaging/linux/build-release.sh LEAN_PREFIX OUT_ARCHIVE
# HALean has no Lake dependencies and no C code, so there is no DEPS_DIR.
set -eu
[ $# -eq 2 ] || { echo "usage: $0 LEAN_PREFIX OUT_ARCHIVE" >&2; exit 2; }
lean=$1 out=$2
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:$PATH" TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
exes="halean-automation halean-script"

# 1. Build the libraries (CODE, SPEC, PROOF: every proof) and the two executables
#    the release ships. Lean reports every sorry as "declaration uses 'sorry'";
#    fail on it (comments that mention sorry are fine).
cd "$root/SRC/LEAN"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build $exes
if grep -q "declaration uses 'sorry'" "$work/build.log"; then echo "sorry in the build" >&2; exit 1; fi

# 2. Checks: the axiom audit of specs.csv, the axiom audit of every theorem in
#    the project, and the engine's scenario suites (no Home Assistant needed).
python3 "$root/SRC/packaging/check_axioms.py" "$root/specs.csv" HALeanProofs PROOF.HALeanProofs
lake env lean ../TOOLS/Axioms.lean
python3 "$root/SRC/tests/run_scenarios.py"
python3 "$root/SRC/tests/run_script_scenarios.py"

# 3. Stage: the engine executables and the Python bridge that connects them to a
#    running Home Assistant (as in .github/workflows/binaries.yml).
dist="$work/dist/HALean"
mkdir -p "$dist/bin" "$dist/bridge"
for e in $exes; do cp ".lake/build/bin/$e" "$dist/bin/"; strip "$dist/bin/$e"; done
cp "$root/SRC/bridge/bridge.py" "$root/SRC/bridge/protocol.py" "$dist/bridge/"
cp "$root/LICENSE" "$root/NOTICE" "$dist/"
cp -R "$root/LICENSES" "$dist/LICENSES"
cp -R "$root/SRC/packaging/examples" "$dist/examples"
# the shipped sample must still run: its second input calls light.turn_on
test "$("$dist/bin/halean-automation" < "$dist/examples/door.jsonl" | grep -c '"service":"turn_on"')" = 1 ||
  { echo "examples/door.jsonl no longer gives the light.turn_on call" >&2; exit 1; }
cat > "$dist/README.txt" <<'TXT'
HALean (linux-x86_64)

HALean runs your Home Assistant automations in an engine written in Lean, next
to Home Assistant. It is a proof of concept: start with a dry run.

bin/halean-automation      the automation engine (JSON lines on stdin/stdout)
bin/halean-script          the same engine with scripts (--scripts)
bridge/bridge.py           connects the engine to a running Home Assistant
examples/                  a sample automations.yaml and a recorded engine input

You need a running Home Assistant, a long-lived access token of an admin user,
and Python 3.13 or later; uv installs the rest. The bridge finds the engine in
bin/ next to it. Without uv: python3 -m venv venv, then venv/bin/pip install
pyyaml "websockets>=13" tzdata, and use venv/bin/python instead of uv run (on
Debian and Ubuntu, python3 -m venv needs the python3-venv package).

1. Dry run: the bridge loads your automations and only logs the service calls
   it would make. From this folder, in bash or zsh (the second line waits for
   you to paste the token and press Enter; it is not shown):

     export HA_URL=ws://homeassistant.local:8123/api/websocket
     read -rs HA_TOKEN && export HA_TOKEN
     uv run bridge/bridge.py /path/to/automations.yaml --dry-run

   At start it logs "engine running N of M automations" and names each one it
   does not run ("... stays in HA: <reason>"): keep those on in Home Assistant.
   Leave it running for a while and check the log for errors at run time. An
   automation that logs errors there (for example one whose template uses
   isdigit or isalpha on accented text) does not work in HALean; to keep it in
   Home Assistant, give it initial_state: true (the bridge leaves those in HA).

2. For each automation the engine runs, turn Home Assistant's own copy off
   (automation.turn_off) so it does not run twice. Then start the bridge
   without --dry-run. --scripts scripts.yaml runs those scripts in the engine
   too (remove them from Home Assistant's scripts.yaml); --status-entity
   input_text.<name> shows the engine's activity in Home Assistant.

3. When Home Assistant restarts, the bridge connects again by itself and starts
   over. To start it at boot, run it as a systemd service with
   Restart=always and RestartSec=10, and StartLimitIntervalSec=0 under [Unit].
   Put HA_TOKEN=... in a file only root can read (chmod 600) and name it with
   EnvironmentFile=, never in the unit file itself.

To stop using HALean, stop the bridge, turn Home Assistant's copies of the
automations back on, and put back any scripts you moved out of scripts.yaml.

The token gives full access to your Home Assistant: keep it out of
automations.yaml, shared scripts and files others can read.

To see the engine work without Home Assistant, give it the sample input; it
writes one reply line per input line:

     bin/halean-automation < examples/door.jsonl

Source and full documentation (supported automations, known gaps):
https://github.com/Beneficial-AI-Foundation/halean
TXT

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - HALean) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
