#!/bin/bash
# HALean release for macOS on Apple silicon, offline and reproducible.
#   bash SRC/packaging/macos/release.sh <deps_dir> <out_dir>
# <deps_dir> holds the PyYAML source archive named in veriapps-build.toml: the scenario suites read
# their cases with it, and the system Python lacks it. Nothing of it is shipped. HALean has no Lake
# dependencies and no C code.
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 <deps_dir> <out_dir>" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
DEPS=$(cd "$1" && pwd -P)
mkdir -p "$2"; OUT=$(cd "$2" && pwd -P)
LEAN_VERSION=$(sed -e 's/.*:v//' "$ROOT/SRC/LEAN/lean-toolchain" | tr -d '[:space:]')
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v$LEAN_VERSION}
OUTPUT=HALean-macos-arm64.zip
EXES="halean-automation halean-script"
PYYAML=pyyaml-6.0.5
PYYAML_SHA256=0a4ff1cc504d5eb9d6b29df2b701379809d9a98a6d30c09a0ae135feb9b3b5f4
fail() { echo "release.sh: $*" >&2; exit 1; }

[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "macOS on Apple silicon required"
"$TOOLCHAIN/bin/lean" --version | grep -q "version $LEAN_VERSION," || fail "$TOOLCHAIN is not Lean $LEAN_VERSION"
echo "$PYYAML_SHA256  $DEPS/$PYYAML.tar.gz" | shasum -a 256 -c - || fail "wrong $PYYAML.tar.gz"
: "${SOURCE_DATE_EPOCH:=$(git -C "$ROOT" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH

# A fixed environment: nothing from the user, the locale or Homebrew leaks in.
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="$TOOLCHAIN/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX LEAN_CC PYTHONPATH PYTHONHOME
WORK=$(mktemp -d); WORK=$(cd "$WORK" && pwd -P); trap 'rm -rf "$WORK"' EXIT

# Build CODE, SPEC and PROOF (every proof is checked) and the two executables; fail on a sorry.
cd "$ROOT/SRC/LEAN"
lake build > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; exit 1; }
cat "$WORK/build.log"
lake build $EXES
# (Lean 4.36 writes "declaration uses `sorry`", older versions 'sorry'.)
if grep -Eq 'declaration uses .?sorry' "$WORK/build.log"; then echo "sorry in the build" >&2; exit 1; fi
python3 "$ROOT/SRC/packaging/check_axioms.py" "$ROOT/specs.csv" HALeanProofs PROOF.HALeanProofs
lake env lean ../TOOLS/Axioms.lean

# Strip and sign ad hoc (VeriLib adds its own signature to the release), in the build folder: the
# scenario suites below run exactly the files that ship.
STAGE="$WORK/dist/HALean"; mkdir -p "$STAGE/bin" "$STAGE/bridge"
for e in $EXES; do
  b=".lake/build/bin/$e"
  strip -S "$b"
  codesign --force --sign - --identifier "$e" "$b"
  otool -l "$b" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "$e does not target macOS 14.0"
  if otool -L "$b" | tail -n +2 | grep -Ev '^[[:space:]]+/(usr/lib|System/Library)/'; then
    fail "$e needs a library that is not part of macOS"
  fi
  cp "$b" "$STAGE/bin/"
done
tar -xzf "$DEPS/$PYYAML.tar.gz" -C "$WORK"
PYTHONPATH="$WORK/$PYYAML/lib" python3 "$ROOT/SRC/tests/run_scenarios.py"
PYTHONPATH="$WORK/$PYYAML/lib" python3 "$ROOT/SRC/tests/run_script_scenarios.py"

# Stage the rest (the same files as in the Linux release) and pack.
cp "$ROOT/SRC/bridge/bridge.py" "$ROOT/SRC/bridge/protocol.py" "$STAGE/bridge/"
cp "$ROOT/LICENSE" "$ROOT/NOTICE" "$STAGE/"
cp -R "$ROOT/LICENSES" "$STAGE/LICENSES"
cp -R "$ROOT/SRC/packaging/examples" "$STAGE/examples"
cat > "$STAGE/README.txt" <<'TXT'
HALean (macos-arm64)

HALean runs your Home Assistant automations in an engine written in Lean, next
to Home Assistant. It is a proof of concept: start with a dry run.

bin/halean-automation      the automation engine (JSON lines on stdin/stdout)
bin/halean-script          the same engine with scripts (--scripts)
bridge/bridge.py           connects the engine to a running Home Assistant
examples/                  a sample automations.yaml and a recorded engine input

On a Mac: these are Terminal programs, not apps. Double-clicking one in Finder
does not work: macOS says it cannot be opened or is "not an app", even though
it is signed with an Apple Developer ID and notarized by Apple. Copy the folder
to your home folder first (ditto /Volumes/HALean/HALean ~/HALean), then open
Terminal and run it there by its path, for example:

  cd ~/HALean
  bin/halean-automation --version

Then start the bridge from ~/HALean as described below. The disk image has a
READ ME FIRST.txt with these steps.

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
   over.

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
python3 "$ROOT/SRC/packaging/pack_zip.py" "$STAGE" "$OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
