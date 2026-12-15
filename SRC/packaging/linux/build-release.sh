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
cat > "$dist/README.txt" <<'TXT'
HALean (linux-x86_64)

bin/halean-automation  the Lean automation engine (JSON lines on stdin/stdout)
bin/halean-script      the same engine with scripts
bridge/bridge.py       connects the engine to a running Home Assistant

The engine does nothing on its own: it needs a running Home Assistant and a
long-lived access token. Run the bridge against your Home Assistant (needs
Python 3.13+; uv installs the rest):

  HA_URL=ws://homeassistant.local:8123/api/websocket \
  HA_TOKEN=<long-lived access token> \
  uv run bridge/bridge.py automations.yaml --dry-run

Without uv: pip install pyyaml "websockets>=13" tzdata, then python bridge/bridge.py ...
The bridge finds the engine in bin/ next to it.
When Home Assistant restarts, the bridge connects again by itself and starts over.
Docs: https://github.com/Beneficial-AI-Foundation/halean
TXT

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - HALean) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
