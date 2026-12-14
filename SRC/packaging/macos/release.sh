#!/bin/bash
# HALean release for macOS on Apple silicon, offline and reproducible.
#   bash SRC/packaging/macos/release.sh <deps_dir> <out_dir>
# HALean has no Lake dependencies and no C code, so <deps_dir> is unused (kept for the recipe's
# calling convention).
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 <deps_dir> <out_dir>" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
mkdir -p "$2"; OUT=$(cd "$2" && pwd -P)
LEAN_VERSION=$(sed -e 's/.*:v//' "$ROOT/SRC/LEAN/lean-toolchain" | tr -d '[:space:]')
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v$LEAN_VERSION}
OUTPUT=HALean-macos-arm64.zip
EXES="halean-automation halean-script"
fail() { echo "release.sh: $*" >&2; exit 1; }

[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "macOS on Apple silicon required"
"$TOOLCHAIN/bin/lean" --version | grep -q "version $LEAN_VERSION," || fail "$TOOLCHAIN is not Lean $LEAN_VERSION"
: "${SOURCE_DATE_EPOCH:=$(git -C "$ROOT" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH

# A fixed environment: nothing from the user, the locale or Homebrew leaks in.
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="$TOOLCHAIN/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX
WORK=$(mktemp -d); WORK=$(cd "$WORK" && pwd -P); trap 'rm -rf "$WORK"' EXIT

# Build CODE, SPEC and PROOF (every proof is checked) and the two executables; fail on a sorry.
cd "$ROOT/SRC/LEAN"
lake build > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; exit 1; }
cat "$WORK/build.log"
lake build $EXES
if grep -q "declaration uses 'sorry'" "$WORK/build.log"; then echo "sorry in the build" >&2; exit 1; fi
python3 "$ROOT/SRC/packaging/check_axioms.py" "$ROOT/specs.csv" HALeanProofs PROOF.HALeanProofs
lake env lean ../TOOLS/Axioms.lean
# The scenario suites (SRC/tests/run_*scenarios.py) are not run here: they need PyYAML, which the
# system Python on macOS lacks; the Linux release build runs them on the same Lean code.

# Stage, sign ad hoc (VeriLib adds its own signature to the release), pack.
STAGE="$WORK/dist/HALean"; mkdir -p "$STAGE/bin" "$STAGE/bridge"
for e in $EXES; do
  cp ".lake/build/bin/$e" "$STAGE/bin/"
  strip -S "$STAGE/bin/$e"
  codesign --force --sign - "$STAGE/bin/$e"
  otool -l "$STAGE/bin/$e" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "$e does not target macOS 14.0"
done
cp "$ROOT/SRC/bridge/bridge.py" "$ROOT/SRC/bridge/protocol.py" "$STAGE/bridge/"
cp "$ROOT/LICENSE" "$ROOT/NOTICE" "$STAGE/"
cp -R "$ROOT/LICENSES" "$STAGE/LICENSES"
cat > "$STAGE/README.txt" <<'TXT'
HALean (macos-arm64)

bin/halean-automation  the Lean automation engine (JSON lines on stdin/stdout)
bin/halean-script      the same engine with scripts
bridge/bridge.py       connects the engine to a running Home Assistant

The engine does nothing on its own: it needs a running Home Assistant and a
long-lived access token. Run the bridge against your Home Assistant (needs
Python 3.13+; uv installs the rest):

  HA_URL=ws://homeassistant.local:8123/api/websocket \
  HA_TOKEN=<long-lived access token> \
  uv run bridge/bridge.py automations.yaml --dry-run

Without uv: pip install pyyaml "websockets>=13", then python bridge/bridge.py ...
The bridge finds the engine in bin/ next to it.
Docs: https://github.com/Beneficial-AI-Foundation/halean
TXT
python3 "$ROOT/SRC/packaging/pack_zip.py" "$STAGE" "$OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
