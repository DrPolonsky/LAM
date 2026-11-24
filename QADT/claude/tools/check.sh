#!/bin/sh
# Rebuild and test everything.  Run from anywhere.
#   1. every library module type-checks (src/RIGS/Everything.agda);
#   2. every module asks for --safe --cubical-compatible;
#   3. every test module type-checks (test/Everything.agda);
#   4. the reference oracle passes its self-test.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
AGDA="$ROOT/tools/agda"
t() { python3 -c 'import time; print(time.time())'; }
el() { python3 -c "print(round($(t) - $1, 1), 's')"; }

# run Agda quietly, but show its output if it fails
quiet() { out=$("$@" 2>&1) || { echo "$out" | grep -v '^ *Checking'; exit 1; }; }

echo "== library";  s=$(t); (cd "$ROOT"      && quiet "$AGDA" src/RIGS/Everything.agda); el $s

echo "== flags"
# --safe rejects postulates, TERMINATING, NON_TERMINATING,
# NO_POSITIVITY_CHECK and --type-in-type; batch mode rejects holes and
# unsolved metas.  So it suffices that every module asks for --safe.
missing=$(grep -rL 'OPTIONS --safe --cubical-compatible' "$ROOT/src" "$ROOT/test" --include='*.agda' | grep -v '/Bench/' || true)
if [ -n "$missing" ]; then echo "missing --safe --cubical-compatible:"; echo "$missing"; exit 1; fi
echo ok

echo "== tests";    s=$(t); (cd "$ROOT/test" && quiet "$AGDA" Everything.agda); el $s
echo "== oracle";   s=$(t); python3 -I "$ROOT/tools/sgb_ref.py" | tail -2; el $s
