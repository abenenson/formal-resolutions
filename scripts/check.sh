#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ ${1:---wfail} != --wfail ]]; then
  echo 'Usage: scripts/check.sh [--wfail]' >&2
  exit 2
fi
lake build --wfail
lake env lean -DwarningAsError=true scripts/Inventory.lean
for entry in scripts/maximal-variation scripts/stiefel-augmentation scripts/subspace-measurement \
    scripts/dendrite-transience scripts/tampered-elephant scripts/series-positivity; do
  python3 -B "$entry/mutations.py" sources
  lake env lean -DwarningAsError=true "$entry/Consumer.lean" |
    python3 -B "$entry/mutations.py" axioms
  lake env lean -DwarningAsError=true "$entry/Witness.lean"
  python3 -B "$entry/mutations.py"
done
