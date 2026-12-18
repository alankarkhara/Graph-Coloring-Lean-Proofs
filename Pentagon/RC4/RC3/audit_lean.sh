#!/bin/sh
set -eu
# Run in the directory of freshly built modules. Compare with the release files.
root=$1
export LEAN_PATH=.
lean -o Interpret.olean Interpret.lean
lean -o CutSets.olean CutSets.lean
lean -o Orientation.olean Orientation.lean
lean Print.lean > census.json
cmp census.json "$root/report.json"
lean Trust.lean > checked.tsv
cmp checked.tsv "$root/trust.tsv"
echo "Verified axiom inventory and Lean export."
