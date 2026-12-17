#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 -B integrity.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp Extension/*.lean Sparse/*.lean "$work/"
sed -e 's/d=$(mktemp -d)/d=$(pwd)/' -e '/^trap /d' -e '/^echo "Building StatementCheck"/,$d' Extension/formal.sh > "$work/build.sh"
cd "$work"
sh build.sh
export LEAN_PATH="$work"
for m in Tail Selection Forest Exchange Completion; do
  if grep -En '\b(sorry|admit|axiom|native_decide|unsafe)\b' "$m.lean"; then exit 1; fi
  lean -o "$m.olean" "$m.lean" > report || { cat report; exit 1; }
  cat report
  if grep -Eq 'sorryAx|warning:|error:|ofReduceBool|ofReduceNat' report; then exit 1; fi
done
lean -t 0 AuditSparse.lean > report || { cat report; exit 1; }
cat report
if grep -Eq 'sorryAx|warning:|error:|ofReduceBool|ofReduceNat' report; then exit 1; fi
echo "Sparse graph proof and final import passed."
