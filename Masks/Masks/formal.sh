#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
lean --version | grep -F 'version 4.12.0,'
export LEAN_PATH="$d"
for f in Audit Branch Star Kernels Next/Core Next/Tree Next/Gap Quartic/Quartic Block/Block Palette/Palette Canopy/Canopy Loop/Loop Bounds/Horn Bounds/Extremal Exact/Digital Digits Minimal Partial Locality Regular MasksFull Rows Width Obstacle Count Cycle Merge Radius Hard Chain Search;do
 if [ -f "$f.lean" ];then
  echo "Building $f"
  if grep -En '\b(sorry|admit|axiom|native_decide|unsafe)\b' "$f.lean"; then exit 1;fi
  lean -o "$d/$(basename "$f").olean" "$f.lean" >"$d/report" 2>&1 || { cat "$d/report"; exit 1; }
  cat "$d/report"
  if grep -Eq 'sorryAx|error:|ofReduceBool|ofReduceNat' "$d/report";then exit 1;fi
 fi
done
echo "Building StatementCheck"
lean -t 0 StatementCheck.lean >"$d/report" 2>&1 || { cat "$d/report"; exit 1; }
cat "$d/report"
if grep -Eq 'sorryAx|error:|ofReduceBool|ofReduceNat' "$d/report";then exit 1;fi
echo 'Clean proof build passed.'
