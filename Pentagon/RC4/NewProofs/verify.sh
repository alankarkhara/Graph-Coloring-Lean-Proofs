#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
home=$PWD
cp *.lean "$tmp"
cd "$tmp"
export LEAN_PATH=.
lean --version
for m in Wide Interface Cuts Boundary7 Overlap Join Color GridPeel Scan Search7 Schedule Verified9 Patch Targets Faces Width7 ExactGrid EndRank Transport Five Belts Product7 Full Short Placement Witness7 Marks Normal Bridge Order7 Connected7 Slots Channels Regular Degree Separation CoreSmall Girth7 Family7 CountWords Pairing EdgeCount SmallCut Eliminate Forest Shore Uniform NoFlip Axes RimCut StripCut SplitCost Round AllCuts FullMarks Orientation Inventory7 Supports GlobalBounds Seams7 Integrate7 Linear7 Dimension7 Basis7 Rank7 WalkCount Minima7 WidthMin LabelCost Theorem8 Plan9 Replay9 Undirected DeltaMin Correspondence; do
 echo "Checking $m"
 lean -o "$m.olean" "$m.lean"
done
lean Trust7.lean >checked.tsv
cmp checked.tsv "$home/trust.tsv"
echo "Axiom inventory passed"
