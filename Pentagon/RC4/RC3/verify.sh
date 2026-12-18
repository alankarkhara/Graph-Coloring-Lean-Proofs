#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "${1:-all}" in all|lean|finite) ;; *) echo 'Use all, lean or finite' >&2; exit 2;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "${1:-all}" != finite ]; then
    root=$(pwd)
    lean --version
    cp *.lean "$tmp/"
    (
      cd "$tmp"
      export LEAN_PATH=.
      for f in Counting Structure Boundary Contexts Chain Pentagon Geometry Multiplicity CutSearch Cuts RankBase BlockRank Span Width Girth Graph Connected Affine Solver Compile Coloring Results Dual Construct Witness Main Linear Selected Triangular Assembly Kernel Dimension Sharp Deficit Neighbors Recover Incidence Proposition Cost Inventory BlockSpace EdgeList Isolation BlockGeometry Paper Minimum Fast ChainSolver Tests Recognition Cover Recognize Census Complete Extra Words Rows Values Export; do
        echo "Checking $f"
        lean -o "$f.olean" "$f.lean"
      done
      sh "$root/audit_lean.sh" "$root"
    )
fi
if [ "${1:-all}" != lean ]; then
    python3 chain_certificate.py 5
    python3 audit.py
    cp Span.lean basis_gen.py derive_rank.py generate.py structure_gen.py Boundary.tail Structure.tail chain_certificate.py "$tmp/"
    (cd "$tmp" && python3 generate.py && python3 structure_gen.py && python3 derive_rank.py > BlockRank.lean && python3 basis_gen.py > Selected.lean)
    cmp Boundary.lean "$tmp/Boundary.lean"
    cmp Structure.lean "$tmp/Structure.lean"
    cmp BlockRank.lean "$tmp/BlockRank.lean"
    cmp Selected.lean "$tmp/Selected.lean"
fi
echo "Pentagon checks passed (${1:-all})"
