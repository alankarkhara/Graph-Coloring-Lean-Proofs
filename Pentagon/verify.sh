#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "${1:-all}" in all|lean|finite) ;; *) echo 'Use all, lean or finite' >&2; exit 2;; esac
if [ -f SHA256SUMS ]; then sha256sum -c SHA256SUMS; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "${1:-all}" != finite ]; then
    lean --version
    cp *.lean "$tmp/"
    (
      cd "$tmp"
      export LEAN_PATH=.
      for f in Counting Structure Boundary Contexts Chain Pentagon Geometry Multiplicity; do
        echo "Checking $f"
        lean -o "$f.olean" "$f.lean"
      done
    )
fi
if [ "${1:-all}" != lean ]; then
    python3 chain_certificate.py 5
    python3 audit.py
    cp generate.py structure_gen.py Boundary.tail Structure.tail chain_certificate.py "$tmp/"
    (cd "$tmp" && python3 generate.py && python3 structure_gen.py)
    cmp Boundary.lean "$tmp/Boundary.lean"
    cmp Structure.lean "$tmp/Structure.lean"
fi
echo "Pentagon checks passed (${1:-all})"
