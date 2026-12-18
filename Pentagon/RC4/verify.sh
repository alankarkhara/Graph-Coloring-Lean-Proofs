#!/bin/sh
set -eu
cd "$(dirname "$0")"
mode=${1:-all}
case "$mode" in all|lean|finite|metadata) ;; *) echo "Use all, lean, finite or metadata" >&2; exit 2;; esac
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 audit-map.py
if [ "$mode" = metadata ]; then exit 0; fi
if [ "$mode" != finite ]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.12.0
    version=$(lean --version)
    case "$version" in *"version 4.12.0,"*) printf '%s\n' "$version";; *) echo "Expected Lean 4.12.0; got $version" >&2; exit 1;; esac
fi
case "$mode" in
    all) (cd RC3 && sh verify.sh all); (cd NewProofs && sh verify.sh);;
    lean) (cd RC3 && sh verify.sh lean); (cd NewProofs && sh verify.sh);;
    finite) (cd RC3 && sh verify.sh finite);;
esac
echo "Pentagon RC4 proof-only checks passed ($mode)"
