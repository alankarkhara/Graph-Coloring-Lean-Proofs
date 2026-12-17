#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "${1:-all}" in
  quick|all|lean|finite|Extension) ;;
  *) echo 'Usage: sh verify.sh [quick|lean|finite|all|Extension|Projection|Masks]' >&2; exit 2 ;;
esac
python3 -B integrity.py
python3 --version
case "${1:-all}" in
  quick) exec python3 -B reproduce.py --quick ;;
  finite) exec python3 -B reproduce.py ;;
  Extension|Projection|Masks) targets="$1" ;;
  *) targets="Extension" ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for project in $targets; do
  echo "Rebuilding $project"
  sh "$project/formal.sh" >"$tmp/$project" 2>&1 || { cat "$tmp/$project"; exit 1; }
  python3 -B - "$project" "$tmp/$project" <<'PY'
import pathlib,re,sys
project,report=sys.argv[1:]
log=pathlib.Path(report).read_text()
expected={str(p.relative_to(project).with_suffix('')) for p in pathlib.Path(project).rglob('*.lean')}
if set(re.findall('^Building (.*)$',log,re.M)) != expected:sys.exit('Incomplete build coverage')
if re.search(r'warning:|error:|sorryAx|ofReduce(Bool|Nat)',log):sys.exit('Unexpected Lean output')
if not log.endswith('Clean proof build passed.\n'):sys.exit('Missing success marker')
baseline=(pathlib.Path(project)/'formal.log').read_text()
if log.splitlines()[1:]!=baseline.splitlines()[1:]:sys.exit('Build differs from recorded proof log')
print(project,len(expected),'files, proof log matched')
PY
done
case "${1:-all}" in all|lean|Extension) sh Sparse/check.sh ;; esac
if [ "${1:-all}" = all ]; then python3 -B reproduce.py; fi
