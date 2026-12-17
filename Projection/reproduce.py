"""Recompute finite outputs and fail on any discrepancy."""
from pathlib import Path
import subprocess,sys,difflib
base=Path(__file__).resolve().parent/'experiments'
def run(name):
    p=base/name
    return subprocess.check_output([sys.executable,'-B',p.name],cwd=p.parent,text=True)
def check(name,out,expected):
    if out!=expected:
        print(''.join(difflib.unified_diff(expected.splitlines(True),out.splitlines(True)))[:3000])
        raise SystemExit('Mismatch '+name)
    print('PASS',name,flush=True)
def recorded(file):
    return (base/file).read_text()
def after(file):
    return recorded(file).split('Python 3.',1)[1].split('\n',1)[1]
pairs=[('Editorial/examples','examples.log'),('compare_orders','orders.csv'),('transfer_star','transfer_star.txt'),('polynomial_check','polynomial_check.txt'),('Bounds/powers','powers.txt'),('challenge-credit','challenge-credit.log'),
       ('challenge','challenge.txt'),('extra','extra.txt'),('counts','counts.txt'),('Block/solver','solver.txt'),
       ('Palette/stress','runs.txt'),('Palette/split','split.txt')]
pairs.extend((s+'/audit','results.txt') for s in ['Block','Canopy','Loop','Palette','Quartic'])
pairs=[(a,b) for a,b in pairs if (base/(a+'.py')).exists()]
pairs.append(('Next/primes','output.txt'))
if sys.flags.optimize:raise SystemExit('Enable assertions')
for name,log in (pairs[:1] if '--quick' in sys.argv else pairs):
    check(name,run(name+'.py'),recorded(str(Path(name).parent/log)))
if '--quick' not in sys.argv:
    check('envelope',run('Bounds/envelope.py'),after('Bounds/checked.log'))
    check('digit and shape checks',run('Exact/check.py')+'q K maximum_order number_of_shapes\n'+run('Exact/shapes.py'),after('Exact/results.log'))
