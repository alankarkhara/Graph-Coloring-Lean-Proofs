import chain_certificate as ch
from itertools import product,permutations
W=[w for w in product(range(3),repeat=6) if all(x!=y for x,y in zip(w,w[1:]))]
N=[w for w in W if w[:2]==(0,1)]
with open('Boundary.lean','w') as o:
 o.write('import Std\nnamespace Boundary\nset_option maxRecDepth 4096\n')
 for i,B in enumerate((ch.END,ch.MID,ch.END)):
  A=list(map(set,B))
  C=[tuple(s[c[j]] for j in range(len(B))) for c in ch.color(A) for s in permutations(range(3))]
  X=[N if i else [None], W if i==1 else N if not i else [None]]
  m=[[] for _ in range(5)]
  for k,c in enumerate(C):m[ch.pos(c,ch.witness[i])].append(1<<k)
  pools=list(map(sum,m))
  left={x:sum(1<<k for k,c in enumerate(C) if x is None or ch.compatible(x,c)) for x in X[0]}
  right={y:sum(1<<k for k,c in enumerate(C) if y is None or ch.compatible(c[6*i:],y)) for y in X[1]}
  seq=[]
  for x,y in product(*X):
   good=[left[x]&right[y]&mask for mask in pools if left[x]&right[y]&mask]
   for z in good[:3]:seq.extend(C[(z&-z).bit_length()-1])
  o.write(f'def edges{i} : List (Nat × Nat) := {ch.edges(A)}\ndef pent{i} : List Nat := {list(ch.witness[i])}\n')
  o.write(f'def data{i} : String := "'+''.join(map(str,seq))+'"\n')
 o.write(open('Boundary.tail').read())
