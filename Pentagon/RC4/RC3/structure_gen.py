import chain_certificate as ch
from pathlib import Path
with open('Structure.lean','w') as f:
 f.write('import Std\nnamespace Structure\nset_option maxRecDepth 4096\n')
 for t,B in enumerate((ch.END,ch.MID)):
  A=list(map(set,B));E=ch.edges(A);P=sorted(ch.pents(A));D=dict.fromkeys(E,0)
  R=[]
  for i,q in enumerate(P):
   r=[0]*len(E)
   for u,v in zip(q,q[1:]+q[:1]):
    e=tuple(sorted((u,v)));D[e]|=1<<i;r[E.index(e)]=1 if u<v else 2
   R.append(r)
  H={}
  for i,r in enumerate(R):
   r=r+[int(i==j) for j in range(len(P))]
   for k in range(len(E)):
    if r[k]:
     if k not in H:
      H[k]=[x*r[k]%3 for x in r];break
     r=[(x-r[k]*y)%3 for x,y in zip(r,H[k])]
  K=sorted(H)
  for k in K[::-1]:
   for j in K:
    if j<k:H[j]=[(x-H[j][k]*y)%3 for x,y in zip(H[j],H[k])]
  f.write(f'def e{t} : List (Nat × Nat) := {E}\n')
  f.write(f'def p{t} : List (List Nat) := {list(map(list,P))}\n')
  f.write(f'def col{t} : List Nat := {K}\n')
  f.write(f'def inv{t} : List (List Nat) := {[H[k][len(E):] for k in K]}\n')
 f.write(Path('Structure.tail').read_text())
