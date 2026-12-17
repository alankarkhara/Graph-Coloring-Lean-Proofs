from itertools import combinations,permutations
from adaptive import adaptive
from stress import hard
def split(n,E):
 nodes=0;parts=[]
 def rec(V,F):
  nonlocal nodes
  G={i:set() for i in V}
  for i,j in F:G[i].add(j);G[j].add(i)
  for k in range(3):
   for X in combinations(F,k):
    for i,j in X:G[i].remove(j);G[j].remove(i)
    root=min(V);A={root};stack=[root]
    while stack:
     u=stack.pop();stack.extend(G[u]-A);A.update(G[u])
    for i,j in X:G[i].add(j);G[j].add(i)
    B=V-A
    if not B:continue
    a=rec(A,[(i,j) for i,j in F if i in A and j in A])
    b=rec(B,[(i,j) for i,j in F if i in B and j in B])
    if a is None or b is None:return None
    for p in permutations(range(3)):
     f={**a,**{i:p[c] for i,c in b.items()}}
     if all(f[i]!=f[j] for i,j in F):return f
    raise AssertionError
  I=sorted(V);idx={v:i for i,v in enumerate(I)}
  f,stats=adaptive(len(V),[(idx[i],idx[j]) for i,j in F])
  nodes+=stats[1];parts.append(len(I))
  return None if f is None else dict(zip(I,f))
 out=rec(set(range(n)),E)
 if out is not None:assert all(out[i]!=out[j] for i,j in E)
 return out,nodes,sorted(parts)
if __name__=='__main__':
 for k in [1,2,3,6,12]:
  n,E=hard(k);f,nodes,P=split(n,E)
  assert f is None and max(P)<=15
  print(k,n,nodes,P)
 for n in range(1,6):
  A=list(combinations(range(n),2))
  for m in range(1<<len(A)):
   E=[e for i,e in enumerate(A) if m>>i&1]
   assert (split(n,E)[0] is None)==(adaptive(n,E)[0] is None)
 print('small graph comparisons passed')
