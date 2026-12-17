from sat import solve
from itertools import combinations
def adaptive(n,edges):
 # Classes are sets of original vertex indices. Every merge is logically forced.
 B=[{i} for i in range(n)]
 nodes=leaves=0
 def result(f):
  if f is None:return None,(n-len(B),nodes,leaves)
  out=[None]*n
  for i,A in enumerate(B):
   for v in A:out[v]=f[i]
  assert all(out[i]!=out[j] for i,j in edges)
  return out,(n-len(B),nodes,leaves)
 while True:
  rep={x:i for i,A in enumerate(B) for x in A}
  E=sorted(set(tuple(sorted((rep[i],rep[j]))) for i,j in edges))
  if any(i==j for i,j in E):return result(None)
  G=[set() for _ in B]
  for i,j in E:G[i].add(j);G[j].add(i)
  pair=next((sorted(G[i]&G[j])[:2] for i,j in E if len(G[i]&G[j])>=2),None)
  if pair is None:break
  i,j=pair;B[i].update(B.pop(j))
 def visit(D):
  nonlocal nodes,leaves
  nodes+=1
  L=[({D[i]} if i in D else {0,1,2})-{D[j] for j in N if j in D} for i,N in enumerate(G)]
  if not all(L):return None
  U={i for i,l in enumerate(L) if len(l)==3}
  if not U:
   leaves+=1;return solve(L,E)
  v=min(U,key=lambda i:(-len(G[i]&U),i))
  for c in range(3):
   f=visit({**D,v:c})
   if f is not None:return f
  return None
 if not E:return result([0]*len(B))
 i,j=E[0]
 return result(visit({i:0,j:1}))
