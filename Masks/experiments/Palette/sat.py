from itertools import combinations,product
from collections import Counter
C=set(range(3))
def cycle(n):return [(i,(i+1)%n) for i in range(n)]
def lists(x):return [C-set(x[i:i+2]) for i in range(0,len(x),2)]
def solve(L,E):
 if not all(L):return None
 P=[sorted(A) if len(A)==2 else [min(A)]*2 for A in L]
 N=2*len(P);G=[[] for _ in range(N)];R=[[] for _ in G]
 def add(i,j):G[i].append(j);R[j].append(i)
 for u,v in E:
  for i,j in product(range(2),repeat=2):
   if P[u][i]==P[v][j]:
    a,b=2*u+i,2*v+j
    add(a,b^1);add(b,a^1)
 # Iterative Kosaraju
 order=[];seen=set()
 for v in range(N):
  stack=[v]
  while stack:
   x=stack.pop()
   if x<0:order.append(~x);continue
   if x in seen:continue
   seen.add(x);stack.append(~x);stack.extend(G[x])
 comp=[-1]*N
 for i,v in enumerate(reversed(order)):
  stack=[v]
  while stack:
   x=stack.pop()
   if comp[x]!=-1:continue
   comp[x]=i;stack.extend(R[x])
 if any(comp[i]==comp[i+1] for i in range(0,N,2)):return None
 f=[p[comp[2*i]<comp[2*i+1]] for i,p in enumerate(P)]
 assert all(f[i] in L[i] for i in range(len(P))) and all(f[u]!=f[v] for u,v in E)
 return f
