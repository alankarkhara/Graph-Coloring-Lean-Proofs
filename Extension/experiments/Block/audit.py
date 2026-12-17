from itertools import combinations,product
from collections import deque
def graph(n,E):
 G=[set() for _ in range(n)]
 for i,j in E:G[i].add(j);G[j].add(i)
 assert all(len(a)==3 for a in G)
 return G
def cases():
 yield 'K33',graph(6,product(range(3),range(3,6)))
 for n,k in [(4,1),(5,2),(10,2),(8,3)]:
  yield 'GP%d_%d'%(n,k),graph(2*n,[(i,(i+1)%n) for i in range(n)]+[(n+i,n+(i+k)%n) for i in range(n)]+[(i,i+n) for i in range(n)])
 yield 'Heawood',graph(14,[(i,7+(i+d)%7) for i in range(7) for d in (0,1,3)])
 P=list(combinations(range(6),2))
 L=[J for J in combinations(range(15),3) if len(set().union(*(P[i] for i in J)))==6]
 yield 'TutteCoxeter',graph(30,[(i,15+j) for j,J in enumerate(L) for i in J])
def extend(G,U,D):
 if not U:return D
 v=min(U,key=lambda i:(-len({D[j] for j in G[i] if j in D}),i))
 for c in sorted({0,1,2}-{D[j] for j in G[v] if j in D}):
  t=extend(G,U-{v},{**D,v:c})
  if t is not None:return t
 return None
def girth(G):
 best=len(G)+1
 for i in range(len(G)):
  d={i:0};q=deque([(i,-1)])
  while q:
   v,p=q.popleft()
   for w in G[v]-{p}:
    if w in d:best=min(best,1+d[w]+d[v])
    else:d[w]=d[v]+1;q.append((w,v))
 return best
def unsafe(G,T):
 N=set().union(*(G[i] for i in T))-T
 R=set(range(len(G)))-N-T
 def rec(D,k):
  if len(D)==len(N):
   if extend(G,T,D) is not None:return False
   t=extend(G,R,D)
   return t is not None
  v=min(N-D.keys())
  for c in range(min(3,k+1)):
   if all(D.get(u)!=c for u in G[v]) and rec({**D,v:c},max(c+1,k)):return True
  return False
 return rec({},0)
def minimum(G):
 S={frozenset([v]) for v in range(len(G))};counts=[]
 while S:
  counts.append(0)
  for T in sorted(map(sorted,S)):
   counts[-1]+=1
   if not unsafe(G,set(T)):return T,counts
  S={T|{w} for T in S for v in T for w in G[v]-T}
if __name__=='__main__':
 for name,G in cases():
  T,counts=minimum(G)
  print(name,len(G),girth(G),len(T),T,counts,flush=True)
