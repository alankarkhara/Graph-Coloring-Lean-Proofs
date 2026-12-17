from itertools import product,combinations
from collections import deque
C=set(range(3))
def tree(n,E):
 g=[set() for i in range(n)]
 for i,j in E:g[i].add(j);g[j].add(i)
 return g
def path(n):return tree(n,[(i,i+1) for i in range(n-1)])
def ports(g):
 return [i for i,N in enumerate(g) for j in range(4-len(N))]
def lists(g,x):
 L=[C.copy() for v in g]
 for i,c in zip(ports(g),x):L[i].discard(c)
 return L
def dp(g,L):
 order=[0];parent={0:-1};D=[a.copy() for a in L]
 for v in order:
  for w in sorted(g[v]-{parent[v]}):parent[w]=v;order.append(w)
 for v in order[:0:-1]:
  if not D[v]:return None
  if len(D[v])==1:D[parent[v]]-=D[v]
 if not D[0]:return None
 y=[-1]*len(g)
 for v in order:y[v]=min(D[v]-{y[parent[v]] if v else -1})
 assert all(y[v] in L[v] and all(y[v]!=y[u] for u in g[v]) for v in order)
 return y
def lift(g):
 n=len(g);P=ports(g);m=n+len(P)
 G=[set() for _ in range(6*m)]
 def add(a,b):G[a].add(b);G[b].add(a)
 for j in range(6):
  for v,N in enumerate(g):
   for w in N:add(j*m+v,j*m+w)
  for i,v in enumerate(P):add(j*m+v,j*m+n+i)
 for i in range(n,m):
  for a,b in product(range(3),range(3,6)):add(a*m+i,b*m+i)
 seen={0:0};q=deque([0])
 while q:
  v=q.popleft();assert len(G[v])==4
  for u in G[v]:
   if u not in seen:seen[u]=1-seen[v];q.append(u)
   assert seen[u]!=seen[v]
 assert len(seen)==len(G)
 return len(G)
def exact(g):
 # Determine minimum arity for the base port relation by brute-force projections.
 P=ports(g);p=len(P)
 internal=[y for y in product(range(3),repeat=len(g)) if all(y[i]!=y[j] for i,N in enumerate(g) for j in N)]
 Y=[];N=[]
 for x in product(range(3),repeat=p):
  ok=any(all(x[j]!=y[i] for j,i in enumerate(P)) for y in internal)
  assert ok==(dp(g,lists(g,x)) is not None)
  (Y if ok else N).append(x)
 count=len(N)
 for k in range(1,p+1):
  for I in combinations(range(p),k):
   proj=lambda x:tuple(x[i] for i in I)
   T={proj(x) for x in Y}
   N=[x for x in N if proj(x) in T]
   if not N:return len(Y),count,k
def chains(n):
 def rec(e):
  if len(e)==n-1:
   yield e;return
  for c in range(3):
   if not e or e[-1]!=c:yield from rec(e+[c])
 return rec([])
def obstruction(n):
 g=path(n);codes=set()
 for e in chains(n):
  L=[{e[0]}]+[set(e[i:i+2]) for i in range(n-2)]+[{e[-1]}]
  assert dp(g,L) is None
  codes.add(tuple(map(frozenset,L)))
  for i,a in enumerate(L):
   for c in C-a:
    M=L.copy();M[i]=a|{c}
    assert dp(g,M) is not None
 assert len(codes)==3*2**(n-2)
 return len(codes)
if __name__=='__main__':
 for g,k in [(path(1),3),(path(2),4),(path(3),5),(path(4),6),(tree(4,[(0,i) for i in [1,2,3]]),5)]:
  ans=exact(g);assert ans[2]==k
  print('base',len(g),'lift',lift(g),'yes/no/arity',ans,flush=True)
 for n in range(2,11):print('path',n,'patterns',obstruction(n))
