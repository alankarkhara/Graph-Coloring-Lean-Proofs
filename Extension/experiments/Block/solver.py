from audit import cases,extend,graph
from collections import Counter,deque
from itertools import combinations
def choose(G):
 if len(G)==4:return None
 parent={0:None};q=deque([0]);owner={}
 while q:
  i=q.popleft()
  for j in sorted(G[i]):
   if j not in parent:
    parent[j]=i;q.append(j);continue
   if parent[i]==j or parent[j]==i or j<i:continue
   def path(v):
    L=[]
    while v is not None:L.append(v);v=parent[v]
    return L
   A,B=path(i),path(j)
   while len(A)>1 and len(B)>1 and A[-2]==B[-2]:A.pop();B.pop()
   C=set(A+B)
   for v in sorted(C):
    if v in owner:return C|owner[v]
    owner[v]=C
 raise AssertionError
def solve(G):
 T=choose(G)
 if T is None:return None
 order=sorted(T);seen=set(T)
 for i in order:
  for j in sorted(G[i]-seen):seen.add(j);order.append(j)
 assert len(order)==len(G)
 D={}
 for i in reversed(order[len(T):]):
  D[i]=min({0,1,2}-{D[j] for j in G[i] if j in D})
 f=extend(G,T,D)
 assert f is not None and len(f)==len(G) and all(f[i]!=f[j] for i in f for j in G[i])
 return len(T)
def generate(n):
 G=[set() for _ in range(n)]
 def rec(i):
  if i==n:
   seen={0}
   for _ in G:seen|=set().union(*(G[v] for v in seen))
   if len(seen)==n:yield G
   return
  for J in combinations([j for j in range(i+1,n) if len(G[j])<3],3-len(G[i])):
   for j in J:G[i].add(j);G[j].add(i)
   yield from rec(i+1)
   for j in J:G[i].remove(j);G[j].remove(i)
 yield from rec(0)
if __name__=='__main__':
 for n in [4,6,8]:
  counts=Counter(solve(G) for G in generate(n))
  print(n,sum(counts.values()),sorted(counts.items()))
 for name,G in cases():print(name,solve(G))
