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
def brute(L,E):
 return any(all(f[u]!=f[v] for u,v in E) for f in product(*L))
def arc(L,E):
 L=list(map(set,L))
 while True:
  changed=False
  for a,b in E:
   for u,v in [(a,b),(b,a)]:
    if len(L[u])==1 and L[u]&L[v]:L[v]-=L[u];changed=True
  if not all(L):return False
  if not changed:return True
def width(n):
 Y=[];B=[]
 for x in product(range(3),repeat=2*n):
  L=lists(x);s=brute(L,cycle(n))
  assert s==(solve(L,cycle(n)) is not None)
  (Y if s else B).append(x)
 ct=len(B)
 for k in range(1,2*n+1):
  for I in combinations(range(2*n),k):
   proj=lambda x:tuple(x[i] for i in I)
   S={proj(x) for x in Y}
   B=[x for x in B if proj(x) in S]
   if not B:return len(Y),ct,k
def witness(n):
 if n==3:return [1,2,1,2,0,0]
 if n==4:return [1,2,1,1,0,0,0,2] # edge labels 0,2,1
 # n-2 edge colors starting and ending in 0
 e=[i%2 for i in range(n-2)]
 if e[-1]:e[-2:]=[2,0]
 return [1,2]+[3-a-b for a,b in zip(e,e[1:]) for _ in range(2)]+[1,2,0,0]
def minimal(n):
 x=witness(n);E=cycle(n)
 assert len(x)==2*n and not brute(lists(x),E)
 for I in combinations(range(2*n),n):
  L=[set(C) for _ in range(n)]
  for i in I:L[i//2].discard(x[i])
  if not brute(L,E):return False,I
 return True
if __name__=='__main__':
 for n in [3,4,5]:
  ans=width(n);assert ans[2]==n+1;print("projection",n,ans,flush=True)
 for n in range(3,10):
  assert minimal(n) is True;print("lower",n,True,flush=True)
 A=[set(I) for k in [1,2] for I in combinations(range(3),k)]
 for n in range(3,7):
  E=cycle(n);ct=Counter()
  for L in product(A,repeat=n):
   s=solve(L,E) is not None
   assert s==brute(L,E)
   a=arc(L,E)
   assert (a and not s)==bool(n%2 and len(L[0])==2 and all(t==L[0] for t in L))
   ct[s,a]+=1
  print('arc',n,sorted(ct.items()),flush=True)
 for E in [list(combinations(range(4),2)),cycle(6)+[(0,3),(1,4),(2,5)]]:
  n=1+max(max(e) for e in E);ct=0
  for L in product(A,repeat=n):
   s=solve(L,E) is not None;assert s==brute(L,E);ct+=s
  print('overlap',n,len(E),ct,6**n,flush=True)
