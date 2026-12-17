from itertools import combinations,product
from collections import Counter,deque
def make():
 P=[x for x in product(range(3),repeat=4) if next((i for i in x if i),0)==1]
 def perp(x,y):return (x[0]*y[2]+x[1]*y[3]-x[2]*y[0]-x[3]*y[1])%3==0
 L=sorted({tuple(i for i,z in enumerate(P) if perp(x,z) and perp(y,z))
     for x,y in combinations(P,2) if perp(x,y)})
 assert len(P)==len(L)==40
 G=[set() for _ in range(80)]
 for j,line in enumerate(L,40):
  for i in line:G[i].add(j);G[j].add(i)
 assert all(len(N)==4 for N in G)
 return G
def girth(G):
 best=len(G)+1
 for r in range(len(G)):
  d={r:0};q=deque([(r,-1)])
  while q:
   v,p=q.popleft()
   for w in G[v]-{p}:
    if w in d:best=min(best,d[v]+d[w]+1)
    else:d[w]=d[v]+1;q.append((w,v))
  assert len(d)==len(G)
 return best
G=make();V=set(range(80));base={v:int(v>=40) for v in V}
assert girth(G)==8
print('connected graph',len(G),sum(map(len,G))//2,girth(G))
def block(T):
 low=[v for v in T if len(G[v]&T)<=1]
 f={v:base[v] for v in V-T}
 if low:
  v=min(low);a,b=sorted(G[v]-T)[:2]
  f[a]=base[v];f[b]=2
  for i in G[a]-T:f[i]=2
  assert len({f[i] for i in G[v]-T})==3
  mode='single'
 else:
  D={v for v in T if len(G[v]&T)==2}
  u,v=next((u,v) for u in sorted(D) for v in sorted(G[u]&D))
  for w in (u,v):
   a=min(G[w]-T);f[a]=base[w]
   for i in G[a]-T:f[i]=2
  for w in (u,v):assert {f[i] for i in G[w]-T}=={0,1}
  mode='pair'
 assert all(f[i]!=f[j] for i in f for j in G[i]-T)
 return mode
S={frozenset([i]) for i in V}
for k in range(1,9):
 print(k,sorted(Counter(block(T) for T in S).items()),flush=True)
 if k<8:S={T|{j} for T in S for i in T for j in G[i]-T}
def rainbow(f,T):return len({f[i] for i in T})==3
count=0
for v in V:
 N=sorted(G[v]);side={i for i in V if base[i]!=base[v]}
 triples=list(combinations(N,3))
 for a,b in combinations(N,2):
  f=dict.fromkeys(side,1);f[a]=0;f[b]=2
  assert [w for w in sorted(V-side) if rainbow(f,G[w])]==[v]
  assert sum(rainbow(f,t) for t in triples)==2
  count+=1
print('isolated obstructions',count)
T=list(combinations(range(4),3))
good=[]
for mask in range(16):
 if all((len(set(x))<3)==all(not rainbow(x,t) for j,t in enumerate(T) if mask>>j&1)
        for x in product(range(3),repeat=4)):good.append(mask)
assert sorted(m.bit_count() for m in good)==[3,3,3,3,4]
print('exact triple subsets',good)
