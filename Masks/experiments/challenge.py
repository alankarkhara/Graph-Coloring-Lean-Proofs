from itertools import product,combinations
from math import prod
from collections import Counter

# Incidence graph of a symplectic space over a prime field.
def geometry(p):
 points=[x for x in product(range(p),repeat=4) if next((a for a in x if a),0)==1]
 def norm(x):
  a=pow(next(z for z in x if z),-1,p)
  return tuple(z*a%p for z in x)
 def perp(a,b):return (a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2])%p==0
 index={v:i for i,v in enumerate(points)}
 def line(a,b):
  return tuple(sorted([index[b]]+[index[norm([(x+c*y)%p for x,y in zip(a,b)])] for c in range(p)]))
 lines=sorted({line(a,b) for a,b in combinations(points,2) if perp(a,b)})
 n=len(points);G=[set() for _ in range(2*n)]
 for j,L in enumerate(lines,n):
  for v in L:G[v].add(j);G[j].add(v)
 assert all(len(N)==p+1 for N in G)
 for v in range(2*n):
  seen={v};front=seen
  for k in range(3):
   front=set().union(*(G[u] for u in front))-seen;seen=seen|front
   assert len(front)==(p+1)*p**k
 # Each consecutive pair is orthogonal, opposite pairs are not.
 vs=[index[tuple(int(k==j) for k in range(4))] for j in [0,2,1,3]]
 S=set(vs)
 for u,v in zip(vs,vs[1:]+vs[:1]):
  l,=G[u]&G[v];S.add(l)
 assert all(len(G[v]&S)==2 for v in S)
 return G,S,n
def patches(p,q):
 G,S,n=geometry(p);V=set(range(2*n));side=lambda i:int(i>=n)
 def test(T,U):
  f={i:side(i) for i in V-T}
  for u in U:
   W=sorted(G[u]-T);colors=list(range(q))
   if len(U)==2:colors.remove(2)
   for i,c in zip(W,colors):
    f[i]=c
    if c==side(u):
     for j in G[i]-T:f[j]=2
  assert all(f[i]!=f[j] for i in f for j in G[i]-T)
  A=[set(range(q))-{f[i] for i in G[u]-T} for u in U]
  assert not any(len(set(row))==len(row) for row in product(*A))
 for i in V:test({i},[i])
 for i in S:
  for j in S&G[i]:test(S,[i,j])
 print('degree, colors, singleton, oriented pair',p+1,q,len(V),16)
for p,q in [(3,3),(5,3),(5,4),(5,5)]:patches(p,q)

# Direct set projections on words, with no subtree-based pruning or port compression.
def width(n,E,p,q,expect):
 I=[i for i,s in enumerate(p) for _ in range(s)]
 sols=[a for a in product(range(q),repeat=n) if all(a[i]!=a[j] for i,j in E)]
 yes=set();bad=set()
 for w in product(range(q),repeat=len(I)):
  (yes if any(all(w[j]!=a[i] for j,i in enumerate(I)) for a in sols) else bad).add(w)
 total=len(bad);k=0
 while bad:
  k+=1
  for J in combinations(range(len(I)),k):
   proj=lambda x:tuple(x[j] for j in J)
   Y={proj(y) for y in yes};bad={x for x in bad if proj(x) in Y}
   if not bad:break
 assert k==expect,(p,q,k)
 print('ports, colors, words, rejected, width',p,q,len(yes)+total,total,k)
for q in [3]:
 width(3,[(0,1),(1,2),(2,0)],[q-1]*3,q, max(2*q-2,3*(q-2)))
width(3,[(0,1),(1,2)],[2,1,2],3,5)
width(3,[(0,1),(1,2)],[1,1,2],3,0)
width(4,[(0,1),(0,2),(0,3)],[1,2,2,2],3,5)
width(4,[(0,1),(0,2),(0,3)],[0,2,2,2],3,6)
width(2,[(0,1)],[3,3],4,6)
width(4,[(0,1),(1,2),(2,3)],[2,1,1,2],3,6)
# Partition and mask enumeration, independent of graph generation.
def check(n):
 A=list(combinations(range(n),2));F=[]
 def gen(w):
  if len(w)==n:yield w;return
  for v in range(max(w)+2):yield from gen(w+(v,))
 for t in gen((0,)):
  q=1+max(t)
  if q<3:continue
  E=sum((t[i]==t[j])<<j0 for j0,(i,j) in enumerate(A))
  X=[t.count(i) for i in range(q)]
  count=0
  for m in product(range(2),repeat=n):
   parts=[set(m[j] for j in range(n) if t[j]==i) for i in range(q)]
   count+=({0} in parts and {1} in parts)
  assert count==2**n-2*prod(2**x-1 for x in X)+prod(2**x-2 for x in X)
  a,r=divmod(n,q);s=[a]*(q-r)+[a+1]*r
  low=2**n-2*prod(2**x-1 for x in s)+prod(2**x-2 for x in s)
  assert (count==low)==(sorted(X)==s) and count>=low
  F.append((q,E,count))
 print('partitions',n,len(F))
for n in range(3,8):check(n)
