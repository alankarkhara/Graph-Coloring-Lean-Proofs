from itertools import product,combinations
# After deleting the two vertices on the smaller side of K2,3 or K2,4
# all remaining colors are unconstrained. A word extends iff it omits a color.
for n in (3,4):
 words=list(product(range(3),repeat=n))
 good=[w for w in words if any(all(x!=c for x in w) for c in range(3))]
 bad=set(words)-set(good)
 tests=[]
 for s in combinations(range(n),3):
  proj=lambda w:tuple(w[i] for i in s)
  allow=set(map(proj,good))
  tests.append({w for w in bad if proj(w) not in allow})
 best=next(k for k in range(len(tests)+1) if any(set().union(*a)==bad for a in combinations(tests,k)))
 assert best=={3:1,4:3}[n]
 print('Extension K2,',n,'total',len(words),'rejected',len(bad),'joint optimum',best,'separate sum',best*2)
# Check every four-color center tuple WITHOUT assuming saturation or equal smallest terms.
A=[0]
for s in range(1,26):
 A.append(max(1+A[i]+A[j]+A[k] for k in range(s) for j in range(k+1) for i in range(j+1) if j+k==s-1))
from itertools import combinations_with_replacement
for k in range(1,51):
 vals=[(1+sum(A[x] for x in u),u) for u in combinations_with_replacement(range(k//2+1),4) if sum(u[1:])<=k-1]
 best=max(vals)[0]
 assert all(u[0]==u[1] and sum(u[1:])==k-1 for v,u in vals if v==best)
 S=k+2;P=max(2**j for j in range(7) if 3*2**j<=2*S)
 D=lambda m:sum(2**j.bit_count() for j in range(m))
 assert 2*best+2==D(P)+D(S-P)
print('Projection all unsaturated and saturated center candidates K=1..50 PASS')
# Assign a bit to each mask. Enumerate all proper coloring witnesses via edge-subset DP.
for n in range(3,7):
 edges=list(combinations(range(n),2));m=len(edges)
 masks=[0]*(1<<m);part=[set() for _ in masks]
 for c in product(range(3),repeat=n):
  e=sum(1<<j for j,(a,b) in enumerate(edges) if c[a]!=c[b])
  masks[e]|=sum(1<<w for w in range(1<<n) if all(t==2 or (w>>i)&1==t for i,t in enumerate(c)))
  part[e].add(tuple(sorted(sum(1<<i for i,x in enumerate(c) if x==j) for j in range(3))))
 for j in range(m):
  for i in range(1<<m):
   if not i>>j&1:
    masks[i]|=masks[i|1<<j];part[i].update(part[i|1<<j])
 hits=eq=0;t,r=divmod(n,3);bound=2*((3-r)*2**t+r*2**(t+1))-6
 for bits,ps in zip(masks,part):
  if not ps or any(0 in p for p in ps):continue
  hits+=1;eq+=bits.bit_count()==bound
  sizes=[x.bit_count() for x in next(iter(ps))]
  assert bits.bit_count()>=bound and (bits.bit_count()==bound)==(len(ps)==1 and max(sizes)-min(sizes)<=1)
 print('Masks n',n,'graphs',len(masks),'chromatic 3',hits,'equality',eq)
