from itertools import product,combinations
from collections import Counter
from math import perm,prod

def check(q,par,ports):
 n=len(ports); E=[(i+1,j) for i,j in enumerate(par)]
 A=range(q); V=range(n); P=[i for i in V for j in range(ports[i])]
 # Each bit indexes one proper hidden coloring. Port assignment intersects bitsets.
 sols=[x for x in product(A,repeat=n) if all(x[i]!=x[j] for i,j in E)]
 full=(1<<len(sols))-1
 masks=[[full]+[sum(1<<k for k,x in enumerate(sols) if x[i]!=a) for a in A] for i in P]
 hist=Counter();rejected=0
 for w in product(range(q+1),repeat=len(P)):
  pref=[full]
  for m,c in zip(masks,w):pref.append(pref[-1]&m[c])
  if pref[-1]:continue
  rejected+=1
  suff=full
  for i in reversed(range(len(P))):
   if w[i] and not(pref[i]&suff):break
   suff &= masks[i][w[i]]
  else:hist[sum(c>0 for c in w)]+=1
 pred=Counter();width=0
 for t in range(1,n+1):
  for F in combinations(V,t):
   edges=[e for e in E if set(e)<=set(F)]
   if len(edges)!=t-1:continue
   d={v:sum(v in e for e in edges) for v in F}
   if any(q-d[v]>ports[v] for v in F):continue
   size=(q-2)*t+2
   if all(not ports[v] or d[v]<q for v in F):width=max(width,size)
   count=perm(q,d[F[0]])*prod(perm(q-1,d[v]-1) for v in F[1:])
   pred[size]+=count*prod(perm(ports[v],q-d[v]) for v in F)
 assert hist==pred,(q,par,ports,hist,pred)
 print(q,par,ports,(q+1)**len(P),rejected,dict(sorted(hist.items())),width)
for q,par,ports in [(3,[],[4]),(3,[0],[3,3]),(3,[0,1],[2,1,2]),(3,[0,0,0],[0,2,2,2]),(3,[0,0,0],[1,2,2,2]),(3,[0,0,0,1,1],[1,1,2,2,2,2]),(4,[0],[3,3]),(4,[0,1],[3,2,3]),(3,[0,1],[1,1,2])]:check(q,par,ports)
