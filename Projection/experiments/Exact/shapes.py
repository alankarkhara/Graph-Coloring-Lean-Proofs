import sys
sys.path.insert(0,'../Bounds')
from envelope import graph,code,subs,grow
from check import root,splits,center
from itertools import product
from functools import lru_cache
# Independent of center recurrence: enumerate all unrooted shapes and all connected subsets.
batch={()}; observed={}
for n in range(1,13):
 for t in batch:
  G=graph(t)
  degrees=[(len(d),max(d.values())) for d in subs(G)]
  for q in range(max(4,max(map(len,G))),7):
   m=max(h for h,d in degrees if d<q)
   for k in range(m,13):
    observed.setdefault((q,k,n),set()).add(t)
 if n<12:batch=grow(batch)
for q in (4,5,6):
 b=q-2
 A,R=root(b,12)
 @lru_cache(None)
 def branch(s):
  if not s:return {None}
  out=set()
  for t in R[s]:
   for r in product(*(branch(x) for x in (t[0],)+t)):
    out.add(tuple(sorted(x for x in r if x is not None)))
  return out
 for k in range(1,13):
  best=center(b,k,A)[0]
  if best>12:break
  generated=set()
  for t in splits(k-1,b+1):
   if t[-1]>k//2 or 1+A[t[0]]+sum(A[x] for x in t)!=best:continue
   for r in product(*(branch(x) for x in (t[0],)+t)):
    tree=tuple(x for x in r if x is not None)
    generated.add(code(graph(tree)))
  assert best==max(n for (u,h,n) in observed if (u,h)==(q,k))
  assert generated==observed[q,k,best]
  print(q,k,best,len(generated))
