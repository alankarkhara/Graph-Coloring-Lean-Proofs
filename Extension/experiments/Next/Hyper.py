from itertools import combinations,product
from math import comb
for n in range(5,8):
 q=n-2
 def gen(x):
  if len(x)==n:
   if max(x)==q-1:yield x
   return
  for j in range(min(q,max(x)+2)):yield from gen(x+(j,))
 E=list(combinations(range(n),2))
 tests={sum(1<<k for k,(i,j) in enumerate(E) if len(set(x[t] for t in range(n) if t not in (i,j)))==q) for x in gen((0,))}
 def cyc(a):
  return sum(1<<E.index(tuple(sorted(e))) for e in zip(a,a[1:]+a[:1]))
 bad={cyc(a) for a in combinations(range(n),3)}
 for i,j,k,l in combinations(range(n),4):
  bad.update(cyc(a) for a in [(i,j,k,l),(i,k,j,l),(i,j,l,k)])
 assert tests==bad
 best=max(m.bit_count() for m in range(1<<len(E)) if all(m&b!=b for b in bad))
 print(n,q,len(tests),best,len(E)-best)
