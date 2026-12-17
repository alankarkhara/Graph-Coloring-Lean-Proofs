from itertools import combinations,product
from collections import Counter
for n in range(3,7):
 E=list(combinations(range(n),2))
 def edges(x):return sum((x[i]==x[j])<<h for h,(i,j) in enumerate(E))
 # Fix the first edge's colors via restricted-growth words (canonical set partitions).
 def gen(w):
  if len(w)==n:yield w;return
  for a in range(min(3,max(w)+2)):yield from gen(w+(a,))
 part=list(gen((0,)))
 P=[]
 for x in part:
  if max(x)==2:
   M=0
   for m in range(1<<n):
    sides=[{m>>i&1 for i in range(n) if x[i]==a} for a in range(3)]
    if {0} in sides and {1} in sides:M|=1<<m
   sizes=[x.count(i) for i in range(3)]
   assert M.bit_count()==2*sum(2**a for a in sizes)-6
   P.append((edges(x),M,max(sizes)-min(sizes)<=1))
 bip=[edges(x) for x in part if max(x)<2]
 t,r=divmod(n,3);bound=2*((3-r)*2**t+r*2**(t+1))-6
 ct=Counter()
 for G in range(1<<len(E)):
  if any(not e&G for e in bip):continue
  ok=[(m,b) for e,m,b in P if not e&G]
  if not ok:continue
  U=0
  for m,b in ok:U|=m
  assert U.bit_count()>=bound and ((U.bit_count()==bound)==(len(ok)==1 and ok[0][1]))
  ct[U.bit_count()==bound]+=1
 print(n,bound,sum(ct.values()),ct[True])
