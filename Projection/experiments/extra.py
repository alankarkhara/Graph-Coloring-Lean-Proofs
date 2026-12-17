from itertools import product, combinations
from collections import Counter
def audit(q,n,cycle=False,star=False):
 E=[(i,i+1) for i in range(n-1)]+([(0,n-1)] if cycle else [])
 if star:E=[(0,i) for i in range(1,n)]
 P=[i for i in range(n) for j in range(q+1-sum(i in e for e in E))]
 C=range(q)
 # Full extension search, encoded as bits of the set of possible hidden colorings.
 Y=[f for f in product(C,repeat=n) if all(f[i]!=f[j] for i,j in E)]
 permit=[[sum(1<<i for i,f in enumerate(Y) if f[v]!=c) for c in C] for v in P]
 counts=Counter()
 # Permutations within a group of ports preserve the witness size. Use displayed
 # color sets and exact multiplicities. A minimum witness needs no duplicate color.
 groups=[]
 for v in range(n):
  groups.append(Counter(tuple(sorted(set(t))) for t in product(C,repeat=P.count(v))))
 for ss in product(*groups):
  multi=1;constraints=[]
  for v,row in enumerate(ss):
   multi*=groups[v][row]
   constraints.extend(permit[P.index(v)][c] for c in row)
  H=(1<<len(Y))-1
  k=len(constraints)
  for a in constraints:H&=a
  if H:counts[0]+=multi;continue
  def rec(i,h,c):
   nonlocal k
   if not h:k=min(k,c);return
   if c+1>=k or i==len(constraints):return
   if h&suffix[i]:return
   if h&constraints[i]!=h:rec(i+1,h&constraints[i],c+1)
   rec(i+1,h,c)
  suffix=[(1<<len(Y))-1]*(k+1)
  for i in reversed(range(k)):suffix[i]=suffix[i+1]&constraints[i]
  rec(0,suffix[-1],0)
  counts[k]+=multi
 assert max(counts)==((max(2*q-2,3*(q-2))) if cycle and n==3 else n*(q-2)+2-int(cycle)) and sum(counts.values())==q**len(P)
 print(q,n,cycle,len(P),sum(counts.values()),counts[0],max(counts),flush=True)
for q,n,c in [(4,1,0),(4,2,0),(4,3,0),(4,3,1),(4,4,1),(5,2,0),(5,3,1),(5,4,1),(4,5,1)]:
 audit(q,n,bool(c))
audit(4,4,star=True)
