"""Exhaustive checks for the illustrated examples. No external packages."""
from itertools import product,permutations
from collections import Counter
C='RGB'
def rows(n):return list(product(C,repeat=n))
def extension():
 ok=[x for x in rows(3) if any(a not in x for a in C)]
 assert len(ok)==21 and tuple('RGG') in ok and tuple('RGB') not in ok
 witnesses=[(x,a) for x in rows(3) for a in C if all(c!=a for c in x)]
 assert len(witnesses)==24 and all(x in ok for x,a in witnesses)
 print('One hole: 21 of 27 extend. Shared witness: 24 of 24 extend.')
def projection():
 def possible4(x):
  return any(a!=b and a not in x[:2] and b not in x[2:] for a,b in rows(2))
 def possible7(x):
  return any(r!=x[6] and r!=a and r!=b and r!=c and a not in x[:2] and b not in x[2:4] and c not in x[4:6] for r,a,b,c in rows(4))
 def check(n,test,width):
  words=rows(n);yes={x for x in words if test(x)}
  bad=set(words)-yes
  from itertools import combinations
  for k in range(n+1):
   for s in combinations(range(n),k):
    proj=lambda x:tuple(x[i] for i in s)
    seen={proj(x) for x in yes}
    bad={x for x in bad if proj(x) in seen}
   if not bad:break
  assert k==width
  print('Visible positions',n,'accepted',len(yes),'rejected',len(words)-len(yes),'width',k)
  return yes
 Y=check(4,possible4,4)
 assert tuple('RGRG') not in Y and tuple('RGRB') in Y
 assert all(tuple('RGRG'[:i]+'B'+'RGRG'[i+1:]) in Y for i in range(4))
 Y=check(7,possible7,5)
 x='GBRBRG'
 assert all(tuple(x+a) not in Y for a in C)
 for i in range(6):
  assert any(all(y[j]==x[j] for j in range(6) if j!=i) for y in Y)
 z='GGRBRGR'
 assert tuple(z) not in Y
 for i,new in zip(range(2,7),'GGBBG'):
  assert tuple(z[:i]+new+z[i+1:]) in Y
 for x in rows(7):
  forbidden={c for c in C if any(set(x[j:j+2])==set(C)-{c} for j in (0,2,4))}
  assert (x in Y)==bool(set(C)-{x[-1]}-forbidden)
 print('All six single erasures and all five repairs verified.')
def masks():
 assert sum(any(all(c in (a,'B') for a,c in zip(m,f)) for f in permutations(C)) for m in product('RG',repeat=3))==6
 sols=[]
 def gen(w):
  if len(w)==12:
   if all(w[i]!=w[(i+d)%12] for i in range(12) for d in (1,2)):sols.append(w)
   return
  for c in C:
   if c not in w[-2:]:gen(w+c)
 gen('')
 assert len(sols)==6
 def stats(m):
  score=sum(m[i]!=m[(i+d)%12] for i in range(12) for d in (1,2))
  distance=min(sum(c!='B' and a!=c for a,c in zip(m,w)) for w in sols)
  return score,distance
 ct=Counter(stats(m) for m in product('RG',repeat=12))
 assert stats('RRGG'*3)==(18,4) and stats('RGG'*4)==(16,0)
 assert max(s for s,d in ct)==18 and max(d for s,d in ct)==4
 assert {d for s,d in ct if s==18}=={4} and {s for s,d in ct if d==0}=={16}
 print('Triangle: 6 of 8 deals succeed. Ring: 4096 deals,',ct[16,0],'successful,',ct[18,4],'maximum cuts, each at distance 4.')
if __name__=='__main__':extension();projection();masks()
