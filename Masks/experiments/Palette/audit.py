from itertools import combinations,product,permutations
from collections import Counter,deque
from adaptive import adaptive
from sat import solve
def square(n):return sorted({tuple(sorted((i,(i+j)%n))) for i in range(n) for j in [1,2]})
def cut(m,E):return sum(m[i]!=m[j] for i,j in E)
def check(n,E):
 sols=[c for c in product(range(3),repeat=n) if all(c[i]!=c[j] for i,j in E)]
 f,stats=adaptive(n,E)
 assert bool(sols)==(f is not None)
 if n>5 or not sols:return bool(sols),0
 M=list(product(range(2),repeat=n))
 D={};q=deque()
 for m in M:
  ok=solve([{x,2} for x in m],E) is not None
  assert ok==any(all(c[i] in (m[i],2) for i in range(n)) for c in sols)
  if ok:q.append(m);D[m]=0
 while q:
  m=q.popleft()
  for i in range(n):
   t=m[:i]+(1-m[i],)+m[i+1:]
   if t not in D:q.append(t);D[t]=D[m]+1
 for m in M:
  assert D[m]==min(sum(y!=2 and x!=y for x,y in zip(m,c)) for c in sols)
  assert 3*D[m]<=n
  assert (3*D[m]==n)==all(len({sum(x==a and y==b for x,y in zip(m,c)) for b in range(3)})==1 for c in sols for a in range(2))
  assert (cut(m,E)==len(E)-sum(m[i]==m[j] for i,j in E))
 best=max(cut(m,E) for m in M if not D[m])
 assert 3*best>=2*len(E)
 return True,len(M)
if __name__=='__main__':
 for n in range(1,7):
  A=list(combinations(range(n),2));ct=Counter();checks=0
  for k in range(1<<len(A)):
   E=[e for i,e in enumerate(A) if k>>i&1]
   ok,num=check(n,E);ct[ok]+=1;checks+=num
  print('graphs',n,sorted(ct.items()),checks,flush=True)
 for n in [12,24,48,96,192]:
  E=square(n);m=[(i//2)%2 for i in range(n)]
  assert solve([{x,2} for x in m],E) is None
  f,stats=adaptive(n,E);assert f is not None
  r=min(sum(p[i%3]!=2 and p[i%3]!=x for i,x in enumerate(m)) for p in permutations(range(3)))
  assert r==n//3 and stats[0]==n-3 and cut(m,E)==3*n//2
  print('square',n,'cut',cut(m,E),'distance',r,'merges,nodes,2SAT',stats,flush=True)
 E=square(12);ct=Counter()
 for m in product(range(2),repeat=12):
  ct[solve([{x,2} for x in m],E) is not None,cut(m,E)]+=1
 assert ct[False,18]==4 and max(c for ok,c in ct if ok)==16 and max(c for ok,c in ct)==18
 print('all masks 12',sorted(ct.items()))
