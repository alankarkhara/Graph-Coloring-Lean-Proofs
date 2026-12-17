from adaptive import adaptive
from itertools import combinations
def hard(k):
 assert k>=1
 P=[(i,(i+1)%5) for i in range(5)]+[(i,5+i) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
 E=[(i,j) for i,j in combinations(range(15),2) if set(P[i])&set(P[j])]
 E.remove((0,4))
 last=0;first=[]
 for i in range(k):
  a=15+8*i;b=a+4
  E.extend((x,y) for x in range(a,a+4) for y in range(b,b+4) if (x,y)!=(a,b))
  E.append((last,a));last=b
  first.append(a+1)
 E.append((last,4))
 n=15+8*k
 order=[first[0],20]+first[1:]
 order.extend(sorted(set(range(n))-set(order)))
 r={x:i for i,x in enumerate(order)}
 E=sorted(tuple(sorted((r[x],r[y]))) for x,y in E)
 assert E[0]==(0,1)
 G=[set() for _ in range(n)]
 for i,j in E:G[i].add(j);G[j].add(i)
 assert all(len(N)==4 for N in G) and all(len(G[i]&G[j])<=1 for i,j in E)
 U={0}
 for _ in range(n):U|=set().union(*(G[i] for i in U))
 assert len(U)==n
 return n,E
if __name__=='__main__':
 for k in range(1,4):
  n,E=hard(k);f,(merges,nodes,leaves)=adaptive(n,E)
  assert f is None and merges==0 and nodes>=3**(k-1)
  print(k,n,nodes,leaves,flush=True)
