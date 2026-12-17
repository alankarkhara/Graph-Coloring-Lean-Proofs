from itertools import product,permutations
from collections import Counter
E=[(2,0),(3,0),(3,2),(4,0),(4,2),(5,3),(6,0),(6,1),(6,5)]
P=[x for x in product(range(3),repeat=7) if x[0]==0 and x[2]==1 and all(x[i]!=x[j] for i,j in E)]
M=list(product(range(2),repeat=7))
def dist(x,m):
 return min(sum(a!=2 and a!=b for a,b in zip([s[v] for v in x],m)) for s in permutations(range(3)))
D=[[dist(x,m) for m in M] for x in P]
for x,d in zip(P,D):print(''.join(map(str,x)),sorted(x.count(i) for i in range(3)),max(d))
H=Counter(map(min,zip(*D)))
print('minimum individual radius',min(map(max,D)),'global',sorted(H.items()))
assert len(P)==6 and min(map(max,D))==2 and max(H)==1
