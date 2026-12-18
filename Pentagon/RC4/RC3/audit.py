"""Second implementation. Imports only the raw block lists. Python 3.10+."""
from chain_certificate import END,MID
from itertools import combinations,product
from collections import Counter
from functools import reduce
from operator import xor

def check(G):
    n=len(G)
    E=[(i,j) for i in range(n) for j in range(i+1,n) if i in G[j]]
    assert all(sorted(G[i])==[j for j in range(n) if (min(i,j),max(i,j)) in E] for i in range(n))
    # Find cycles as connected 2-regular induced subgraphs of order at most 5.
    pent=[]
    for size in [3,4,5]:
        for T in combinations(range(n),size):
            if all(sum(v in T for v in G[u])==2 for u in T):
                assert size==5
                p=[T[0]]
                while len(p)<5:p.append(next(x for x in G[p[-1]] if x in T and x not in p))
                pent.append(p)
    # Select a spanning tree, project oriented cycles to chord coordinates.
    parent={0:0}
    queue=[0]
    for i in queue:
        for j in G[i]:
            if j not in parent:
                parent[j]=i
                queue.append(j)
    assert len(queue)==n
    chord=[e for e in E if parent[e[0]]!=e[1] and parent[e[1]]!=e[0]]
    R=[]
    for p in pent:
        F=list(zip(p,p[1:]+p[:1]))
        R.append([int((i,j) in F)-int((j,i) in F) for i,j in chord])
    for i in range(len(chord)):
        a=next(r for r in R if r[i]%3)
        R.remove(a)
        R=[[(x-y*r[i]*a[i])%3 for x,y in zip(r,a)] for r in R]
    # For each edge set, fundamental cycle parity is an exact cut test.
    bits={e:0 for e in E}
    for j,(u,v) in enumerate(chord):
        bits[u,v]=1<<j
        for x in (u,v):
            while x:
                bits[tuple(sorted((x,parent[x])))]^=1<<j
                x=parent[x]
    cuts=Counter()
    for k in range(1,5):
        for F in combinations(E,k):
            if reduce(xor,(bits[e] for e in F)):continue
            S={0}
            for x in queue[1:]:
                if (parent[x] in S) != (tuple(sorted((x,parent[x]))) in F):S.add(x)
            if len(S)>n//2:S=set(range(n))-S
            assert len(S)==1 or (len(S)==2 and tuple(sorted(S)) in E and all(len(G[x])==3 for x in S))
            cuts[k]+=1
    print(n,len(E),len(pent),len(chord),dict(cuts))

    # Fixed vertex order, no symmetry quotient.
    C=[]
    def visit(t):
        if len(t)==n:C.append(t);return
        for x in range(3):
            if all(t[j]!=x for j in G[len(t)] if j<len(t)):visit(t+(x,))
    visit(())
    print('proper assignments',len(C))
    words=[w for w in product(range(3),repeat=6) if all(a!=b for a,b in zip(w,w[1:]))]
    for role,q in ([(0,[13,16,22,17,21]),(2,[1,2,8,15,11])] if n==24 else [(1,[0,21,22,27,25])]):
        assert all(v in G[u] for u,v in zip(q,q[1:]+q[:1]))
        # Minority edge is opposite the unique vertex of the singleton color.
        bins=[0]*5
        for j,c in enumerate(C):
            col=[c[u] for u in q]
            t,=[k for k,x in enumerate(col) if col.count(x)==1]
            bins[(t+2)%5]|=1<<j
        def filter_word(w,incoming):
            mask=0
            for k,c in enumerate(C):
                if incoming:
                    z=[c[i] for i in [0,2,4,1,3,5]]
                else:
                    z=[c[i+(6 if role==1 else 0)] for i in [0,3,1,4,2,5]]
                if all(x!=y for x,y in zip(z,w)):mask|=1<<k
            return mask
        L=[filter_word(w,True) for w in words] if role else [-1]
        R=[filter_word(w,False) for w in words] if role!=2 else [-1]
        F=[x&y for x in L for y in R]
        m=min(z.bit_count() for z in F)
        s=min(sum(bool(z&t) for t in bins) for z in F)
        assert (m,s)==[(16,3),(7,3),(60,5)][role]
        print('role, raw contexts, minima',role,len(F),m,s)
if __name__=='__main__':
    for G in (END,MID):check(G)
