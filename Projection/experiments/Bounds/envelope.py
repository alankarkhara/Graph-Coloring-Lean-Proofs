"""Exact recurrence and independent exhaustive checks. CPython stdlib only."""
from itertools import combinations_with_replacement as multisets,product
from functools import lru_cache
@lru_cache(None)
def envelope(q,K):
    if K==1:return 1
    F=[0]
    for s in range(1,K):
        best=0
        for c in multisets(range(s),q-1):
            if sum(c[1:])==s-1 and s+c[0]<=K:
                best=max(best,1+sum(F[x] for x in c))
        F.append(best)
    return 1+max(F)
def closed(K):
    r=(K-1)//2
    return (3 if K%2 else 4)*2**r-2

# Canonical tree codes. Append one leaf in all possible places then forget the root.
def graph(t):
    G=[]
    def walk(t):
        u=len(G);G.append(set())
        for a in t:
            v=walk(a);G[u].add(v);G[v].add(u)
        return u
    walk(t);return G
def code(G):
    def enc(u,p):
        return tuple(sorted(enc(v,u) for v in G[u] if v!=p))
    return min(enc(u,-1) for u in range(len(G)))
def grow(batch):
    out=set()
    for t in batch:
        G=graph(t);n=len(G)
        for u in range(n):
            G[u].add(n);G.append({u});out.add(code(G));G.pop();G[u].remove(n)
    return out

# In a tree, a nonempty induced vertex set is connected iff it has order-1 edges.
def subs(G):
    for bits in range(1,1<<len(G)):
        D={i:sum((bits>>j)&1 for j in N) for i,N in enumerate(G) if bits>>i&1}
        if sum(D.values())==2*len(D)-2:yield D
def test():
    batch={()};obs={};checked=0
    for n,count in enumerate([1,1,1,2,3,6,11,23,47,106,235,551],1):
        assert len(batch)==count
        for t in batch:
            G=graph(t);d=max(map(len,G));L=list(subs(G))
            for q in range(3,7):
                if d>q:continue
                k=max(len(D) for D in L if max(D.values())<q)
                obs[q,k]=max(obs.get((q,k),0),n)
                if n<=5 and q<=5:
                    for p in product(range(q+1),repeat=n):
                        h=m=0
                        for D in L:
                            if all(q-a<=p[i] for i,a in D.items()):
                                m=max(m,len(D))
                                if all(a<q or not p[i] for i,a in D.items()):h=max(h,len(D))
                        assert (m==h==0) or (h and m<=envelope(q,h))
                        checked+=1
        if n<12:batch=grow(batch)
    print('Tree shapes',sum([1,1,1,2,3,6,11,23,47,106,235,551]),'port profiles',checked)
    for q in range(3,7):
        for k in range(1,13):
            actual=max(obs.get((q,i),0) for i in range(1,k+1))
            assert min(12,envelope(q,k))==actual,(q,k,actual)
        print('q',q,'K=1..16',*[envelope(q,k) for k in range(1,17)])
    for k in range(1,51):assert envelope(3,k)==closed(k)
    print('PASS')
if __name__=='__main__':test()
