"""Standalone Python 3.10+. Run without -O, for example python chain_certificate.py 5 --edges. No external dependencies.
Verify block certificates, then build and color the requested chain (default 5 blocks).
"""
import itertools,sys,operator,functools
END = [
    [1, 6, 10],
    [0, 2, 11],
    [1, 3, 8],
    [2, 4, 17],
    [3, 5, 20],
    [4, 21, 23],
    [0, 9, 16, 19],
    [13, 15, 19, 23],
    [2, 12, 15, 21],
    [6, 14, 15, 20],
    [0, 13, 14, 18],
    [1, 15, 18, 22],
    [8, 16, 20, 23],
    [7, 10, 16, 21],
    [9, 10, 22, 23],
    [7, 8, 9, 11],
    [6, 12, 13, 22],
    [3, 19, 21, 22],
    [10, 11, 19, 20],
    [6, 7, 17, 18],
    [4, 9, 12, 18],
    [5, 8, 13, 17],
    [11, 14, 16, 17],
    [5, 7, 12, 14],
]
MID = [
    [1, 21, 25],
    [0, 2, 23],
    [1, 3, 14],
    [2, 4, 21],
    [3, 5, 13],
    [4, 16, 26],
    [7, 12, 29],
    [6, 8, 18],
    [7, 9, 20],
    [8, 10, 29],
    [9, 11, 15],
    [10, 17, 25],
    [6, 16, 20, 24],
    [4, 17, 19, 24],
    [2, 15, 20, 25],
    [10, 14, 22, 28],
    [5, 12, 18, 19],
    [11, 13, 20, 21],
    [7, 16, 27, 28],
    [13, 16, 23, 29],
    [8, 12, 14, 17],
    [0, 3, 17, 22],
    [15, 21, 24, 27],
    [1, 19, 26, 27],
    [12, 13, 22, 26],
    [0, 11, 14, 27],
    [5, 23, 24, 28],
    [18, 22, 23, 25],
    [15, 18, 26, 29],
    [6, 9, 19, 28],
]
def rank3(rows):
    basis = {}
    for row in rows:
        x = [a % 3 for a in row]
        for i in range(len(x)):
            if not x[i]:
                continue
            if i not in basis:
                basis[i] = [v * x[i] % 3 for v in x]
                break
            x = [(a - x[i] * b) % 3 for a, b in zip(x, basis[i])]
    return len(basis)

def pents(A):
    return [(i, j, k, l, m) for i in range(len(A)) for j in A[i] if j > i for k in A[j] if k > i for l in A[k] if l > i and l != j for m in A[l] & A[i] if m > j]

def basis(A, P):
    E = sorted(((i, j) for i, B in enumerate(A) for j in B if i < j))
    M = []
    for p in P:
        r = [0] * len(E)
        for i, j in zip(p, p[1:] + p[:1]):
            r[E.index((min(i, j), max(i, j)))] = 1 if i < j else -1
        M.append(r)
    return rank3(M)

def color(A):

    def rec(c):
        if len(c) == len(A):
            yield c
            return
        B = {i: {0, 1, 2} - {c[j] for j in A[i] if j in c} for i in range(len(A)) if i not in c}
        i = min(B, key=lambda x: len(B[x]))
        for a in B[i]:
            yield from rec(c | {i: a})
    return list(rec({0: 0, min(A[0]): 1}))

def pos(c, p):
    d = [(c[j] - c[i]) % 3 for i, j in zip(p, p[1:] + p[:1])]
    return d.index(1 if sum(d) == 9 else 2)

perm=(0,2,4,1,3,5)
witness=[(13,16,22,17,21),(0,21,22,27,25),(1,2,8,15,11)]
def edges(A):
    return sorted((i,j) for i,B in enumerate(A) for j in B if i<j)

def verify_graph(A,ports):
    assert all(i not in B and len(B)==4-(i<ports) and all(i in A[j] for j in B) for i,B in enumerate(A))
    seen={0}
    for _ in A: seen |= set.union(*(A[i] for i in seen))
    assert len(seen)==len(A)
    for i,B in enumerate(A):
        assert len({i}|B|set.union(*(A[j] for j in B)))==1+sum(len(A[j]) for j in B)
    P=pents(A)
    assert basis(A,P)==len(edges(A))-len(A)+1
    print('vertices, edges, pentagons, rank:',len(A),len(edges(A)),len(P),len(edges(A))-len(A)+1)
    if not ports:return
    for i in range(ports):
        assert A[i]&set(range(ports))=={j for j in range(ports) if j//6==i//6 and abs(i-j)==1}
    # Any edge cut meets each internal pentagon evenly.
    sig=dict.fromkeys(edges(A),0)
    for b,q in enumerate(P):
        for u,v in zip(q,q[1:]+q[:1]):sig[tuple(sorted((u,v)))] |= 1<<b
    def boundary(S):return frozenset(e for e in sig if len(set(e)&S)==1)
    wanted={boundary({i}) for i in range(len(A))}
    wanted.update(boundary({i,j}) for i,j in sig if j<ports)
    actual={frozenset(F) for k in range(1,5) for F in itertools.combinations(sig,k)
            if not functools.reduce(operator.xor,(sig[e] for e in F))}
    assert wanted==actual
    print('small even-intersection sets:',len(actual))

def compatible(x,y):
    return all(x[i]!=y[perm[i]] for i in range(6))

def certify(A,role):
    # Enumerate colorings with original labels restored, including all permutations.
    C=[tuple(s[c[i]] for i in range(len(A))) for c in color(A) for s in itertools.permutations(range(3))]
    assert all(all(c[u]!=c[v] for u,v in edges(A)) for c in C)
    q=witness[role]
    assert q in pents(A)
    words=[w for w in itertools.product(range(3),repeat=6) if all(i!=j for i,j in zip(w,w[1:]))]
    # Fixed neighbor tuples x,y. The first available tuple starts 0,1 by color symmetry.
    def bits(indices):
        return sum(1<<i for i in indices)
    allbits=(1<<len(C))-1
    X=[allbits] if role==0 else [bits(i for i,c in enumerate(C) if compatible(x,c)) for x in words if x[:2]==(0,1)]
    Y=[allbits] if role==2 else [bits(i for i,c in enumerate(C) if compatible(c[6*role:],y)) for y in words if role or y[:2]==(0,1)]
    positions=[pos(c,q) for c in C]
    masks=[bits(i for i,a in enumerate(positions) if a==j) for j in range(5)]
    cases=[x&y for x in X for y in Y]
    low=min(sum(bool(m&z) for m in masks) for z in cases)
    assert low>=3
    print('role, colorings, contexts, min extensions, min positions:',role,len(C),len(cases),min(z.bit_count() for z in cases),low)
    return C

def chain(b):
    A=[]
    for r in range(b):
        start=len(A)
        block=END if r in (0,b-1) else MID
        A.extend([{start+j for j in row} for row in block])
        if r:
            for i,j in enumerate(perm):
                u,v=previous+i,start+j
                A[u].add(v);A[v].add(u)
        previous=start+(6 if r else 0)
    return A

if __name__=='__main__':
    assert __debug__
    for block,k in [(END,6),(MID,12)]:verify_graph(list(map(set,block)),k)
    H=[{j for j in range(6) if abs(i-j)+abs(perm[i]-perm[j])==3} for i in range(6)]
    S={0}
    for _ in range(6):S|=set.union(*(H[i] for i in S))
    assert len(S)==6
    L,M,R=[certify(list(map(set,block)),i) for i,block in enumerate((END,MID,END))]
    b=int(sys.argv[1]) if len(sys.argv)>1 else 5
    assert b>=2
    A=chain(b)
    if b<=10:verify_graph(A,0)
    # Greedy independent extension using only the preceding six colors.
    c=list(L[0]);out=c[:6]
    for k in range(1,b):
        d=next(d for d in (R if k==b-1 else M) if compatible(out,d))
        c.extend(d)
        out=d[6:12]
    assert all(c[u]!=c[v] for u,v in edges(A))
    print('blocks, vertices, pin lower bound:',b,len(A),(b+1)//2)
    print('colors:',*c)
    if '--edges' in sys.argv:
        for u,v in edges(A):print(u,v)
