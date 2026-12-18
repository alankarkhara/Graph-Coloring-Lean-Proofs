"""Generate a kernel-checkable tree construction and successive pentagon completions."""
import random
from chain_certificate import END,MID,edges,pents
print('import RankBase\nnamespace Rank\nopen Cut\nset_option maxRecDepth 8192\nset_option maxHeartbeats 12000000')
for m,B in [('false',END),('true',MID)]:
 A=list(map(set,B));P=sorted(pents(A))
 rng=random.Random(1)
 for _ in range(200):
  E=edges(A);rng.shuffle(E);T=[];S=[{i} for i in range(len(A))]
  for u,v in E:
   if v not in S[u]:
    T.append((u,v));s=S[u]|S[v]
    for i in s:S[i]=s
  U=set(T);extra=[]
  for _ in P:
   for q in P:
    missing=[i for i,j in enumerate(q) if tuple(sorted((j,q[(i+1)%5]))) not in U]
    if len(missing)==1:
     i=missing[0];U.add(tuple(sorted((q[i],q[(i+1)%5]))));extra.append(q[i+1:]+q[:i+1])
  if len(U)==len(E):break
 else:raise ValueError()
 print(f'theorem integrate_{m} (w : Weight) (ha : Anti w) (h : Closed {m} w) :')
 print(f'    ∃ p : Potential, allEdges w p (links {m}) := by')
 print('  let x0 : Int := 0')
 names={};V=[0]
 for a in V:
  for b in sorted(A[a]):
   if tuple(sorted((a,b))) in T and b not in V:
    V.append(b);names[a,b]=f't{b}'
    print(f'  let x{b} := x{a} + w {a} {b}')
 print('  let p : Potential := fun i => match i with')
 for i in range(len(A)):print(f'    | {i} => x{i}')
 print('    | _ => 0')
 for (a,b),f in names.items():print(f'  have {f} : Fits w p {a} {b} := treeStep rfl')
 def use(a,b):
  return names[a,b] if (a,b) in names else '(backward ha '+names[b,a]+')'
 for i,q in enumerate(extra):
  print(f'  have z{i} : Fits w p {q[-1]} {q[0]} := fifth')
  print('    (h '+' '.join(map(str,q))+' '+' '.join(['(by unfold Internal; simp [links,Structure.e0,Structure.e1])']*5+["(by decide)"])+')')
  print('    '+' '.join(use(a,b) for a,b in zip(q,q[1:])))
  names[q[-1],q[0]]=f'z{i}'
 print('  exact ⟨p, '+', '.join(use(i,j) for i,j in sorted(E))+', True.intro⟩')
print('end Rank')
