import re
txt=open('BlockRank.lean').read()
print('''import Linear
namespace Basis
open Chain Cut Rank Layout Linear
abbrev Five (α : Type) := α × α × α × α × α
def lift5 {α β : Type} (f : α → β) (q : Five α) : Five β :=
  (f q.1,f q.2.1,f q.2.2.1,f q.2.2.2.1,f q.2.2.2.2)
def circ {α : Type} (q : Five α) (w : α → α → Int) :=
  let (a,b,c,d,e) := q
  w a b + w b c + w c d + w d e + w e a
def valid5 {α : Type} (r : α → α → Prop) (q : Five α) :=
  let (a,b,c,d,e) := q
  r a b ∧ r b c ∧ r c d ∧ r d e ∧ r e a ∧ [a,b,c,d,e].Nodup
def localList (m : Bool) : List (Five Nat) := if m then''')
for m in ['true','false']:
 part=txt.split('theorem integrate_'+m)[1].split('theorem')[0]
 qs=re.findall(r'\(h ((?:\d+ ){5})',part)
 print('  ['+', '.join('('+','.join(q.split())+')' for q in qs[::-1])+']')
 if m=='true':print('  else')
print('''def selected (m : Bool) (w : Weight) := ∀ q ∈ localList m, circ q w % 3=0
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000''')
part=txt[txt.index('theorem integrate_false'):].replace('Closed ','selected ').replace('end Rank','')
part=re.sub(r'\(h ((?:\d+ ){5}).*$',lambda m:'(h ('+','.join(m[1].split())+') (by decide))',part,flags=re.M)
print(part)
s=open('Span.lean').read().split('theorem spanDual')[1].split('#print')[0]
print('theorem align'+s.replace('Closed ','selected ').replace('→ seam ','→ Rank.seam '))
print('end Basis')
