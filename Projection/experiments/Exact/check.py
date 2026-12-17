def root(b,N):
 a=[0];opt=[[]]
 for s in range(1,N+1):
  cases=[]
  for t in splits(s-1,b):
   cases.append((1+sum(a[i] for i in t)+a[t[0]],t))
  e=max(cases)[0];a.append(e);opt.append([t for v,t in cases if v==e])
 return a,opt
def splits(s,b,l=0):
 if b==1:
  if s>=l:yield (s,)
  return
 for v in range(l,s//b+1):
  for t in splits(s-v,b-1,v):yield (v,)+t
def center(b,k,a):
 return max((1+sum(a[i] for i in t)+a[t[0]],t) for t in splits(k-1,b+1) if t[-1]<=k//2)
def digit(n):
 v=0;factor=1
 while n:
  k=n.bit_length()-1
  v+=factor*3**k
  n-=1<<k;factor*=2
 return v
def exact4(k):
 s=k+2;p=1<<((2*s//3).bit_length()-1)
 return (digit(p)+digit(s-p)-2)//2
if __name__=='__main__':
 import sys
 sys.path.insert(0,'../Bounds')
 from envelope import envelope
 for b in (2,3,4):
  a,opt=root(b,40)
  for k in range(1,19):
   assert center(b,k,a)[0]==envelope(b+2,k)
  print('q',b+2,'old recurrence vs center OK through K=18')
  if b>2:
   for i in range(1,len(opt)):
    if min(max(t)-min(t) for t in opt[i])>1:
     print('first failure of balanced rooted split',i,a[i],opt[i]);break
 a,opt=root(2,1024)
 for s in range(1,len(a)):
  assert digit(s+1)==2*a[s]+1
  assert ((s-1)//2,s//2) in opt[s]
 print('Rooted q=4 through 1024 PASS')
 F=[0]
 for i in range(16386):
  F.append(F[-1]+2**i.bit_count())
 for k in range(1,16385):
  s=k+2
  assert 2*exact4(k)+2==max(F[c]+F[s-c] for c in range((s+2)//3,s//2+1))
  if k<=160:assert center(2,k,a)[0]==exact4(k)
 print('central partitions through 160 and interval maxima through 16384 PASS')
 print('K N4 largest_minimal_word')
 for k in [1,4,6,10,12,22,46,94,100,1000,1000000]:print(k,exact4(k),2*exact4(k)+2)
