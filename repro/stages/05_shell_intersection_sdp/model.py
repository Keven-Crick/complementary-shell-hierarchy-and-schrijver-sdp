from math import comb as C
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr, permutations
from functools import lru_cache
def c(n,i):return C(n,i) if 0<=i<=n else 0
def K(n,i,j):return sum((-1)**h*c(i,h)*c(n-i,j-h) for h in range(j+1))
def J(n,t,p):
 a=1
 for j in range(p,t+1):a=a*(n-t+j)//j
 return a
def facets(n,p):
 yield list(range((p-1)%2,p,2)),[1]*((p+1)//2),1
 # for t through p+2
 for t in range(p,min(2*p-2,p+2)+1):
  h=2*p-t; T=list(range(t%2,t+1,2)); u=J(n,t,p)
  if t<=p+1:
   yield T,[u if a<h else u-J(n-h,t,p) if a==h<t else 1 for a in T],u
  else:
   def H(r):
    free=n-p*r
    f=free*((n-p-1)//p)+(p*r-p)*((n-2*p)//p)
    g=(free-1)*((n-2)//p)+p*r*((n-p-1)//p)
    return (p*r*(f//(p+1))+free*(g//(p+1)))//t
   for r in range(n//p):
    for s in range(r+1,n//p+1):
     a=H(r)-H(s); b=s-r; z=r*a+b*H(r)
     if all(i*a+b*H(i)<=z for i in range(n//p+1)):
      yield T,[z if i<h else z-b*J(n-h,t,p) if i==h else a if i==p else b for i in T],z
def shift(n,i,l,t):
 return F(c(i,(i+l-t)//2)*c(n-i,(l-i+t)//2),C(n,l)) if (i+l+t)%2==0 else 0
def beta(n,k,i,j,t):
 return C(n-2*k,i-k)*sum((-1)**s*C(k,s)*c(i-k,t-k+s)*c(n-i-k,j-t-s) for s in range(k+1))
def sch(n,k,i,j,t):
 return sum((-1)**(u-t)*C(u,t)*c(n-2*k,u-k)*c(n-k-u,i-u)*c(n-k-u,j-u) for u in range(t,min(i,j)+1))
def idx(*a):return tuple(sorted(a))
class Model:
 def __init__(self,n,d,check=False):
  self.n=n; self.d=d; I=[0]+list(range(d,n+1,2));self.I=I
  V=[a for a in cwr(I,3) if a[0]+a[1]>=a[2] and sum(a)<=2*n]
  self.V=V; self.ind={a:i for i,a in enumerate(V)}; self.N=[C(n,i)for i in I]
  L=len(V);self.obj=self.N+[0]*(L-len(I))
  self.base=[];self.rad=[];self.lin=[];self.blocks={}
  for j in range(1,n//2+1):
   self.base.append([K(n,i,j)*C(n,i) for i in I]+[0]*(L-len(I)))
  for T,A,b in facets(n,d//2):
   for l in range(T[0],n+1,2):
    r=[(b*(i==0)-sum(a*shift(n,i,l,t)for a,t in zip(A,T)))*C(n,i) for i in I]
    if min(r)<0:self.rad.append(r+[0]*(L-len(I)))
  for v,(i,j,h) in enumerate(V):
   if i:
    for a in sorted({i,j,h}):
     r=[0]*L;r[I.index(a)]=1;r[v]=-1;self.lin.append(r)
  for k in range(n//2+1):
   for sign in (1,-1):
    S=[i for i in range(k,n-k+1) if (i in I if sign==1 else i>0 and i%2==0)]
    if not S:continue
    mat=[]
    for j in S:
     for i in S:
      if i>j:break
      r=[0]*L
      for t in range(max(i+j-n,0),min(i,j)+1):
       a=beta(n,k,i,j,t)
       if check and a!=sch(n,k,i,j,t):raise ValueError('beta')
       h=i+j-2*t
       if h not in I:continue
       if sign<0:r[I.index(h)]+=a
       if i in I and j in I:r[self.ind[idx(i,j,h)]]+=sign*a
      mat.append(r)
    self.blocks[str(sign*(k+1))]=(S,mat)
# Generic exponential generator for exact radial local columns.
from itertools import combinations
def capacity(n,p,t,family):
 h=2*p-t
 if any(len(b)<h for b in family):return 0
 if any(len(b)==h for b in family):return J(n-h,t,p)
 universe=frozenset(range(n))
 @lru_cache(None)
 def cap(A):
  if len(A)==t-p:
   forbidden=set(A)
   for b in family:
    j=len(b&A);limit=(len(b)-h)//2
    if j>limit:return 0
    if j==limit:forbidden.update(b)
   return (n-len(forbidden))//p
  return sum(cap(A|{i}) for i in universe-A)//(t-len(A))
 return cap(frozenset())
def columns(n,p,t):
 if not (p<=t<=2*p-2):raise ValueError('target')
 T=list(range(t%2,t,2))
 blocks=[frozenset(b) for a in T for b in combinations(range(n),a)]
 def visit(f,start):
  w=tuple(sum(len(b)==a for b in f) for a in T)
  yield w+(0,)
  yield w+(capacity(n,p,t,f),)
  for i in range(start,len(blocks)):
   b=blocks[i]
   if all(len(b^a)>=2*p for a in f):yield from visit(f+[b],i+1)
 yield from visit([],0)
