import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from model import *
import json
def ck(x,msg='invalid'):
 if not x:raise ValueError(msg)
def dot(a,b):
 ck(len(a)==len(b))
 return sum(x*y for x,y in zip(a,b) if x and y)
def unpack(a,h):
 ck(len(a)==h*(h+1)//2,'triangle')
 return [[a[max(i,j)*(max(i,j)+1)//2+min(i,j)] for i in range(h)]for j in range(h)]
def psd(a,h,name):
 A=unpack(a,h)
 for i in range(h):
  u=A[i][i];ck(u>=0,('pivot',name,i,u))
  for j in range(i+1,h):
   if A[j][i]:
    ck(u,('zero pivot',name,i))
    r=F(A[j][i],u)
    for l in range(i+1,h):A[j][l]-=r*A[i][l]
def pair(m,x):
 ck(x[0]==1 and min(x)>=0 and all(dot(r,x)>=0 for r in m.base),'pair')
def radial(m,b):
 ck(len(b)==len(m.I))
 x=[F(a,h)for a,h in zip(b,m.N)]+[0]*(len(m.V)-len(b))
 pair(m,x)
 for i,r in enumerate(m.rad):ck(dot(r,x)>=0,('shift',i,dot(r,x)))
 return sum(b)
def sdp(m,x):
 pair(m,x)
 ck(len(x)==len(m.V) and all(dot(r,x)>=0 for r in m.lin),'upper')
 for i,j,h in cwr(range(m.n+1),3):
  if i+j<h or i+j+h>2*m.n or (i+j+h)%2:continue
  v=sorted([x[m.I.index(a)] if a in m.I else 0 for a in (i,j,h)])
  z=x[m.ind[i,j,h]] if (i,j,h) in m.ind else 0
  ck(v[-1]+v[-2]<=1+z and z<=v[0],'linear')
 for key,(S,mat) in m.blocks.items():psd([dot(r,x)for r in mat],len(S),key)
 return dot(m.obj,x)
def upper(m,q):
 r=m.obj[:]
 def add(u,a):
  for i,h in enumerate(a):
   if h:r[i]+=u*h
 rows=m.base+m.rad+m.lin
 ck(len(q['prices'])==len(rows),'rows')
 for u,a in zip(q['prices'],rows):
  u=F(u);ck(u>=0,'price');add(u,a)
 ck(set(q['psd'])==set(m.blocks),'blocks')
 for key,(S,mat) in m.blocks.items():
  h=len(S);v=list(map(F,q['psd'][key]));psd(v,h,key)
  for j in range(h):
   for i in range(j+1):
    l=j*(j+1)//2+i;add(v[l]*(1 if i==j else 2),mat[l])
 ck(max(r[1:])<=0,'dual coefficient')
 return r[0]
def extra(n,p):
 from math import gcd
 m=p-1;q=m-1
 if m<3 or (n-q)%p:return
 D=C(2*m,q);a=(n-q)//p;B=a*C(n,q)
 G=[B,B-D*J(n-2,2*m,p)]
 for i in range(2,m):
  G.append(a*sum(c(2*i,j)*c(n-2*i,q-j)for j in range(i,q+1))+c(2*i,i-1)*c(n-2*i,q-i+1))
 G.append(D);g=gcd(G[q],D);r=B%g
 yield B,G
 yield B-r,[u-r*(i<q) for i,u in enumerate(G)]
 if m==4:
  t=g if not r else 1
  v=G[:];v[2]-=t;v[q]+=F(t,J(n,2*q,p));yield B,v
 if m>=6 and m%4==2 and a%4==3:
  t=F(2*C(n,m-2),q*C(p,3))
  def pi(i):return F(sum(c(2*i,j)*c(n-2*i,p-j)for j in range(max(i-1,0),p+1)),C(n,p))
  yield B-t,[u-t*pi(i) if i<m else u for i,u in enumerate(G)]
def extras(n,p,b):
 for B,G in extra(n,p):
  for l in range(0,n+1,2):
   ck(sum(a*sum(shift(n,i,l,2*j)*v for i,v in b.items())for j,a in enumerate(G))<=B,'incidence')
def actual(n,d,words,linear=False):
 from collections import Counter
 m=Model(n,d,True);N=len(words)
 ck(len(set(words))==N and all(0<=u<1<<n and u.bit_count()%2==0 for u in words),'words')
 if linear:
  ck(words[0]==0 and N&(N-1)==0)
  for j in range(1,N):ck(words[j]==words[j&-j]^words[j&(j-1)],'linearity')
 roots=words[:1] if linear else words
 A=Counter();B=Counter()
 for u in roots:
  W=[u^v for v in words];L=[v.bit_count() for v in W]
  ck(min(i for i in L if i)>=d,'distance');A.update(L)
  for v,i in zip(W,L):
   B.update((i,j,(v^w).bit_count()) for w,j in zip(W,L))
 b=[F(A[i],len(roots)) for i in m.I]
 ck(radial(m,b)==N)
 extras(n,d//2,dict(zip(m.I,b)))
 x=[]
 for i,j,h in m.V:
  t=(i+j-h)//2
  ck(all(B[a]==B[i,j,h] for a in permutations((i,j,h))),'permutation')
  x.append(F(B[i,j,h],len(roots)*C(n,i)*C(i,t)*C(n-i,j-t)))
 ck(sdp(m,x)==N and [a*r for a,r in zip(x,m.N)]==b,'projection')
def golay():
 def w(x):
  a=0
  for i in range(12):
   if (x>>i)&1:a^=0b101011100011<<i
  return (a<<1)|(a.bit_count()%2)
 return list(map(w,range(4096)))
def codes():
 actual(12,8,[0,255,3855,4080])
 for n,d,cap in [(12,8,4),(16,8,32)]:
  for i in [0]+list(range(d,n+1,2)):
   price=F(K(n,i,1),2*d-n) if n==12 else K(n,i,1)+F(2*K(n,i,2),n)
   ck(1+price<=cap*(i==0),'zero gain')
 actual(16,8,[sum((((i&j).bit_count()+(i>>4))%2)<<j for j in range(16)) for i in range(32)],True)
 G=golay()
 for n in (18,20,25,26):
  W=[v for v in G if v<1<<n]
  ck(len(W)==2**(min(n,24)-12))
  actual(n,8,W,True)
 for n,d in [(16,10),(18,10),(23,10),(28,10),(22,12),(26,16),(25,6),(26,14)]:
  a=(1<<d)-1;b=((1<<d)-1)<<(d//2)
  actual(n,d,[0,a,b,a^b])
def beta_check():
 for n in range(12,29):
  for k in range(n//2+1):
   for i in range(k,n-k+1):
    for j in range(i,n-k+1):
     for t in range(max(0,i+j-n),i+1):
      ck(beta(n,k,i,j,t)==sch(n,k,i,j,t),'beta table')
def decode(q,k):return list(map(F,q[k]))
def rbound(m,w):
 rows=m.base+m.rad
 ck(len(w)==len(rows) and min(w)>=0,'R prices')
 v=[a+dot(w,list(col)) for a,col in zip(m.obj,zip(*rows))]
 ck(max(v[1:])<=0,'R residual')
 return v[0]
def shared(m,y,b):
 ck([a*h for a,h in zip(y,m.N)]==b,'mismatched projection')
 return radial(m,b)
def case(m,q):
 n=m.n
 b=decode(q,'b');x=decode(q,'x');y=decode(q,'joint')
 r=radial(m,b); ck(r==rbound(m,decode(q,'lp')),'R optimum')
 s=sdp(m,x);j=sdp(m,y);a=[h*v for h,v in zip(m.N,y)]
 ck(shared(m,y,a)==j,'common pair')
 for v in [a,b]:extras(n,4,dict(zip(m.I,v)))
 u=upper(m,q)
 z=q['solo']
 ck(not any(decode(z,'prices')[len(m.base):len(m.base)+len(m.rad)]),'solo R')
 t=upper(m,z)
 ck(j<=u<min(s,r) and s<=t,'bounds')
 floor=lambda v:v.numerator//v.denominator
 ck(floor(u)<min(floor(s),floor(r)),'floor')
 ck([str(v) for v in [r,s,t,j,u]]==q['bounds'],'stored intervals')
 print(n,8,'R',r,'S and joint brackets x 10^-6',*[v for w,h in [(s,t),(j,u)] for v in (floor(w*10**6),-floor(-h*10**6))])
def bad(f,*args):
 try:f(*args)
 except ValueError:return 1
 raise RuntimeError('accepted mutation')
def controls(m,q):
 from copy import deepcopy
 N=0
 for key in list(m.blocks)[:8]:
  z=deepcopy(q);z['psd'][key][0]='-1';N+=bad(upper,m,z)
 for key in list(m.blocks)[:4]:
  z=deepcopy(q);z['psd'][key][:2]=['0','1'];N+=bad(upper,m,z)
 for i,u in enumerate(q['prices']):
  if F(u)>0:
   z=deepcopy(q);z['prices'][i]=str(-F(u));N+=bad(upper,m,z)
   if N>=17:break
 z=deepcopy(q);z['psd'].pop('1');N+=bad(upper,m,z)
 z=decode(q,'x');z[0]=2;N+=bad(sdp,m,z)
 z=decode(q,'x');z[-1]=2;N+=bad(sdp,m,z)
 z=decode(q,'b');z[1]=m.N[1];N+=bad(radial,m,z)
 z=decode(q,'joint');z[1]=F(1,2);N+=bad(sdp,m,z)
 z=decode(q,'lp');z[:]=[0]*len(z);N+=bad(rbound,m,z)
 N+=bad(shared,m,decode(q,'joint'),decode(q,'b'))
 N+=bad(actual,12,8,[0,3,255])
 N+=bad(psd,[1,2,1],2,'indefinite')
 N+=bad(psd,[0,1,1],2,'zero pivot')
 ck(N>=15);print(N,'rejections')
if __name__=='__main__':
 data=json.loads(Path(__file__).with_name('cert.json').read_text())
 ck(set(data)=={'25','26'})
 for n in (25,26):
  m=Model(n,8,True);q=data[str(n)]
  case(m,q)
 controls(m,q)
 beta_check()
 for p,n in [(3,7),(4,8)]:
  for t in range(p,2*p-1):
   rows=[(a,b)for T,a,b in facets(n,p)if T[-1]==t]
   for w in set(columns(n,p,t)):
    ck(all(dot(w,a)<=b for a,b in rows),'local hull')
 for n in (25,26):
  for r in range(n//4+1):
   f=[frozenset(range(4*i,4*i+4)) for i in range(r)]
   w=[0,0,r,capacity(n,4,6,f)]
   ck(all(dot(w,a)<=b for T,a,b in facets(n,4) if T[-1]==6),'mark')
 codes()
 print('PASS')
