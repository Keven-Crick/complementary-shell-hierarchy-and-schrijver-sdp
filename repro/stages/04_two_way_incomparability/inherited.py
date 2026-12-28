"""Exact Wave 17 certificates. Grid helpers adapted from the Wave 16 generator."""
import sys,json,math,itertools,copy
from math import comb as C,factorial as fac
from fractions import Fraction as F
from pathlib import Path
cases=[[3,5822,[132],"site"],[3,1562,[68],"slack"],[3,1206,[60],"site"],[3,1386,[64],"slack"],[3,2590,[88],"site"],[3,1750,[72],"slack"],[3,1934,[76],"site"],[3,4214,[112],"slack"],[3,3618,[104],"site"],[3,1218,[60],"slack"],[3,2362,[84],"site"],[3,3922,[108],"slack"],[3,6926,[144],"site"],[3,1946,[76],"slack"],[3,6930,[144],"site"],[3,1950,[76],"slack"],[3,13354,[200],"site"],[3,3634,[104],"slack"],[3,5138,[124],"site"],[3,2378,[84],"slack"],[3,2142,[80],"site"],[3,3102,[96],"slack"],[3,3346,[100],"site"],[3,12346,[192],"slack"],[3,1550,[68],"site"],[3,10850,[180],"slack"],[3,4194,[112],"site"],[3,6954,[144],"slack"],[3,4498,[116],"site"],[3,2158,[80],"slack"],[4,117422978,[8040,25296],"pair"],[5,35808430,[8112,17096],"gcd"],[6,692769418,[16232,49724,87496],"gcd"],[6,63025104711070,[4895932,14997856,26390732],"overlap"],[8,34107461692558,[3148312,9557532,16366964,24204816],"gcd"]]
def ck(t,s):
    if not t:raise ValueError(s)
def phase(n,m,a):
    ck((n%4==2 if m==3 else (n+2)%math.lcm(4,m+1)==0) and n>=4*m+4,'residue')
    ck(len(a)==m//2 and all(x>=8 and x%4==0 for x in a) and all(x+8<=y for x,y in zip(a,a[1:])) and a[-1]+4<n,'grid')
    # sign of (b sqrt(n)-1)^m He_m(ab/(b sqrt(n)-1))
    def sign(x,b):
        A,B=(1,0),(x*b,0)
        for i in range(1,m):
            u,v=A
            A,B=B,(x*b*B[0]-i*((1+n*b*b)*u-2*b*n*v),x*b*B[1]-i*((1+n*b*b)*v-2*b*u))
        u,v=B
        if u*v>=0:return (u+v>0)-(u+v<0)
        return ((u*u>v*v*n)-(u*u<v*v*n))*(1 if u>0 else -1)
    if m==3 and (5*a[0]+2)**2<75*n and 300*n<(10*a[0]+5)**2:return 'slack'
    b,d=(1000,450) if m==6 and n>10**12 else (4*m,3*m)
    for x in a:ck(sign(x,b)*sign(x,d)<0,'phase')
    for x,y in zip(a,a[1:]):
        ck(b*d*(y-x)*math.isqrt(n)>b*y-d*x,'isolation')
    return 'main'
def K(n,u,d):
    v=[1,u]
    for j in range(1,2*d):
        t,r=divmod(u*v[-1]-(n-j+1)*v[-2],j+1);ck(r==0,'recurrence');v.append(t)
    return v[::2]
def price(n,X):
    # Newton elimination in even Krawtchouks via two multiplications by u
    h=[1]
    for x in X:
        t=[0]*(len(h)+1)
        for i,c in enumerate(h):
            j=2*i;t[i+1]+=c*(j+1)*(j+2)
            t[i]+=c*((j+1)*(n-j)+j*(n-j+1)-x*x)
            if i:t[i-1]+=c*(n-j+1)*(n-j+2)
        h=t
    for j in range(len(h)):
        u=n-2*j
        ck(sum(v*k for v,k in zip(h,K(n,u,len(X))))==math.prod(u*u-x*x for x in X),'polynomial')
    return h
def J(n,w,m):
    z=1
    for j in range(m+1,w+1):z=z*(n-w+j)//j
    return z

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def H8(c,r):
    n=4*c+2;u=n-4*r
    f=u*(c-1)+(4*r-4)*(c-2)
    v=(u-1)*c+4*r*(c-1)
    return (4*r*(f//5)+u*(v//5))//6
def deficit8(c,r):
    return c*C(4*c+2,2)-(22*c-8)*r-15*H8(c,r)
def line8(c):
    # Enumerate the upper hull with integer slopes compared by products.
    pts=[]
    for r in range(c+1):
        y=H8(c,r)
        while len(pts)>1:
            i,x=pts[-2];j,z=pts[-1]
            if (z-x)*(r-j)>(y-z)*(j-i):break
            pts.pop()
        pts.append((r,y))
    return pts
def section(c):
    hull=line8(c);B=c*C(4*c+2,2);g=22*c-8
    x,y=max(zip(hull,hull[1:]),key=lambda ab:ab[1][0]-ab[0][0])
    m=F(15*(x[1]-y[1]),y[0]-x[0])
    M=15*x[1]+m*x[0]
    ck(all(15*H8(c,r)+m*r<=M for r in range(c+1)),'hull')
    return M,m
def rows(m,n,mode):
    q=m-1;c=(n-q)//(m+1);B=c*C(n,q);D=C(2*m,q)
    G=[B,B-D*J(n-2,2*m,m)]
    for i in range(2,m):
        G.append(c*sum(C(2*i,j)*C(n-2*i,q-j) for j in range(i,min(q,2*i)+1))+C(2*i,i-1)*C(n-2*i,q-i+1))
    g=G[q]
    if m==3:
        M=B-min(deficit8(c,r) for r in range(c+1))
        K=M-15*J(n-2,6,3)
        delta=F(1,c) if c%15==0 else 0
        cost,h=section(c)
        return [(M,[M,K,g+delta,15]),(cost,[cost,cost-15*J(n-2,6,3),h,15])]
    allrows=[(B,G+[D])]
    H=G[:];cost=B
    if mode=='pair':
        ck(m==4,'pair')
        H[q]+=F(1,J(n,2*q,m));H[2]-=1
    elif mode=='gcd':
        rho=B%math.gcd(D,g)
        ck(rho>0,'residue loss')
        cost-=rho
        for i in range(q):H[i]-=rho
    else:
        ck(mode=='overlap' and m%4==2 and c%4==3,'overlap')
        s=m-2;t=s+3;L=C(t,3)
        loss=F(2*C(n,s),q*L)
        cost-=loss
        for i in range(m):
            hit=sum(C(2*i,h)*C(n-2*i,t-h) for h in range(max(i-1,0),min(2*i,t)+1))
            H[i]-=loss*F(hit,C(n,t))
    return allrows+[(cost,H+[D])]
def grids(m,n,a):
    X=([2] if m%2 else [])+[v for x in a for v in (x-2,x+2)]
    Y=([0] if m%2 else [])+[v for x in a for v in (x,x+4)]
    P,Q=price(n,X),price(n,Y)
    top=math.prod(n*n-x*x for x in X)
    return X,Y,P,Q,top
