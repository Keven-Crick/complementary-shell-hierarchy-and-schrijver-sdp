# SPDX-License-Identifier: Apache-2.0
from fractions import Fraction as F
from itertools import combinations
from math import comb as C,isqrt,lcm
from eight import H,J
from inherited import K,price,ck
def hull(n):
    c=n//4;pts=[]
    for r in sorted(set(range(min(c+1,15)))|set(range(max(0,c-14),c+1))):
        v=H(n,r)
        while len(pts)>=2:
            i,x=pts[-2];j,y=pts[-1]
            if (y-x)*(r-j)>(v-y)*(j-i):break
            pts.pop()
        pts.append((r,v))
    return pts
def panel(n):
    a=isqrt(3*n);c=n//4
    R=[([c,c,1,0,0],c)]
    T=hull(n)
    for (i,x),(j,y) in zip(T,T[1:]):
        b=j-i;g=x-y;z=b*x+g*i
        R.append(([z,z-b*J(n-2,6),g,b,0],z))
    A=J(n,5);B=A-J(n-3,5)
    R.extend([([n,n,4,0,0],n),([n*A,2*A+(n-2)*B,n-4+4*B,6,0],n*A)])
    grids=[]
    for s in (1,-1):
        u=(n-(1-s))%4
        h=a-(a-u)%4;grids.append([u,h-4,h,h+4,h+8])
        for r in [h-4,h,h+4]:
            A=[u,r,r+4];p=price(n,A)
            R.append(([-s*x for x in p]+[(1+s)*sum(x*y for x,y in zip(p,K(n,n,3)))],p[0]))
    return R,grids
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def simplex(R):
    m=len(R);T=[]
    for i,(a,b) in enumerate(R):
        ck(b>=0,'rhs')
        T.append(list(map(F,a+[int(i==j)for j in range(m)]+[b])))
    z=list(map(F,[0]*4+[-1]+[0]*(m+1)));basis=list(range(5,5+m))
    while min(z[:-1])<0:
        j=next(k for k,a in enumerate(z[:-1]) if a<0)
        i=min((i for i in range(m)if T[i][j]>0),key=lambda i:(T[i][-1]/T[i][j],basis[i]))
        r=T[i];r=[x/r[j]for x in r];T[i]=r;basis[i]=j
        for row in T+[z]:
            if row is not r and row[j]:row[:]=[a-row[j]*b for a,b in zip(row,r)]
    x=[F(0)]*(m+5)
    for i,k in enumerate(basis):x[k]=T[i][-1]
    return x[:5],z[5:-1]
def solve(A,b):
    T=[list(map(F,v))+[F(z)] for v,z in zip(A,b)]
    for j in range(len(b)):
        k=next(i for i in range(j,len(b))if T[i][j])
        T[j],T[k]=T[k],T[j];r=T[j]=[a/T[j][j]for a in T[j]]
        for i,q in enumerate(T):
            if i!=j:q[:]=[a-q[j]*v for a,v in zip(q,r)]
    return [r[-1]for r in T]
def lift(n,G,x):
    atoms={n:x[-1]}
    for g,s in zip(G,[1,-1]):
        b=[(int(i==0)+s*q)/2-(s==1)*x[-1]*C(n,2*i) for i,q in enumerate(x[:4])]
        for h in combinations(g,4):
            a=solve(zip(*(K(n,u,3)for u in h)),b)
            if min(a)>=0:
                atoms.update({i:v for i,v in zip(h,a)if v});break
        else:raise ValueError('lift')
    return sorted(atoms.items())
def make(n):
    R,g=panel(n);x,w=simplex(R)
    return dict(n=n,x=x,w=w,mass=lift(n,g,x))
def verify(d):
    n=d['n'];R,g=panel(n)
    x=list(map(F,d['x']));w=list(map(F,d['w']));M=[(i,F(v))for i,v in d['mass']]
    ck(len(x)==5 and min(x)>=0 and all(dot(a,x)<=b for a,b in R),'root')
    ck(len(w)==len(R) and min(w)>=0 and dot(w,[b for a,b in R])==x[-1] and all(dot(w,[a[i]for a,b in R])>=(i==4)for i in range(5)),'dual')
    ck(all(u in g[0]+g[1]+[n] and 0<=u<=n and p>0 for u,p in M) and sum(p for u,p in M if u==n)==x[-1] and sum(v for u,v in M)==1,'mass')
    for i in range(4):
        ck(sum(p*K(n,u,3)[i] for u,p in M)==(i==0) and sum((-1)**((n-u)//2)*p*K(n,u,3)[i]for u,p in M)==x[i],'moments')
    shifts(n,M)
def shifts(n,M):
    h=hull(n);c=n//4
    kt=[]
    for u,p in M:
        v=[1,u]
        for j in range(1,6):v.append((u*v[-1]-(n-j+1)*v[-2])//(j+1))
        kt.append(v)
    den=lcm(*(p.denominator for u,p in M));z=den
    last=[0]*len(M);val=[int(p*den)for u,p in M]
    for a in range(n+1):
        def get(t):return sum(v*k[t]for v,k in zip(val,kt))
        if a%2:
            b,r,y=map(get,[1,3,5])
            ck(min(b,r,y)>=0 and b+r<=z and y<=(z-b-r)*J(n,5)+r*J(n-3,5),('odd',a))
        else:
            b,r,y,v=map(get,[0,2,4,6]);s=z-b-r
            ck(min(b,r,y,v)>=0 and y<=c*s,('simplex',a))
            for (i,f),(j,g0)in zip(h,h[1:]):
                if y<=j*s:
                    ck((v-r*J(n-2,6))*(j-i)<=(j*s-y)*f+(y-i*s)*g0,('terminal',a))
                    break
        if a<n:
            nxt=[]
            for v,b,(u,_) in zip(val,last,M):
                t,r=divmod(u*v-(n-a+1)*b,a+1);ck(not r,'recurrence');nxt.append(t)
            last,val=val,nxt;z=z*(n-a)//(a+1)
