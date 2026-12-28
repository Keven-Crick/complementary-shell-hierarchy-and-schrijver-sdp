# SPDX-License-Identifier: Apache-2.0
from phase import *
from hunt import eig,K as kr
from eight import rows
def strip(p,r):
    n=3*p+r;d=2*p;b=F(n,p-r);N=C(n,d);k=C(d,p)*C(n-d,p)
    return dict(n=n,d=d,b=b,x=b/N,t=b*(b-1)/(N*k),dual=F(1,p-r),words=[0,2**d-1,2**p-1+((2**p-1)<<(2*p))])
def check_strip(w):
    n=w['n'];d=w['d'];p=d//2;r=n-3*p
    ck(d==2*p and p>=4 and 0<=4*r<=p,'strip')
    b,x,t,l=[F(w[k])for k in ['b','x','t','dual']]
    N=C(n,d);k=C(d,p)*C(n-d,p)
    ck(l>0 and n*l==b and (2*d-n)*l==1,'Plotkin')
    ck(N*x==b and 0<=t<=x<=F(1,2) and k*t==(b-1)*x,'triple normalization')
    ck(eig(n,d,p,0)==k and all(x+t*eig(n,d,p,j)>=0 for j in range(1,n-d+1)),'Johnson PSD')
    for j in range(n+1):
        v=1+b*F(kr(n,d,j),C(n,j))
        ck(v==0 if j in [1,n-1] else v>=x*b,'complement PSD')
    W=w['words'];ck(len(W)==3 and W[0]==0 and all(0<=i<2**n for i in W),'simplex')
    L=W+[W[1]^W[2]]
    ck(all(bin(i^j).count('1')==d for i,j in combinations(L,2)),'distance')
    ck(4*(p+r)-6*r>n,'four neighbors')
    if p>=5:ck(p+r+2<=d-2,'hull radius')
    else:
        ck(n in (12,13) and all(dot(row,[1,b,0,0])>=0 for row in rows(n)),'small hull')
def normal18(eta):
    I=[0,8,10,12,14,16,18]
    D=[[kr(18,i,k)for k in [1,2,3]]for i in I]
    A=[2**19*v[1]+40320*(i==10)-24*(i==14)for v,i in zip(D,I)]
    a=solve([D[i]for i in [1,3,4]],[-1-eta*A[i]for i in [1,3,4]])
    return dict(eta=eta,a=a,U=1+dot(a,D[0])+eta*A[0])
def example18():
    return dict(profile=[1,F(651,11),0,F(210,11),F(24,11),0,0],lp=normal18(F(0)),sdp=normal18(F(1,3000000)))
def check18(w):
    p=list(map(F,w['profile']))
    ck(p[0]==1 and len(p)==7 and all(dot(row,p)>=0 for row in rows(18)),'18 radial')
    for name in ['lp','sdp']:
        d=w[name];eta=F(d['eta']);a=list(map(F,d['a']));u=F(d['U'])
        ck(len(a)==3 and min(a)>=0 and eta>=0 and (eta==0)==(name=='lp'),'price sign')
        for i in [0,8,10,12,14,16,18]:
            R=[kr(18,i,k)for k in range(1,4)]
            price=dot(R,a)+eta*(2**19*R[1]+40320*(i==10)-24*(i==14))
            ck(1+price<=u*(i==0),'three point dual')
        ck((u==sum(p)) if name=='lp' else (u<sum(p)),'separation')
    ck(C(10,8)*C(8,6)==1260,'triple multiplicity')
    for j in [0,8,10,12,14,16,18]:
        for k in [0,8,10,12,14,16,18]:
            if 14+j+k<=36 and 2*max(j,k,14)<=14+j+k:
                u=(j+k-14)//2
                ck(kr(4,u,2)==(6 if j*k==0 else -2 if j+k==18 else 0 if u in (1,3) else 6),'character')
                if kr(4,u,2)<0:ck(sorted([j,k])==[8,10],'only adverse orbit')
