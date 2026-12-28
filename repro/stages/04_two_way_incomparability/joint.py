# SPDX-License-Identifier: Apache-2.0
"""Combined zero-residue price calculation. This is not the all-shift test."""
import inherited as z
from inherited import ck,grids,dot,J,F,C,fac,math
cases=[v[:3]for v in z.cases[-5:-1]]+[[7,645254654,[29324,60120,95268]]]
def menu(m,n):
    q=m-1;c=(n-q)//(m+1);D=C(2*m,q);B=c*C(n,q)
    G=[B,B-D*J(n-2,2*m,m)]
    for i in range(2,m):
        G.append(c*sum(C(2*i,j)*C(n-2*i,q-j) for j in range(i,min(q,2*i)+1))+C(2*i,i-1)*C(n-2*i,q-i+1))
    G.append(D);gamma=math.gcd(D,G[q]);rho=B%gamma
    R={'old':(B,G)}
    if rho:R['gcd']=z.rows(m,n,'gcd')[1]
    if m==4:
        R['pair']=z.rows(m,n,'pair')[1]
        if rho==0:
            T=G.copy();T[2]-=gamma;T[3]+=F(gamma,J(n,6,4))
            R['lattice']=B,T
    if m%4==2 and c%4==3:R['overlap']=z.rows(m,n,'overlap')[1]
    return R
def info(m,n,a):
    ck(z.phase(n,m,a)=='main','window')
    R=menu(m,n);X,Y,P,Q,f=grids(m,n,a);q=m-1
    tau=fac(2*m)//C(2*m,q)
    ck(all(tau*g[q]>Q[q]for B,g in R.values()),'direction')
    r={k:F(tau*B-Q[0],tau*g[q]-Q[q])for k,(B,g)in R.items()}
    return R,X,Y,P,Q,f,r
def build(m,n,a):
    R,X,Y,P,Q,f,r=info(m,n,a);tau=fac(2*m)//C(2*m,m-1)
    d=dict(n=n,m=m,a=a,rows=R)
    for key,k in [('before','old'),('after',min(r,key=r.get))]:
        t=r[k];Z=[0]*(m-1)+[t];y=Z+[F(Q[0]-dot(Z,Q),Q[m])]
        v=F(P[0]+Q[0]+dot(Z,P)-dot(Z,Q),2*f);u=[v]
        for g,s in [(X,1),(Y,-1)]:
            for h in g:
                l=[i for i in g if i!=h];A=z.price(n,l)
                u.append(F(A[0]+s*dot(A,Z)-2*(s==1)*v*math.prod(n*n-i*i for i in l),2*math.prod(h*h-i*i for i in l)))
        d[key]=dict(k=k,y=y,u=u,w=F(P[m-1]-Q[m-1],tau*R[k][1][m-1]-Q[m-1]))
    return d
def verify(d):
    m,n,a=d['m'],d['n'],d['a']
    R,X,Y,P,Q,f,r=info(m,n,a)
    ck({i:(F(b),list(map(F,g)))for i,(b,g)in d['rows'].items()}==R,'menu')
    grid=[n]+X+Y
    for label in ['before','after']:
        h=d[label];k=h['k'];y=list(map(F,h['y']));u=list(map(F,h['u']));w=F(h['w'])
        ck(k==('old'if label=='before'else min(r,key=r.get)),'contact')
        ck(len(y)==m+1 and all(0<=v<=J(n,2*i,m)for i,v in enumerate(y)) and not any(y[:m-1]),'caps')
        ck(len(u)==len(grid) and min(u)>=0 and sum(u)==1,'mass')
        for i in range(m+1):
            v=[b*z.K(n,j,m)[i]for b,j in zip(u,grid)]
            ck(sum(v)==int(i==0)and sum(v[:m+1])-sum(v[m+1:])==y[i],'moments')
        hmax=max(X+Y)
        ck(hmax*4<=n and u[0]**4*C(n,2*m+2)**2>2*n*2**(2*((hmax*hmax+n-1)//n)),'bulk')
        for i,(B,G)in R.items():
            if label=='after' or i=='old':ck(dot(G,y)<=B,'budget')
        B,G=R[k];v=w*F(Q[m],G[m]);D=[P[i]-(1-w)*Q[i]-v*G[i]for i in range(m+1)]
        ck(0<w<1 and D[-2:]==[0,0] and max(D[:-2])<0 and 2*f*u[0]==P[0]+(1-w)*Q[0]+v*B,'price')
    t=F(d['before']['u'][0])-F(d['after']['u'][0])
    ck(t>=0 and (t==0)==(m==7),'strict')
