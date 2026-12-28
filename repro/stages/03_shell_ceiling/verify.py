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
def build(m,n,a,mode):
    X,Y,P,Q,top=grids(m,n,a)
    q=m-1;c=(n-q)//(m+1)
    R=rows(m,n,mode)
    def profile(z,w):
        y=z+[F(Q[0]-dot(z,Q),Q[m])]
        p=F(P[0]+Q[0]+dot(z,P)-dot(z,Q),2*top)
        mass=[p]
        for grid,sg in ((X,1),(Y,-1)):
            for u in grid:
                other=[x for x in grid if x!=u];v=price(n,other)
                mass.append(F(v[0]+sg*dot(v,z)-(2*p*math.prod(n*n-x*x for x in other) if sg==1 else 0),2*math.prod(u*u-x*x for x in other)))
        return dict(y=y,mass=mass,w=w)
    profiles={}
    for name,(B,G) in zip(['previous','new'],R):
        f=F(Q[m],G[m]);A=f*G[q]-Q[q]
        z=F(f*B-Q[0],A);w=F(P[q]-Q[q],A)
        if mode=='slack':z=c;w=0
        profiles[name]=profile([0]*q+[z],w)
    if m==3:
        profiles['delsarte']=profile([0,0,F(n*(3*n-2-a[0]**2),24)],0)
        profiles['pack']=profile([0,1,c],0)
        profiles['joint']=profile([0,0,c],0)
    return dict(m=m,n=n,a=a,mode=mode,rows=R,profiles=profiles)
def check(d):
    m,n,a,mode=[d[x] for x in ('m','n','a','mode')]
    ck((phase(n,m,a)=='slack')==(mode=='slack'),'window')
    R=rows(m,n,mode);q=m-1
    ck(R==[(F(x),list(map(F,y))) for x,y in d['rows']],'coefficients')
    X,Y,P,Q,top=grids(m,n,a)
    grid=[n]+X+Y
    km=[K(n,u,m) for u in grid];sg=[(-1)**((n-u)//2) for u in grid]
    ck(sg==[1]*(m+1)+[-1]*m and P[m]==Q[m]==fac(2*m),'grids')
    cap=[J(n,2*i,m) for i in range(m+1)]
    pvals={}
    for name in ['previous','new']+(['delsarte','pack','joint'] if m==3 else []):
        v=d['profiles'][name];w=F(v['w']);pr=list(map(F,v['mass']));y=list(map(F,v['y']))
        ck(len(pr)==2*m+1 and min(pr)>=0 and sum(pr)==1,'mass')
        ck(len(y)==m+1 and min(y)>=0,'shell')
        for i in range(m+1):
            ck(sum(u*h[i] for u,h in zip(pr,km))==int(i==0),'near')
            ck(sum(s*u*h[i] for s,u,h in zip(sg,pr,km))==y[i],'far')
        u=max(X+Y)
        ck(4*u<=n and pr[0]**4*C(n,2*m+2)**2>2*n*2**(2*((u*u+n-1)//n)),'bulk')
        ck(0<=w<1,'discount')
        obj=2*top*pr[0]
        if name=='delsarte':
            a0=a[0]
            # Q' = Q + ((a+4)^2-a^2-12)*s(s-a^2)
            ck(a0*a0<a0*a0+12<(a0+4)**2,'roots')
            Qp=[x+(8*a0+4)*y0 for x,y0 in itertools.zip_longest(Q,price(n,[0,a0]),fillvalue=0)]
            ck(P[0]<Qp[0] and P[1]<Qp[1] and P[2:]==Qp[2:] and obj==P[0]+Qp[0],'delsarte')
        else:
            ck(all(x<=t for x,t in zip(y,cap)) and sum(y[:m//2+1])<=1,'boxes')
            if name!='pack':ck(y[0]+y[1]+y[q]/cap[q]<=1,'joint')
            if name in ('pack','joint') or mode=='slack':
                low=P[1]-Q[1];high=cap[q]*(P[q]-Q[q])
                ck(P[0]<Q[0] and high>low>0 and obj==P[0]+Q[0]+high+low*(name=='pack'),'unpriced')
            if name in ('previous','new'):
                for B,G in R[:1+int(name=='new')]:ck(dot(y,G)<=B,'row')
                if mode!='slack':
                    f=w*F(Q[m],G[m])
                    A=[P[i]-(1-w)*Q[i]-f*G[i] for i in range(m+1)]
                    ck(max(A[:q])<0 and A[q:]==[0,0] and obj==P[0]+(1-w)*Q[0]+f*B,'dual')
        pvals[name]=pr[0]
    c=(n-2)//4
    delta=pvals['previous']-pvals['new']
    ck((delta==0 if mode=='slack' or (m==3 and c%15 in (3,8,13,14)) else delta>0 and delta.denominator.bit_length()<n),'comparison')
    return pvals
def shifts(d):
    n=d['n'];c=(n-2)//4
    pts=line8(c)
    X,Y=grids(3,n,d['a'])[:2]
    grid=[n]+X+Y
    masses=list(map(F,d['profiles']['new']['mass']))
    den=math.lcm(*(v.denominator for v in masses))
    m0=[int(v*den) for v in masses]
    kt=[[1,u] for u in grid]
    for u,v in zip(grid,kt):
        for i in range(1,6):v.append((u*v[-1]-(n-i+1)*v[-2])//(i+1))
    val=m0;last=[0]*7;scale=den
    for ell in range(n+1):
        def sh(t):return sum(w*k[t] for w,k in zip(val,kt))
        if ell%2:
            a,b,z=map(sh,[1,3,5])
            ck(min(a,b,z)>=0 and a+b<=scale,'odd simplex')
            ck(z<=(scale-a-b)*J(n,5,3)+b*J(n-3,5,3),'odd hull')
        else:
            a,b,r,z=map(sh,[0,2,4,6])
            u=scale-a-b
            ck(min(a,b,r,z)>=0 and r<=c*u,'even simplex')
            yield0=b*J(n-2,6,3)
            for (i,x),(j,y) in zip(pts,pts[1:]):
                if r<=j*u:
                    ck((z-yield0)*(j-i)<=(j*u-r)*x+(r-i*u)*y,'chord')
                    break
        if ell<n:
            nxt=[]
            for v,w,u in zip(val,last,grid):
                a,b=divmod(u*v-(n-ell+1)*w,ell+1);ck(b==0,'kraw');nxt.append(a)
            last,val=val,nxt;scale=scale*(n-ell)//(ell+1)
    ck(scale==den and val==[v*(-1)**((n-u)//2) for u,v in zip(grid,m0)],'end parity')
def identities():
    left=[0,0,18,0,17,0,0,8,0,22,0,0,13,0,12]
    right=[22,1,15,0,7,12,6,20,0,12,12,6,20,0,12]
    for t in range(15):
        c=300+t
        for side,lst in [(0,left),(1,right)]:
            A=[]
            for i in range(15):
                z=[deficit8(c+j,c+j-i if side else i) for j in (0,15,30)]
                ck(z[0]+z[2]==2*z[1] and z[1]>=z[0],'slope')
                A.append(z)
            ck(min(x[0] for x in A)==lst[t]==min(x[0] for x in A if x[1]==x[0]),'min loss')
    for c in range(3):
        # Normalize endpoint type by subtracting a clique vertex label.
        for u,v in itertools.product(range(3),repeat=2):
            def e(x,y):return (1-x-y)%3
            if e(0,u)<=1 and e(0,v)<=1 and u and v:ck(e(u,v)==2,'clique')
    for m in range(6,100,4):
        for i in range(2,m):
            ck((i+2)*C(m+3-i,3)%4==0,'annihilation')
        ck(C(m+1,3)%2==1,'odd subset')
        for c in range(3,40,4):
            n=(m+1)*c+m-1
            ck(((n-m+2)*c)%4==2 and ((m+1)*(m-2)-m*c-n+2*(m-1))%4==2,'mod4')
def controls(d):
    count=0
    def neg(x,msg,fn=check):
        nonlocal count
        try:fn(x)
        except ValueError as exc:
            ck(str(exc)==msg,('wrong rejection',msg,str(exc)))
            count+=1;return
        raise ValueError('accepted mutation')
    for idx in range(2):
        x=copy.deepcopy(d);x['rows'][idx][1][-2]=0;neg(x,'coefficients')
    for nm in d['profiles']:
        x=copy.deepcopy(d);x['profiles'][nm]['mass'][0]=0;neg(x,'mass')
        x=copy.deepcopy(d);x['profiles'][nm]['y'][-1]=0;neg(x,'far')
    x=copy.deepcopy(d);x['profiles']['new']['w']=-1;neg(x,'discount')
    if d['mode']!='slack':
        x=copy.deepcopy(d);x['profiles']['new']['w']=0;neg(x,'dual')
    if d['m']==3 and d['mode']=='site' and (d['n']-2)//4%15 not in (3,8,13,14):
        x=copy.deepcopy(d);x['profiles']['new']=x['profiles']['previous']
        neg(x,'row');neg(x,'chord',shifts)
    return count
def unique(pairs):
    ck(len(dict(pairs))==len(pairs),'duplicate')
    return dict(pairs)
def fail(s):raise ValueError('noninteger')
if __name__=='__main__':
    if sys.argv[1:]==['--emit']:
        print(json.dumps([build(*v) for v in cases],default=str,separators=(',',':')))
        sys.exit()
    ck(sys.argv[1:] in ([],['--stdin']),'usage')
    data=json.loads(sys.stdin.read() if len(sys.argv)>1 else Path(__file__).with_name('cert.json').read_text(),object_pairs_hook=unique,parse_float=fail,parse_constant=fail)
    ck([[x[k] for k in ['m','n','a','mode']] for x in data]==cases,'manifest')
    identities()
    num=bad=strict=0
    for x in data:
        p=check(x)
        if x['m']==3:
            shifts(x);num+=x['n']+1
            strict+=int(p['new']<p['previous'])
        else:print('new incidence',x['mode'],2*x['m']+2,x['n'],'PASS')
        bad+=controls(x)
    print('PASS',len(data),'certificates,',num,'shift distances,',strict,'strict d8 cases,',bad,'mutations')
