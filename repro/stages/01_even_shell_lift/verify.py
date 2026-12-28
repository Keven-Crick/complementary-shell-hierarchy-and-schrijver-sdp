"""Wave 15 independent verifier. No solver imports and no floating decisions."""
import json,copy
from pathlib import Path
from fractions import Fraction as Q
from math import comb as choose, factorial as fact, prod, isqrt
from itertools import combinations
def require(ok,tag):
    if not ok: raise ValueError(tag)
def cap(n,m,w):
    return 1 if w<=m else (n*cap(n-1,m,w-1))//w
def dot(a,b):
    require(len(a)==len(b),'arity')
    return sum(x*y for x,y in zip(a,b))
def krow(n,j,d):
    v=[1,n-2*j]
    for i in range(1,d):
        z,r=divmod(v[1]*v[-1]-(n-i+1)*v[-2],i+1)
        require(not r,'recurrence')
        v.append(z)
    return v[::2]
def phase(m,n,A):
    # H_m at a*b/(b*sqrt(n)-1), multiplied by the positive denominator^m
    def sign(a,b):
        D=[1+n*b*b,-2*b]
        u,v=[1,0],[a*b,0]
        for i in range(1,m):
            w=[u[0]*D[0]+n*u[1]*D[1],u[0]*D[1]+u[1]*D[0]]
            u,v=v,[a*b*s-i*t for s,t in zip(v,w)]
        h,k=v
        if h*k>=0:return (h+k>0)-(h+k<0)
        return ((h*h>n*k*k)-(h*h<n*k*k))*(1 if h>0 else -1)
    return all(sign(a,4*m)*sign(a,3*m)<=0 for a in A)
def parameters(n,m):
    q=m-1
    c,R=divmod(n-q,m+1)
    D=choose(2*m,q)
    beta=Q(1) if R<=1 else Q(m-R,m+1-R)
    B=choose(n,q)*c
    g=c*choose(2*q,q)+beta*choose(2*q,q-1)*(n-2*q)
    return c,D,B,g,B-D*cap(n-2,m,2*m)
def tight8(n):
    C,D,B,g,K=parameters(n,3)
    require(n%4==2 and D==15 and g==6*C+4*n-16,'pair')
    top=0
    for r in range(C+1):
        u=n-4*r
        g0=(n-1)*C-4*r
        g1=(n-4)*C-(n-4)-4*(r-1)
        require(u*g0+4*r*g1==2*(B-g*r),'partition')
        h=(u*(g0//5)+4*r*(g1//5))//6
        top=max(top,D*h+int(g)*r)
    return [top,top-B+K,int(g),D]
def profile(n,m,J,p,small=False):
    require(len(set(J))==len(p)==len(J) and J[0]==0 and max(J)<=n//2 and min(J)==0,'support')
    require(sum(p)==1 and min(p)>=0,'probability')
    H=[krow(n,j,n if small else 2*m) for j in J]
    y=[]
    for i in range(m+1):
        v=[r[i] for r in H]
        require(dot(v,p)==int(i==0),'zero')
        y.append(dot([x*(-1)**j for x,j in zip(v,J)],p))
    require(all(0<=x<=cap(n,m,2*i) for i,x in enumerate(y)) and sum(y[:m//2+1])<=1,'caps')
    if small:
        b=[dot([r[i] for r in H],p) for i in range(n//2+1)]
        require(min(b)>=0 and b[::-1][:m+1]==y and sum(b)==2**(n-1)*p[0],'radial')
        for j in range(n//2+1):
            require(dot([Q(a,choose(n,2*i))for i,a in enumerate(krow(n,j,n))],b)>=0,'transform')
    else:
        u=n-2*min(J[1:])
        require(n>=4*u and n>=4*m+4,'bulk range')
        require((p[0]**2*choose(n,2*m+2))**2>2*n*4**((u*u+n-1)//n),'bulk')
    return y

def eight(d):
    n=d['n'];mode=d['mode'];J=d['levels'];p=list(map(Q,d['p']))
    s=list(map(Q,d['dual']))
    lift=tight8(n)
    require(d['lift']==lift,'lift')
    c=n//4
    H=[1,1,c,cap(n,3,6)]
    y=profile(n,3,J,p,True)
    if mode>=1:require(y[0]+y[1]+y[2]/c<=1,'joint')
    if mode>=2:require(15*y[3]+(6*c+4*n-16)*y[2]<=c*choose(n,2),'both')
    if mode==3:require(dot(y,lift)==lift[0],'lift tight')
    require(len(s)==13+mode and min(s[4:])>=0,'dual sign')
    def row(j):
        a=krow(n,j,6);t=(-1)**j
        b=[t*u for u in a]
        return a+[-x for x in b]+b+[b[0]+b[1]]+[c*(b[0]+b[1])+b[2],15*b[3]+(6*c+4*n-16)*b[2],dot(b,lift)][:mode]
    for j in range(n//2+1):
        require(dot(row(j),s)>=int(j==0),'mask price')
    require(dot([1]+[0]*7+H+[1]+[c,c*choose(n,2),lift[0]][:mode],s)==p[0],'attainment')
    require(int(p[0]*2**(n-1))==d['floor'],'floor')
    if n==266 and mode==0:require(117 in J and p[J.index(117)]==0,'boundary')
    return d['floor']

def general(d):
    n,m,A=d['n'],d['m'],d['A'];q=m-1;k=m//2
    require(n%4==2 and (n+2)%(m+1)==0 and len(A)==k and not any(i%4 for i in A),'grid')
    X=[2]*(m%2)+[v for a in A for v in [a-2,a+2]]
    Y=[0]*(m%2)+[v for a in A for v in [a,a+4]]
    for grid in (X,Y):require(min(grid)>=0 and sorted(set(grid))==grid and max(grid)<n,'nodes')
    J=d['levels'];p=list(map(Q,d['p']))
    require(J==[0]+[(n-j)//2 for j in X+Y],'support')
    y=profile(n,m,J,p)
    require(y[:-1]==[0,1]+[0]*(m-2) and y[-1]==Q(d['y']),'low')
    c,D,B,g,_=parameters(n,m)
    J1=B-choose(n-2,q)*(c-1)
    require([D,B,g,J1]==[d['D'],d['B'],d['g'],d['J']],'coefficients')
    require(0<J1<=B and J1<=B-D*cap(n-2,m,2*m),'T rounding')
    require(D*y[m]+g*y[q]<=B and D*y[m]+J1>B,'exclusion')
    P=d['P'];O=d['Q'];F=d['F']
    for grid,f in [(X,P),(Y,O)]:
        for j in range(m+1):
            require(dot(krow(n,j,2*m),f)==prod((n-2*j)**2-v*v for v in grid),'polynomial')
    require(dot(P,krow(n,0,2*m))==F>0,'top')
    H=[cap(n,m,2*i) for i in range(m+1)]
    require(H==d['H'],'recursive')
    w,fee,lam,mu,ub=[Q(d[s])for s in ['w','fee','lam','mu','ub']]
    z=list(map(Q,d['z']))
    require(len(z)==m+1 and 0<w<1 and min(fee,lam,mu,*z)>=0,'sign')
    require(fee*D==w*fact(2*m),'terminal')
    for i in range(m+1):
        pay=fee*{0:B,1:J1,q:g,m:D}.get(i,0)+lam*(i<=k)+mu*((i<=1)+Q(int(i==q),H[q]))+z[i]
        require(pay>=P[i]-(1-w)*O[i],'overcoverage')
    require(2*F*ub==P[0]+(1-w)*O[0]+fee*B+lam+mu+dot(z,H),'bound')
    gap=p[0]-ub
    require(gap>0 and (8*gap*n**(m+1))**2*n>fact(m)**2,'gap')
    require(n-1>(m+2)*n.bit_length()+4,'floor margin')
    if n in [195498,1393162]:require(phase(m,n,A),'phase')
    return phase(m,n,A)

def local(n,m,lengths):
    c,D,B,g,K=parameters(n,m)
    r,s=lengths[2*m-2],lengths[2*m]
    a,b=lengths[0],lengths[2]
    require(sum(lengths[:m+1:2])<=1,'simplex')
    require(all(lengths[w]<=cap(n,m,w)for w in range(0,2*m+1,2)),'code caps')
    require((a+b)*cap(n,m,2*m-2)+r<=cap(n,m,2*m-2),'code joint')
    require(g*r+D*s<=B and B*a+K*b+g*r+D*s<=B,'general lift')
    if m==3 and n%4==2:
        M,k,t,u=tight8(n)
        require(M*a+k*b+t*r+u*s<=M,'Astra')
    return B*a+K*b+g*r+D*s
def audit_code(n,m,code,centers):
    require(all(0<=v<2**n and v.bit_count()%2==0 for v in code),'even')
    require(all((a^b).bit_count()>=2*m+2 for a,b in combinations(code,2)),'distance')
    def evaluate(x):
        arr=[0]*(n+1)
        for v in code:arr[(v^x).bit_count()]+=1
        return local(n,m,arr)
    for x in centers:evaluate(x)
    y=[0]*(n+1);s=0
    for x in code:
        s+=evaluate(x^(2**n-1))
        for v in code:y[(x^v).bit_count()]+=1
    c,D,B,g,K=parameters(n,m)
    require(s==B*y[n]+K*y[n-2]+g*y[n-2*m+2]+D*y[n-2*m],'complement average')
def incidence(n,m,blocks):
    # Check individual marks directly, including the point-floor refinement.
    from collections import Counter
    q=m-1;c,D,B,g,k=parameters(n,m)
    small=[v for v in blocks if len(v)==2*q]
    big=[v for v in blocks if len(v)==2*m]
    require(all(len(a^b)>=2*m+2 for a,b in combinations(blocks,2)),'blocks')
    used=Counter();cost=Counter();counts=Counter()
    total=0
    for X in big:
        for t in combinations(sorted(X),q):used[t]+=1
    for t in combinations(range(n),q):
        j=sum(len(X.intersection(t))==q-1 for X in small)
        covered=any(X.issuperset(t)for X in small)
        limit=0 if covered else (n-q-m*j)//(m+1)
        require(0<=used[t]<=limit,'actual marks')
        total+=limit
        for A in combinations(t,q-1):
            cost[A]+=limit;counts[A]+=used[t]
    require(D*len(big)<=total<=B-g*len(small),'affine')
    if (n-q)%(m+1)<=1:
        require(total==B-g*len(small),'exact affine')
        for A,value in cost.items():
            e=sum(X.issuperset(A)for X in small)
            h=sum(len(X.intersection(A))==q-2 for X in small)
            require(value==(n-q+1)*c-e*(m*c+n-2*q)-(m+1)*h,'inner price')
    require(all(counts[A]%(m+2)==0 for A in cost),'division')
    require(choose(2*m,q-1)*len(big)<=sum(t//(m+2) for t in cost.values()),'floors')
def examples():
    # Extended binary Golay from a cyclic [23,12] generator.
    from collections import Counter
    pol=sum(1<<i for i in [0,1,5,6,7,9,11])
    C=[0]
    for j in range(12):C+= [x^(pol<<j)for x in C]
    C=[x+((x.bit_count()%2)<<23)for x in C]
    require(Counter(x.bit_count()for x in C)=={0:1,8:759,12:2576,16:759,24:1},'Golay')
    for n in [24,26]:
        for center in [0,3,15,63,255,4095,(1<<n)-1]:
            a=[0]*(n+1)
            for v in C:a[(v^center).bit_count()]+=1
            local(n,3,a)
    L=[0]
    for v in C:
        if all((v^w).bit_count()>=12 for w in L):L+=[v^w for w in L]
    require(len(L)>=8,'subcode')
    audit_code(24,5,L,range(512))
    # Puncture two occupied sites of a weight-12 word, restricting to equal bits.
    v=next(v for v in L if v.bit_count()==12)
    order=sorted(range(24),key=lambda i:(v>>i)&1)
    H=[sum(((w>>i)&1)<<j for j,i in enumerate(order)) for w in L]
    H=[w%(1<<22)for w in H if w>>22 in (0,3)]
    require(min(w.bit_count() for w in H if w)==10,'puncture')
    audit_code(22,4,H,range(512))
    rm=[sum(((a&i).bit_count()%2^c)<<i for i in range(32)) for a in range(32)for c in [0,1]]
    for m in [3,4,5,6,7]:audit_code(32,m,rm,range(256))
    for m in range(3,10):
        u=2*m-2;v=2*m
        S=set(range(u));T=set(range(m-2))|set(range(u,3*m))
        # Simultaneous radii with maximum allowed overlap.
        for n in [3*m+1+(3*m+1)%2,4*(m+1)-2]:
            blocks=[S,T]
            if m<=5:incidence(n,m,blocks)
            audit_code(n,m,[sum(1<<i for i in B)for B in blocks],[0,3,15])
            audit_code(n,m,[3,(1<<(v+2))-4],[0])
            if m<=5:
                n0=2*m+4
                audit_code(n0,m,[0,2**(2*m+2)-1],range(1<<n0))
    # A mark hit by q penultimate blocks. Their remainders are disjoint.
    for m in (3,4,5):
        q=m-1
        family=[(set(range(q))-{i})|set(range(q+i*m,q+(i+1)*m)) for i in range(q)]
        start=q+q*m
        big=set(range(start,start+2*m))
        for n in [6*(m+1)-2,6*(m+1)]:
            require(max(big)<n,'ambient')
            incidence(n,m,family+[big])
            audit_code(n,m,[sum(1<<j for j in v) for v in family+[big]],[0])
    return len(L),len(H)

def main(data):
    g,d=data['general'],data['regress']
    require([(v['n'],v['mode']) for v in d]==[(n,i) for n in (50,266,438)for i in range(4)],'catalog')
    require([(v['n'],v['m']) for v in g]==list(zip([735933938,218098486,1412768894,302561310,50580824074,36100544598,195498,1393162],[4,5,6,7,8,9,4,5])),'catalog')
    for h in g:
        print('d',2*h['m']+2,'n',h['n'],'strict dual separation; phase',general(h))
    for i,ref in enumerate([[14687,2327,256,15],[2326170,69630,1444,15],[10431620,189980,2390,15]]):
        a,b,c,e=map(eight,d[4*i:4*i+4])
        require(tight8(d[4*i]['n'])==ref,'archived coefficients')
        require(a>=b>c>e,'ordering')
        if not i:
            require(a==b==25402712554 and c==25391021637 and e==25206607496,'fifty')
            require(a-c==11690917>=7987633 and c-e==184414141,'drops')
        else:require(a>b,'strict')
        print('d 8 n',d[4*i]['n'],'Pack-Both',a-c,'Both-lift',c-e)
    print('real codes PASS, subcode sizes',examples())
    count=0
    def neg(fn,h,label):
        nonlocal count
        try:fn(h)
        except ValueError as e:
            if str(e)!=label: raise
            count+=1
            return
        raise RuntimeError('accepted '+label)
    for a in g:
        for key,label in [('P','polynomial'),('p','probability'),('g','coefficients'),('J','coefficients'),('H','recursive'),('fee','terminal'),('ub','bound')]:
            h=copy.deepcopy(a)
            if type(h[key])==list:h[key][0]=Q(h[key][0])+1
            else:h[key]=Q(h[key])+1
            neg(general,h,label)
        neg(general,dict(a,lam=-1),'sign')
    for a in d:
        h=copy.deepcopy(a);h['dual'][0]=Q(h['dual'][0])-1
        neg(eight,h,'mask price')
        h=copy.deepcopy(a);h['lift'][1]+=1
        neg(eight,h,'lift')
    print(count,'reason-specific mutations rejected')
    require(count==88,'mutations')
if __name__=='__main__':main(json.loads(Path(__file__).with_name('cert.json').read_text()))
