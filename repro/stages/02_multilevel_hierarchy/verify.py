"""Wave 16. All arithmetic in the proof path uses integers and Fraction."""
import sys,json,math,itertools,copy
from math import comb as C,factorial as fac
from fractions import Fraction as F
from pathlib import Path
def ck(t,s):
    if not t:raise ValueError(s)
def phase(n,m,a):
    ck((n%60==2 if m==3 else (n+2)%math.lcm(4,m+1)==0) and n>=4*m+4,'residue')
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
    for x in a:ck(sign(x,4*m)*sign(x,3*m)<0,'phase')
    for x,y in zip(a,a[1:]):
        ck(12*m*m*(y-x)*math.isqrt(n)>4*m*y-3*m*x,'isolation')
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
def data(m,n,a,weak=False):
    phase(n,m,a);q=m-1
    X=([2] if m%2 else [])+[v for x in a for v in (x-2,x+2)]
    Y=([0] if m%2 else [])+[v for x in a for v in (x,x+4)]
    P,Q=price(n,X),price(n,Y)
    top=math.prod(n*n-x*x for x in X)
    cap=[J(n,2*i,m) for i in range(m+1)]
    c=(n-q)//(m+1);D=C(2*m,q);B=c*C(n,q)
    g=c*C(2*q,q)+C(2*q,q-1)*(n-2*q)
    row=[0]*(m+1);row[q]=g;row[m]=D
    rows=[None,None,None,row[:]]
    row[0]=B;row[1]=B-D*J(n-2,2*m,m)
    rows.append(row[:])
    if m==3:
        ck(c%15==0 and B%15==0,'rounded')
        row[2]+=F(1,c)
        rows.append(row[:])
    else:
        for i in [2]+list(range(m-2,m//2,-1))+list(range(3,m//2+1)):
            row[i]=c*sum(C(2*i,h)*C(n-2*i,q-h) for h in range(i,min(2*i,q)+1))
            if i==2 or not weak:row[i]+=C(2*i,i-1)*C(n-2*i,q-i+1)
            rows.append(row[:])
    return X,Y,P,Q,top,cap,B,rows
def vertices(m,caps,L):
    q=m-1;k=m//2
    for s in [-1]+list(range(k+1)):
        for bits in itertools.product([0,1],repeat=q-k):
            if L>=2 and s in (0,1) and bits[-1]:continue
            yield [int(i==s) for i in range(k+1)]+[z*caps[k+1+i] for i,z in enumerate(bits)]
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def calc(m,n,a,weak=False):
    X,Y,P,Q,top,caps,B,rows=data(m,n,a,weak)
    alpha=[x-y for x,y in zip(P,Q)]
    T=P[0]+Q[0];D=C(2*m,m-1);H=F(P[m],D)
    def term(y):return F(Q[0]-dot(y,Q),Q[m])
    def atom(y,L):
        cost=0 if L<3 else H*(dot(y,rows[L])+D*term(y)-B)
        return dot(y,alpha),cost
    def mass(y):
        p=F(T+dot(y,alpha),2*top);r=[p]
        for grid,sgn in [(X,1),(Y,-1)]:
            for x in grid:
                R=price(n,[u for u in grid if u!=x])
                t=R[0]+sgn*dot(R,y)
                if sgn==1:t-=2*p*math.prod(n*n-u*u for u in grid if u!=x)
                r.append(F(t,2*math.prod(x*x-u*u for u in grid if u!=x)))
        return r
    result=[]
    for L in range(len(rows)):
        if L==0:
            y=[0,2]+[0]*(m-2);y[-1]=caps[m-1]
            for i in range(m//2+1,m-1):
                if alpha[i]>0:y[i]=caps[i]
            w=0
        else:
            points=[(*atom(v,L),v) for v in vertices(m,caps,L)]
            # Upper envelope of slopes in w. An active line with cost
            # zero or a crossing bracketing cost zero certifies the optimum.
            w=F(0)
            for _ in range(len(points)+2):
                val=max(v-w*t for v,t,_ in points)
                live=[(t,u) for v,t,u in points if v-w*t==val]
                lo,y=min(live);hi,z=max(live)
                if lo<=0:
                    if lo<0 and w:
                        ck(hi>=0,'intersection')
                        y=[F(hi*i-lo*j,hi-lo) for i,j in zip(y,z)]
                    break
                w=min(w+F(val-v+w*t,lo-t) for v,t,_ in points if t<lo)
            else:raise ValueError('hull')
        result.append(dict(w=w,y=y+[term(y)],mass=mass(y)))
    return dict(m=m,n=n,a=a,weak=weak,rows=rows,profiles=result)
def check(d):
    m,n,a=d['m'],d['n'],d['a']
    X,Y,P,Q,top,cap,B,rows=data(m,n,a,d['weak'])
    ck([[F(i) for i in row] if row else None for row in d['rows']]==rows,'row')
    profiles=d['profiles'];ck(len(profiles)==len(rows),'levels')
    grid=[n]+X+Y
    Ktab=[K(n,u,m) for u in grid]
    signs=[(-1)**((n-u)//2) for u in grid]
    ck(signs==[1]*(m+1)+[-1]*m,'parity')
    pvals=[]
    for L,item in enumerate(profiles):
        w=F(item['w']);ck(0<=w<=1,'discount')
        y=list(map(F,item['y']));pr=list(map(F,item['mass']))
        ck(len(pr)==2*m+1 and min(pr)>=0 and sum(pr)==1,'probability')
        ck(len(y)==m+1 and min(y)>=0,'shell')
        for i in range(m+1):
            col=[v[i] for v in Ktab]
            ck(dot(col,pr)==int(i==0),'near')
            ck(sum(s*c*t for s,c,t in zip(signs,col,pr))==y[i],'far')
        u=max(X+Y)
        ck(4*u<=n and pr[0]**4*C(n,2*m+2)**2>2*n*2**(2*((u*u+n-1)//n)),'bulk')
        if L:
            ck(all(i<=c for i,c in zip(y,cap)) and sum(y[:m//2+1])<=1,'pack')
            if L>=2:ck(y[0]+y[1]+y[m-1]/cap[m-1]<=1,'joint')
            for row in rows[3:L+1]:ck(dot(row,y)<=B,'incidence')
            ck(L>=3 or w==0,'discount')
            # Exact price on all vertices, after discounting Q and paying the terminal cap.
            for z in vertices(m,cap,L):
                raw=P[0]+Q[0]+sum((P[i]-Q[i])*t for i,t in enumerate(z))
                if L>=3:
                    raw-=w*(F(Q[m],rows[L][m])*(dot(rows[L],z)-B)+Q[0]-dot(Q,z))
                ck(raw<=2*top*pr[0],'dual')
        pvals.append(pr[0])
    return pvals

def local():
    # Exact residue envelopes, including collisions and disconnected degrees.
    for m in range(3,24):
        for R in range(m+1):
            eta=F(1) if R<=1 else 1-F(1,m+1-R)
            for j in range(m):
                ck(-((R-m*j)//(m+1))>=eta*j,'touch')
                if R<=1 and j<=1:ck(-((R-m*j-3)//(m+1))>=j+1,'triple')
    # Actual supports, including a residual triple and a penultimate touch on the same mark.
    seen=0
    for m in range(4,7):
        q=m-1;n=4*(m+1)-2
        A=set(range(4));B=set(range(4,4+2*q))
        S=A.intersection({0})|set(sorted(B)[:q-1])
        T=S|set(range(4+2*q,4+2*q+m+1))
        W=[A,B,T]
        ck(all(len(a^b)>=2*m+2 for a,b in itertools.combinations(W,2)),'code')
        total=0
        for mark in itertools.combinations(range(n),q):
            M=set(mark);j=int(len(M&B)==q-1)
            blocked=len(M&A)>=2 or M<=B
            touch=int(len(M&A)==1)
            if j*touch and M<=T:seen+=1
            upper=0 if blocked else (n-q-m*j-3*touch)//(m+1)
            ck(int(M<=T)<=upper,'local')
            total+=upper
        c=(n-q)//(m+1)
        g=c*C(2*q,q)+C(2*q,q-1)*(n-2*q)
        d=c*sum(C(4,t)*C(n-4,q-t) for t in range(2,min(4,q)+1))+4*C(n-4,q-1)
        ck(total==c*C(n,q)-g-d,'aggregate')
    ck(seen==3,'overlap')
    for c in range(15,166,15):
        n=4*c+2
        for r in range(c+1):
            u=n-4*r
            f=u*(c-1)+(4*r-4)*(c-2)
            h=(u-1)*c+4*r*(c-1)
            cap=(4*r*(f//5)+u*(h//5))//6
            ck(15*cap+(6*c+4*n-16+F(1,c))*r<=c*C(n,2),'group')
    print('mark tests and simultaneous contacts passed')

samples=[[3,21334202,[8000]],[4,117422978,[8040,25296]],[5,35808430,[8112,17096]],[6,692769418,[16232,49724,87496]],[7,645254654,[29324,60120,95268]],[8,34107461692558,[3148312,9557532,16366964,24204816]],[3,21335522,[8000]]]
def unique(items):
    ck(len(dict(items))==len(items),'duplicate')
    return dict(items)
def invalid(*args):raise ValueError('numeric format')
def algebra():
    # Independent normalization and Krawtchouk/Hermite coefficient tests.
    for m in range(3,32):
        q=m-1
        for i in range(1,m):
            t=m-i
            H=C(2*i,i)*math.perm(m,i)
            ck(H*fac(m)==fac(2*i)*C(m,i)**2*fac(t),'square')
            W=lambda j: math.perm(m,t-j)*math.perm(m-2*j,t-j)//fac(t-j)
            G=C(2*i,i)*math.perm(q,i)+C(2*i,i-1)*(m+1)*math.perm(q,i-1)
            ck((G-H)*fac(m)==q*fac(2*i)*W(1),'debit')
            for j in range(1,min(i,t)):
                l=m-2*j
                ck(W(j+1)*(i+j+1)*l*(l-1)==W(j)*(t-j)*(i-j),'ratio')
                ck((t-j)*(i-j)<(i+j+1)*(l-1),'monotone')
        # Arbitrary mixed-touch loads via the omitted subset budget.
        for r in range(m+1):
            for used in range(m):
                for h in range(used+1):
                    ck((r-(m+1)*h+used)//(m+1)==-h+int(r+used>=m+1),'floor')
                    if used and r>=2:
                        ck(int(r+used>=m+1)<=F(used,m+1-r),'residue refund')
    print('factorial and mixed-mark identities passed')
def audit(d):
    p=check(d);m,n=d['m'],d['n']
    slack=phase(m=m,n=n,a=d['a'])=='slack'
    end=2 if slack else (8 if d['weak'] else len(p)-1)
    for i,(x,y) in enumerate(zip(p,p[1:]),1):
        if i<=end:
            ck(x>y and (x-y).denominator.bit_length()<=n-1,'floor gap')
        else:ck(x==y,'saturation')
    if not slack and not d['weak']:
        for ell,prof in enumerate(d['profiles'][4:],4):
            ck(F(prof['y'][0])==F(prof['y'][1])==0,'active face')
            if m>=4:
                removed=([2]+list(range(m-2,m//2,-1))+list(range(3,m//2+1)))[:ell-4]
                ck(all(F(prof['y'][i])==0 for i in removed),'inactive shells')
                if ell==len(p)-1:ck(all(F(v)==0 for v in prof['y'][:m-1]),'last face')
    print('d',2*m+2,'n',n,'strict through',end,'last',len(p)-1)
def controls(d):
    count=0
    def neg(obj,why):
        nonlocal count
        try:check(obj)
        except ValueError as exc:
            ck(str(exc)==why,'unexpected '+str(exc));count+=1;return
        raise RuntimeError('accepted '+why)
    for L in range(3,len(d['rows'])):
        x=copy.deepcopy(d);x['rows'][L][-1]+=1;neg(x,'row')
    for L in range(len(d['profiles'])):
        x=copy.deepcopy(d);x['profiles'][L]['mass'][0]=0;neg(x,'probability')
        x=copy.deepcopy(d);x['profiles'][L]['y'][-1]=0;neg(x,'far')
    x=copy.deepcopy(d);x['profiles'][4]['w']=-1;neg(x,'discount')
    x=copy.deepcopy(d);x['n']+=2;neg(x,'residue')
    x=copy.deepcopy(d);x['a'][0]+=4;neg(x,'phase')
    if phase(d['n'],d['m'],d['a'])=='main':
        x=copy.deepcopy(d);x['profiles'][4]['w']=0;neg(x,'dual')
        x=copy.deepcopy(d);x['profiles'][5]=x['profiles'][4];neg(x,'incidence')
        if d['m']>=4:
            x=copy.deepcopy(d);x['rows'][5][2]-=4*C(d['n']-4,d['m']-2);neg(x,'row')
    return count
def main():
    if sys.argv[1:]==['--emit']:
        print(json.dumps([calc(*s) for s in samples]+[calc(*samples[5],True)],default=str,separators=(',',':')));return
    ck(sys.argv[1:] in ([],['--stdin']),'usage')
    data=json.loads(sys.stdin.read() if len(sys.argv)>1 else Path(__file__).with_name('cert.json').read_text(),object_pairs_hook=unique,parse_float=invalid,parse_constant=invalid)
    ck([[x['m'],x['n'],x['a'],x['weak']] for x in data]==[s+[False] for s in samples]+[samples[5]+[True]],'cases')
    local();algebra()
    total=0
    for d in data:
        audit(d);total+=controls(d)
    print('PASS',total,'rejected mutations')
if __name__=='__main__':main()
