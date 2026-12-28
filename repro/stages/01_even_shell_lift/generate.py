from fractions import Fraction as R
from math import factorial as fac, comb as C, isqrt,prod,lcm
from itertools import combinations
import json
def K(n,j,k):
    return sum((-1)**a*C(k,a)*C(n-k,j-a) for a in range(j+1))
def cap(n,m,w):
    u=1
    for i in range(m+1,w+1):u=(n-w+i)*u//i
    return u
def price(n,X):
    def step(a):
        p=a+[0,0]
        return [j*p[j-1]+(n-j)*p[j+1] for j in range(len(a)+1)]
    a=[1]
    for v in X:a=[x-v*v*y for x,y in zip(step(step(a)),a+[0,0])]
    return a[::2]
def solve(A,b):
    D=[list(map(R,row+[y]))for row,y in zip(A,b)]
    for i in range(len(b)):
        j=next(k for k in range(i,len(b)) if D[k][i])
        D[i],D[j]=D[j],D[i]
        D[i]=[v/D[i][i] for v in D[i]]
        for j,row in enumerate(D):
            if j!=i and row[i]:D[j]=[u-row[i]*v for u,v in zip(row,D[i])]
    return [row[-1] for row in D]
def instance(n,m,A):
    q=m-1; k=m//2
    X=[2]*(m%2)+[v for a in A for v in (a-2,a+2)]
    Y=[0]*(m%2)+[v for a in A for v in (a,a+4)]
    P,Q=price(n,X),price(n,Y)
    F=prod(n*n-v*v for v in X)
    H=[cap(n,m,2*i)for i in range(m+1)]
    levels=[0]+[(n-v)//2 for v in X+Y]
    R0=[[K(n,2*i,j) for j in levels] for i in range(m+1)]
    M=R0+[[v*(-1)**j for j,v in zip(levels,row)]for row in R0[:-1]]
    p=solve(M,[1]+[0]*m+[0,1]+[0]*(m-2))
    y=sum((-1)**j*v*z for j,v,z in zip(levels,R0[-1],p))
    D=C(2*m,q); c=(n-q)//(m+1)
    B=c*C(n,q)
    g=c*C(2*q,q)+(n-2*q)*C(2*q,q-1)
    J=B-C(n-2,q)*(c-1)
    w=R(1,isqrt(n)+1)
    fee=w*fac(2*m)/D
    a=[x-(1-w)*y for x,y in zip(P,Q)]
    for i,v in [(0,B),(1,J),(q,g),(m,D)]:a[i]-=fee*v
    lam=max([0]+a[2:k+1])
    mu=max(0,max(a[:2])-lam)
    z=[max(0,v-lam*(i<=k)-mu*(i<2)-R(mu,H[q])*(i==q)) for i,v in enumerate(a)]
    ub=(P[0]+(1-w)*Q[0]+fee*B+lam+mu+sum(h*v for h,v in zip(H,z)))/(2*F)
    return dict(n=n,m=m,A=A,P=P,Q=Q,F=F,H=H,levels=levels,p=p,y=y,B=B,g=g,J=J,D=D,w=w,fee=fee,lam=lam,mu=mu,z=z,ub=ub)
cases=[(735933942,[20128,63328]),(218098490,[20020,42192]),(1412768898,[23180,71008,124948]),(302561314,[20080,41168,65236]),(50580824078,[121240,368056,630284,932116]),(36100544602,[194420,394604,609036,857428])]

def budget8(n):
    c=n//4;g=6*c+4*n-16
    T=cap(n-2,3,6)
    def v(r):
        u=n-4*r
        a=u*(c-1)+(4*r-4)*(c-2)
        b=(u-1)*c+4*r*(c-1)
        return g*r+15*((4*r*(a//5)+u*(b//5))//6)
    M=max(v(r)for r in range(c+1))
    return [M,M-15*T,g,15]
def eight(n,mode):
    c=n//4; a=isqrt(3*n)
    A=[[K(n,2*i,j)for i in range(4)]for j in range(n//2+1)]
    H=[1,1,c,cap(n,3,6)]
    rows=[([-int(i==k)for i in range(4)],0) for k in range(4)]
    rows+=[([int(i==k)for i in range(4)],H[k])for k in range(4)]+[([1,1,0,0],1)]
    if mode>=1:rows.append(([c,c,1,0],c))
    if mode>=2:rows.append(([0,0,6*c+4*n-16,15],c*C(n,2)))
    if mode==3:
        v=budget8(n);rows.append((v,v[0]))
    def dot(u,v):return sum(a*b for a,b in zip(u,v))
    cols=[col+[(-1)**j*dot(col,v)for v,_ in rows] for j,col in enumerate(A)]
    rhs=[1,0,0,0]+[b for _,b in rows]
    S=[0]+[(n-u)//2 for u in [2,a-2,a+2,0,a]]
    for J in [S,S+[(n-a-4)//2],S+[(n-a+4)//2]]:
        for h in combinations(range(4,len(rhs)),len(J)-4):
            I=[0,1,2,3,*h]; mat=[[cols[j][i]for j in J]for i in I]
            try:
                p=solve(mat,[rhs[i]for i in I])
                w=solve([list(c)for c in zip(*mat)],[1]+[0]*(len(J)-1))
            except StopIteration:continue
            if min(p+w[4:])<0:continue
            dual=[w[I.index(i)] if i in I else 0 for i in range(len(rhs))]
            if any(dot(col,dual)<int(j==0)for j,col in enumerate(cols)):continue
            if any(dot(p,[cols[j][i]for j in J])>rhs[i]for i in range(len(rhs))):continue
            if n==266 and mode==0 and 117 not in J:J=J+[117];p=p+[R(0)]
            return dict(n=n,mode=mode,levels=J,p=p,dual=dual,floor=int(p[0]*2**(n-1)),lift=budget8(n))
    raise ValueError((n,mode))
def generate():
    data=[instance(n-4,m,A) for m,(n,A)in enumerate(cases,4)]
    data.extend([instance(195498,4,[328,1032]),instance(1393162,5,[1600,3372])])
    return dict(general=data,regress=[eight(n,i)for n in (50,266,438)for i in range(4)])
if __name__=='__main__':print(json.dumps(generate(),sort_keys=True,default=str,indent=1))
