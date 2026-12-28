from hunt import *
def J(n,t):
 a=1
 for j in range(4,t+1):a=a*(n-t+j)//j
 return a
def H(n,r):
 u=n-4*r;c=(n-2)//4
 f=u*((n-5)//4)+(4*r-4)*((n-8)//4)
 g=(u-1)*c+4*r*((n-5)//4)
 return (4*r*(f//5)+u*(g//5))//6
def facets(n):
 out=[]
 for even in (0,1):
    if even:
        c=n//4
        yield (0,2,4,6),(c,c,1,0),c
        for r in range(c):
            for s in range(r+1,c+1):
                a=H(n,r)-H(n,s);b=s-r;z=r*a+b*H(n,r)
                if all(i*a+b*H(n,i)<=z for i in range(c+1)):yield (0,2,4,6),(z,z-b*J(n-2,6),a,b),z
    else:
        yield (1,3,5),(1,1,0),1
        yield (1,3,5),(J(n,5),J(n,5)-J(n-3,5),1),J(n,5)
def comb(n,k):return 0 if k<0 else C(n,k)
def shift(n,i,l,t):
 return F(comb(i,(i+l-t)//2)*comb(n-i,(l-i+t)//2),C(n,l)) if (i+l-t)%2==0 else 0
def rows(n):
 I=[0]+list(range(8,n+1,2))
 for j in range(1,n//2+1):yield [K(n,i,j) for i in I]
 for j in range(1,len(I)):yield [int(i==j) for i in range(len(I))]
 for l in range(n+1):
    for T,A,b in facets(n):
        if (l-T[0])%2==0:yield [b*(i==0)-sum(a*shift(n,i,l,t)for a,t in zip(A,T))for i in I]
