from math import comb as C
from fractions import Fraction as F
def K(n,j,k):
 return sum((-1)**i*C(j,i)*C(n-j,k-i) for i in range(k+1))
def eig(n,d,p,j):
 return sum((-1)**(j-i)*C(j,i)*C(d-i,p-i)*C(n-d-j+i,d-p-j+i) for i in range(j+1)if i<=p and j-i<=d-p)
