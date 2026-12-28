"""Additional exact search for failures of the distance-eight formula."""
import phase
from math import isqrt
def run():
    count=0;bad=[];shifts=0
    for n in range(200,2001,2):
        x=isqrt(3*n-8)
        exceptional=n%20==16 and x%4==0 and x*x==3*n-8
        try:phase.verify(phase.make(n))
        except ValueError as e:
            if not exceptional or e.args[0]!=('terminal',2):raise
            bad.append(n);continue
        phase.ck(not exceptional,'missing exception')
        count+=1;shifts+=n+1
    print(count,'exact matches',shifts,'shifts, expected exceptions',bad)
if __name__=='__main__':run()
