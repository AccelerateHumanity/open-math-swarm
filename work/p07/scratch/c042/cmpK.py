import sys
from fractions import Fraction as F
def K(f,d):
    r=(d-1)%(2*f)+1; h=(d-r)//(2*f)
    def pw(lst,tail):
        return lst[h] if h<len(lst) else tail(h)
    if f==3:
        return {1:lambda:pw([4,5,8],lambda h:7*h+13),2:lambda:pw([4,5],lambda h:6*h+13),
                3:lambda:pw([4,19,36,81],lambda h:10*h+19),4:lambda:pw([4],lambda h:9*h+14),
                5:lambda:pw([9,26],lambda h:F(21,2)*h*h+F(27,2)*h),6:lambda:3*h+5}[r]()
    if f==4:
        return {1:lambda:pw([5,6,10],lambda h:9*h+15),2:lambda:pw([5,6],lambda h:8*h+15),
                3:lambda:pw([5,6,43],lambda h:5*h+16),4:lambda:pw([5,12,116,112,193],lambda h:32*h+40),
                5:lambda:pw([5,13],lambda h:11*h+15),
                6:lambda:pw([5,14,20,51],lambda h:F(25,4)*h*h-7 if h%2==0 else F(25,4)*h*h-F(29,4)),
                7:lambda:pw([11],lambda h:4*h+9),8:lambda:4*h+6}[r]()
    if f==2:
        return {1:lambda:pw([3,4,6],lambda h:5*h+11),2:lambda:pw([2,5,7],lambda h:5*h+11),3:lambda:2*h+5,4:lambda:2*h+6}[r]()
for fn in sys.argv[1:]:
    for l in open(fn):
        r=l.split()
        if len(r)<4 or r[2]=='FAIL': continue
        f,d,k,p=map(int,r[:4])
        if f in (2,3,4) and K(f,d)!=k: print('MISMATCH f=%d d=%d k=%d formula=%s'%(f,d,k,K(f,d)))
