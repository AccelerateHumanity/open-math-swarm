from dt import *
import itertools
def body(a,b,h,h2=None):
    h2=h2 or h
    return [(a,0,1),(0,a,1),(-a,0,1),(0,-a,1),(b,b,-1),(-b,b,-1),(-b,-b,-1),(b,-b,-1),(0,0,h),(0,0,-h2)]
if __name__=='__main__':
    for a,b in [(7,5),(3,2),(4,3),(10,7),(17,12)]:
        for h in (3,3.5,4):print(a,b,h,round(d(body(a,b,h),600),5),flush=True)
    s=2**-.5
    # mean-margin variants with apexes different
    for h in (3.2,3.5,3.8):
        for h2 in (3.2,3.5,3.8):print(h,h2,round(d(body(1,s,h,h2),400),5))
