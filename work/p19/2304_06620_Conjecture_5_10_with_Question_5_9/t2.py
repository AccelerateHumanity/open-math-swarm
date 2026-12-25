from sat4 import *
# cyclic, bad pair with a+b in B, t missing
import sys
def go(M,a,b,core=True):
    h=A(a)+A(b)+B(a+b)+[((M//2,),0)]
    return run(f'a={a} b={b}',0,0,[M],h,[(a-b,)],core)
go(12,1,2);go(12,1,4)
go(20,1,2); go(20,1,3); go(28,1,2); go(28,1,3); go(28,1,6)
