import sys
from math import comb
sys.setrecursionlimit(10000)
import sympy
def mul(a,b):
    # big-int kronecker, signed-safe by offset not needed if final nonneg; use shifts
    B=max(8,(max(map(abs,a)).bit_length()+max(map(abs,b)).bit_length()+20))
    def ev(p):
        r=0
        for c in reversed(p): r=(r<<B)+c
        return r
    def ev(p):
        pos=b''.join((c if c>0 else 0).to_bytes((B+7)//8,'little') for c in p)
        neg=b''.join((-c if c<0 else 0).to_bytes((B+7)//8,'little') for c in p)
        return int.from_bytes(pos,'little')-int.from_bytes(neg,'little')
    k=(B+7)//8; v=ev(a)*ev(b); n=len(a)+len(b)-1
    # add offset
    off=int.from_bytes((b'\0'*(k-1)+b'\x40')*n,'little'); v+=off
    bs=v.to_bytes(k*n+1,'little'); h=0x40<<(8*(k-1))
    return [int.from_bytes(bs[i*k:(i+1)*k],'little')-h for i in range(n)]
def lc(a): return [i for i in range(1,len(a)-1) if a[i]*a[i]<a[i-1]*a[i+1]]
x=sympy.symbols('x')
from functools import lru_cache
@lru_cache(None)
def cyc(d): return [int(c) for c in reversed(sympy.Poly(sympy.cyclotomic_poly(d,x),x).all_coeffs())]
cur=[1]; bad=[]
N=int(sys.argv[1])
for n in range(1,N+1):
    for d in range(2,2*n+1,2):
        if (2*n)//d!=(2*n-2)//d: cur=mul(cur,cyc(d))
    b=lc(cur)
    if b or min(cur)<=0: print(n,len(cur),"viol",b[:10],min(cur),flush=True)
print("done",N)
