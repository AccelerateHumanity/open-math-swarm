# Ansatz: 5-cycle a, R_c a, b, R_c b, -c with (a+b).c = t/2.
# a.c = alpha t exists iff 1-alpha^2 in G (G = values of c^perp), G-membership via Hilbert symbols.
import sys
from sympy import factorint
from math import gcd

def sqfree_part(n):
    f=factorint(n); r=1
    for p,e in f.items():
        if e%2: r*=p
    return r

def inT(t):
    if t%4!=2: return False
    s=sqfree_part(t)
    return any(p%3==2 for p in factorint(s) if p!=2)

def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1

def val(a,p):
    k=0
    while a%p==0: a//=p; k+=1
    return k,a

def hilb(a,b,p):
    # a,b nonzero integers
    al,u=val(a,p); be,v=val(b,p)
    if p==2:
        eps=lambda x: ((x-1)//2)%2
        om=lambda x: ((x*x-1)//8)%2
        e=eps(u)*eps(v)+al*om(v)+be*om(u)
        return -1 if e%2 else 1
    s=1
    if (al*be)%2 and p%4==3: s=-s
    if be%2: s*=leg(u,p)
    if al%2: s*=leg(v,p)
    return s

def inG(m,t,tf):
    # m positive integer; is m represented by c^perp, i.e. (-t,-m)_p == (-1,-1)_p for all p
    primes=set(tf)|set(factorint(m))|{2}
    for p in primes:
        want=-1 if p==2 else 1
        if hilb(-t,-m,p)!=want: return False
    return True

def find(t,H):
    tf=factorint(t)
    if inG(3,t,tf): return (1,1)
    for s in range(1,H):
        for r in range(-(s//2),s):
            if 2*r<=-s: continue
            if gcd(r,s)!=1: continue
            A=s*s-r*r; B=(s+2*r)*(3*s-2*r)
            if A<=0 or B<=0: continue
            if inG(A,t,tf) and inG(B,t,tf): return (r,s)
    return None

if __name__=="__main__":
    lo,hi,H=map(int,sys.argv[1:4])
    worst=0
    for t in range(lo,hi):
        if not inT(t): continue
        res=find(t,H)
        if res is None: print("FAIL",t,flush=True)
        else:
            if res[1]>worst: worst=res[1]; print(t,res,flush=True)
    print("done worst",worst)
