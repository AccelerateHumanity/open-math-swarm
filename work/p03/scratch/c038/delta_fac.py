import sys
from sympy import factorint, isprime, primerange
from sympy.ntheory import ecm
def seqs(k):
    # u+v sqrt3 = (2+sqrt3)^k ; rho+sigma sqrt3=(1+sqrt3)(2+sqrt3)^((k-1)/2)
    u,v=1,0
    for _ in range(k): u,v=2*u+3*v,u+2*v
    r,s=1,1
    for _ in range((k-1)//2): r,s=2*r+3*s,r+2*s
    return u//2,r,s
done={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,79,89,97,101,103,107,109,137,139}
for p in primerange(3,200):
    if p in done: continue
    t,r,s=seqs(p)
    out=[]
    for x in (t,r,s):
        f=factorint(x, limit=10**7, use_ecm=True, verbose=False) if False else None
        out.append(x)
    print(p, [len(str(x)) for x in (t,r,s)], flush=True)
