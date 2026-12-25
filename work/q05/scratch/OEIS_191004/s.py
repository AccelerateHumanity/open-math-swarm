from sympy import jacobi_symbol, primerange, isprime, primefactors
N=200000
import sys
ps=list(primerange(2,N))
pset=set(ps)
def a(n):
    c=0
    for q in ps:
        if 2*q>n: break
        p = n-2*q if n%2 else n-q
        if p in pset and p!=2:
            if n%2: c+= jacobi_symbol(q,n)==1
            else: c+= jacobi_symbol((q+1)//2,n+1)==1
            if c: return c
    return c
bad=[n for n in range(6,N) if a(n)==0]
print("c1 bad",bad)
def c2(m):
    pf=primefactors(m)
    for q in ps:
        if 2*q>m: break
        if (m-2*q) in pset and all(jacobi_symbol(q,r)==1 for r in pf): return True
    return False
print("c2 bad",[m for m in range(65,N,2) if not c2(m) and m not in (105,247,255,1105)])
def c3(m):
    pf=primefactors(m+1)
    for q in ps:
        if 2*q>m: break
        if (m-q) in pset and all(jacobi_symbol((q+1)//2,r)==1 for r in pf): return True
    return False
print("c3 bad",[m for m in range(10,N,2) if not c3(m) and m not in (32,152)])
