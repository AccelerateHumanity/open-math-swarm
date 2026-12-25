"""Brute-force P(n,k), Q(n,k) from the definitions (n<=8), compare with
(A_n +- (1-t)^(n-1))/2, and count real zeros exactly (Sturm) for n<=20."""
from itertools import permutations
import sympy as sp
t=sp.symbols('t')
def brute(n):
    P=[0]*(n+1);Q=[0]*(n+1)
    for p in permutations(range(n)):
        e=sum(p[i]>i for i in range(n)); s=1; seen=[0]*n
        for i in range(n):
            l=0
            while not seen[i]: seen[i]=1; i=p[i]; l+=1
            if l and l%2==0: s=-s
        (P if s==1 else Q)[e]+=1
    return P,Q
def euler(n):
    a=[1]
    for m in range(2,n+1):
        a=[(k+1)*(a[k] if k<len(a) else 0)+(m-k)*(a[k-1] if k else 0) for k in range(m)]
    return a
def realrooted(c):
    p=sp.Poly(c[::-1],t)
    if p.is_zero: return 'zero polynomial'
    # number of real zeros with multiplicity versus degree
    return sum(m*f.count_roots() for f,m in p.sqf_list()[1])==p.degree()
for n in range(1,21):
    A=euler(n); D=[(-1)**k*sp.binomial(n-1,k) for k in range(n)]
    e=[int((x+y)//2) for x,y in zip(A,D)]; o=[int((x-y)//2) for x,y in zip(A,D)]
    chk=''
    if n<=8:
        P,Q=brute(n); assert P==e+[0] and Q==o+[0],(n,P,Q,e,o); chk='brute ok'
    print(n,realrooted(e),realrooted(o),chk,(e,o) if n<=7 else '')
