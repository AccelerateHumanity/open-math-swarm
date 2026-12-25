"""Verify counterexamples to Conjecture 4.4 of arXiv:2507.15006 straight from the definitions."""
from itertools import combinations
def invariants(L, N):
    """L: set of elements of the semigroup in [0,N); everything >= N is in L. Brute force."""
    inL=lambda x: x>=N or x in L
    B=4*N
    E=[x for x in range(B) if inL(x)]; ES=set(E)
    assert 0 in L and all(inL(a+b) for a in E for b in E if a+b<B)
    gaps=[x for x in range(N) if x not in L]; F=max(gaps); g=len(gaps)
    pf=[x for x in gaps if all(inL(x+s) for s in E if s)]
    m=min(x for x in E if x)
    # every x>F+m equals m+(x-m) with x-m>F, so minimal generators are <=F+m
    mingen=[x for x in E if x and x<=F+m and not any(a and x-a and (x-a) in ES for a in E if a<=x)]
    return dict(g=g,F=F,m=m,t=len(pf),leaf=all(x<=F for x in mingen),mingen=mingen,pf=pf)
def family(D,h):
    """D subset of [1,h] with [1,h] in D u (D+D); m=2h+2"""
    m=2*h+2
    return {0,m}|{m+d for d in D}|{m+j for j in range(h+1,2*h+1)}, 2*m
def bound(g):
    q,r=divmod(g,4); return {0:2*q-1,1:2*q-1,2:2*q,3:2*q+1}[r]
def isbasis(D,h): 
    s=set(D)|{a+b for a in D for b in D}; return all(x in s for x in range(1,h+1))
if __name__=="__main__":
    L,N=family((1,3,5,6),12); r=invariants(L,N); print(r,"bound",bound(r["g"]))
    # family: formulas g=3h-k+2, t=2h-2k+1, over all bases with small h
    c=0
    for h in range(2,13):
        for k in range(1,h+1):
            for D in combinations(range(1,h+1),k):
                if isbasis(D,h):
                    r=invariants(*family(D,h)); c+=1
                    assert r["leaf"] and r["g"]==3*h-k+2 and r["t"]==2*h-2*k+1,(D,h,r)
    print("family formulas checked on",c,"cases")
    # explicit bases {1..a-1} u {a,2a,..,ba}, h=ab+a-1
    for a in range(2,9):
        b=a; h=a*b+a-1; D=list(range(1,a))+[a*i for i in range(1,b+1)]
        r=invariants(*family(D,h)); print(a,"g",r["g"],"t",r["t"],"leaf",r["leaf"],"bound",bound(r["g"]))
