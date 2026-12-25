"""Counterexamples to Conjecture 1.10 of arXiv:2503.09121.
check(A,B,S): S = set of deleted sums; R = {(a,b): a+b in S}.
Returns (max degree of R on B, |A +_R B|), computed from the definition."""
from itertools import combinations
def check(A,B,S):
    A,B,S=set(A),set(B),set(S)
    R={(a,b) for a in A for b in B if a+b in S}
    deg=max(sum((a,b) in R for a in A) for b in B)
    return deg,len({a+b for a in A for b in B if (a,b) not in R})
def build(D,x,d,De):
    K=set(range(x,x+De-1))
    A=(set(range(d))-K)|{d+t for t in D}
    B=set(range(d+1))
    S=set(range(De))|{2*d+t for t in D}|{s for s in range(3*d) if s%d in K}
    S&={a+b for a in A for b in B}
    return A,B,S
def general(De):
    g=max(De-1,1); D=[g*(2**i-1) for i in range(De)]
    y=D[-1]; x=y+2*De; d=x+y+2*De
    return build(D,x,d,De)
if __name__=="__main__":
    for De in range(1,10):
        A,B,S=general(De); deg,s=check(A,B,S)
        print("Delta",De,"n",len(A),len(B),"deg",deg,"size",s,"m+n-3Delta",len(A)+len(B)-3*De,"conj",len(A)+len(B)-1-5*De//2)
        assert deg<=De and len(A)==len(B) and s==len(A)+len(B)-3*De
    for De in (3,4):
        found=False
        for d in range(2*De,40):
            for D in combinations(range(d),De):
                for x in range(d-De+2):
                    if any(x<=t<x+De-1 for t in D): continue
                    A,B,S=build(D,x,d,De)
                    if any(sum((s-b) in A for s in S)>De for b in B): continue
                    deg,s=check(A,B,S)
                    if deg<=De and len(A)>=len(B) and s<len(A)+len(B)-1-5*De//2:
                        print("small",De,"d",d,"D",D,"x",x,"A",sorted(A),"S",sorted(S),"size",s); found=True;break
                if found:break
            if found:break
