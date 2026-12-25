"""Exact test of one step of arXiv:2409.01981v2, proof of Lemma 4.3 (pp. 15-16):
R = v * sum_s Q^[s],  R_Q = sum_s sum_{sigma in Phi(ge)} v_sigma Q^[s](sigma) L_sigma(x restricted to vars of Q^[s]).
(A) paper: R and R_Q have equal values on Phi(ge).
(B) paper: (4.9) tau = (g(n-1), l) in Aut(R_Q); necessary: R_Q(sigma) = R_Q(sigma tau) on Phi(ge).
For h on the lattice, L_sigma(x_Q)(h)=1 if sigma=h on vars, else 0. Integers only."""
from itertools import permutations, product
from math import factorial
def run(g):
    n=len(g); L=[i for i in range(n) if g[i]==g[n-1]]; p=g[n-1]; q=g[p]; O=[u for u in range(n) if u not in L]
    def dep(k,v):
        d=0
        while k[v]!=v: v=k[v]; d+=1
        return d
    d=[dep(g,v) for v in range(n)]
    assert n-1 not in g and d[n-1]%2==0 and d[n-1]>=2 and all(v not in g for v in L)
    ge=[g[g[v]] if v in L else g[v] for v in range(n)]
    def e(k,v):
        s=(-1)**dep(k,v); r=[0]*(n+1); r[k[v]]+=s; r[v]-=s; return r   # linear form, last slot = constant
    comb=lambda a,x,b,y,c=0:[a*i+b*j for i,j in zip(x[:-1],y[:-1])]+[c]
    ev=lambda r,s:sum(r[i]*s[i] for i in range(n))+r[n]
    E=[e(g,v) for v in range(n)]; Et=[e(ge,v) for v in range(n)]
    Phi=[s for s in permutations(range(n)) if sorted(ev(r,s) for r in Et)==list(range(n))]
    fac=[(comb(1,E[v],-1,E[u]),comb(2,E[u],-1,E[p])) for v in L for u in O]
    fac+=[(comb(1,E[v],0,E[v],i),comb(0,E[v],-1,E[p],-2*i)) for v in L for i in range(1,n)]
    sg=(-1)**(len(L)*(len(L)-1)//2+len(L)*len(O)+len(L)*(n-1))
    def common(s):
        r=sg; w=[ev(x,s) for x in E]
        for i in range(n):
            for j in range(i+1,n): r*=s[j]-s[i]
        for S in (O,L):
            for i in S:
                for j in S:
                    if i<j: r*=w[j]-w[i]
        for v in O:
            for i in range(1,n): r*=w[v]+i
        return r
    def P(K,s):   # polynomial certificate, using the paper's split order (4.1)
        w=[ev(x,s) for x in K]; r=1
        for i in range(n):
            for j in range(i+1,n): r*=s[j]-s[i]
        for S in (O,L):
            for i in S:
                for j in S:
                    if i<j: r*=w[j]-w[i]
        for v in L:
            for u in O: r*=w[v]-w[u]
        for v in range(n):
            for i in range(1,n): r*=w[v]+i
        return r
    V={s:common(s) for s in Phi}; R=dict.fromkeys(Phi,0); RQ=dict.fromkeys(Phi,0)
    for ch in product((0,1),repeat=len(fac)):
        if all(ch): continue                       # all boxed = the P_g summand
        forms=[f[0] if c else f[1] for f,c in zip(fac,ch)]
        vs=[i for i in range(n) if any(r[i] for r in forms)]
        cls={}; val={}
        for s in Phi:
            r=V[s]
            for x in forms:
                r*=ev(x,s)
                if not r: break
            val[s]=r; k=tuple(s[i] for i in vs); cls[k]=cls.get(k,0)+r
        for s in Phi: R[s]+=val[s]; RQ[s]+=cls[tuple(s[i] for i in vs)]
    # sanity: (4.6)  P_ge = (-1)^m P_g + R   on Phi(ge)
    assert all(P(Et,s)==sg*P(E,s)+R[s] for s in Phi)
    A=[s for s in Phi if R[s]!=RQ[s]]
    B=0
    for l in L:
        for s in Phi:
            t=list(s); t[p],t[l]=t[l],t[p]; B+= RQ[s]!=RQ[tuple(t)]
    print("g=",g,"ge=",ge,"|Phi(ge)|=",len(Phi),"(A) fails at",len(A),"points; (B) fails at",B,"(point,l) pairs")
    if A: print("   sigma=",A[0],"R=",R[A[0]],"R_Q=",RQ[A[0]])
for g in ([0,0,0,1],[0,0,1,1],[0,0,0,0,1],[0,0,0,2,1],[0,0,1,2,1]):
    try: run(g)
    except AssertionError as x: print(g,"skipped/assert",x)
