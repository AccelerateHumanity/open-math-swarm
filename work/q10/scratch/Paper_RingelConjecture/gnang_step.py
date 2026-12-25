"""Test one step of arXiv:2202.03178v3, proof of Lemma 25 (pp. 26-27).
Claim tested: on Phi(g),  sum_s v*Q^[s]  has the same values as
   sum_s sum_{sigma in Phi(g)} v_sigma Q^[s](sigma) L_sigma(x restricted to the variables of Q^[s]).
On a lattice point h, L_sigma(x_Q)(h) = 1 if sigma=h on those variables, else 0.
Summands s = choices, in each factor (b_k + c*a), of b_k or c*a, not all b_k."""
from itertools import permutations, product
def run(f):
    n=len(f); p=f[n-1]; F=[i for i in range(n) if f[i]==p]; q=f[p]
    assert all(f[i]<i for i in range(1,n)) and F==list(range(p+1,n)) and p>0
    g=[f[f[i]] if i in F else f[i] for i in range(n)]
    Phi=[s for s in permutations(range(n)) if len({abs(s[g[i]]-s[i]) for i in range(n)})==n]
    fac=[]  # (linear form b as dict, coefficient of a)
    def lin(*t):
        d={}
        for i,c in t: d[i]=d.get(i,0)+c
        return {i:c for i,c in d.items() if c}
    for v in F:
        for u in range(p+1):
            for e in (1,-1): fac.append((lin((p,1),(v,-1),(f[u],e),(u,-e)),1))
        for u in range(p+1,v): fac.append((lin((p,2),(v,-1),(u,-1)),2))
    a=lin((q,1),(p,-1))
    ev=lambda d,s:sum(c*s[i] for i,c in d.items())
    def vv(s):
        r=1
        for i in range(n):
            for j in range(i+1,n): r*=s[j]-s[i]
        for u in range(p+1):
            for v in range(u+1,p+1): r*=(s[f[v]]-s[v])**2-(s[f[u]]-s[u])**2
        for v in F:
            for u in range(p+1,v): r*=s[u]-s[v]
        return r
    def P(k,s):
        r=1
        for i in range(n):
            for j in range(i+1,n): r*=(s[j]-s[i])*((s[k[j]]-s[j])**2-(s[k[i]]-s[i])**2)
        return r
    V={s:vv(s) for s in Phi}
    true={s:0 for s in Phi}; red={s:0 for s in Phi}
    for ch in product((0,1),repeat=len(fac)):
        if not any(ch): continue
        vs=set()
        for (b,c),t in zip(fac,ch): vs|=set(a if t else b)
        vs=sorted(vs); cls={}; val={}
        for s in Phi:
            r=V[s]
            for (b,c),t in zip(fac,ch): r*= c*ev(a,s) if t else ev(b,s)
            val[s]=r; k=tuple(s[i] for i in vs); cls[k]=cls.get(k,0)+r
        for s in Phi:
            true[s]+=val[s]; red[s]+=cls[tuple(s[i] for i in vs)]
    # sanity: v*Q must equal P_g - P_f exactly
    assert all(true[s]==P(g,s)-P(f,s) for s in Phi)
    bad=[s for s in Phi if true[s]!=red[s]]
    print("f=",f,"g=",g,"|Phi|=",len(Phi),"points where the two differ:",len(bad))
    if bad: print("   example sigma",bad[0],"true",true[bad[0]],"reduced",red[bad[0]])
run([0,0,1,2]); run([0,0,0,1]); run([0,0,1,2,3]); run([0,0,0,1,1]); run([0,0,0,0,2])
