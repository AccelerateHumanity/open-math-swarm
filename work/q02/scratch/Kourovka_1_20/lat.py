# subgroup lattices of C_{p^2}xC_p (twist 0) and M_{p^3} (twist 1), <x^p2=y^p=1, y^-1 x y=x^(1+p)>
import itertools
def data(p,t):
    q=p*p
    els=[(a,b) for a in range(q) for b in range(p)]  # x^a y^b
    # y^b x^a = x^(a*(1+tp)^(-b)) y^b
    u=pow(1+t*p,-1,q)
    mul=lambda g,h:((g[0]+h[0]*pow(u,g[1],q))%q,(g[1]+h[1])%p)
    def gen(S):
        S=set(S)|{(0,0)}
        while True:
            N={mul(a,b) for a in S for b in S}|S
            if N==S:return frozenset(S)
            S=N
    cyc={gen([g]) for g in els}
    subs=set(cyc)
    subs|={gen(a|b) for a in cyc for b in cyc}
    subs=list(subs)
    inv={g:next(h for h in els if mul(g,h)==(0,0)) for g in els}
    nor=lambda H:all(mul(mul(g,h),inv[g]) in H for g in els for h in H)
    cnt=lambda k:[H for H in subs if len(H)==k]
    phi=frozenset.intersection(*cnt(q)); 
    A=[H for H in cnt(p) if H!=phi]; Om=[M for M in cnt(q) if all(a<M for a in A)]
    rest=[M for M in cnt(q) if M not in Om]
    ok=len(phi)==p and len(A)==p and len(Om)==1 and len(rest)==p and phi<Om[0] and all(phi<M and not any(a<M for a in A) for M in rest)
    return len(subs),ok,[nor(a) for a in A].count(True),all(nor(H) for H in subs if H not in A)
for p in (3,5,7):
    print(p,data(p,0),data(p,1))
