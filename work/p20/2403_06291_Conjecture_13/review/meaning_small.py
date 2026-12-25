# Independent of the proof: computes tau_s(s+2,b) from the definition, in cases small enough to
# enumerate, and compares with Conjecture 13. For fixed lists on K_p and the (s+2)-side, a k-assignment
# is bad iff every proper colouring's colour set contains some list of the b-side; so the least bad b is
# a minimum hitting number: least number of k-sets such that each colour set S contains one of them.
# |S| <= p+s+2; for k = p+s+2 the k-set must equal S, so least b = number of distinct S if all have size k.
from itertools import combinations, product
from math import comb
def least_bad(p,s,k,N):
    best=None
    subs=[frozenset(c) for c in combinations(range(N),k)]
    first=frozenset(range(k))
    a=s+2
    from itertools import combinations_with_replacement as cwr
    for X in cwr(subs,a):
        if first not in X: continue     # relabel colours so one X-list is {0..k-1}
        for W in cwr(subs,p):
            Ss={(frozenset(),frozenset())}
            for w in W: Ss={(P|{c},P|{c}) for P,_ in Ss for c in w if c not in P}
            for x in X: Ss={(P,T|{c}) for P,T in Ss for c in x if c not in P}
            U={T for _,T in Ss}
            if any(len(T)<k for T in U): continue   # extends for every b
            if best is None or len(U)<best: best=len(U)
    return best
for p,s,N in [(0,0,4),(0,1,9),(1,0,9)]:  # N = total size of all lists off the b-side
    k=p+s+2
    print("p",p,"s",s,"colours",N,"least bad b",least_bad(p,s,k,N),"conjecture threshold",comb(k,p+1)*k**(s+1))
