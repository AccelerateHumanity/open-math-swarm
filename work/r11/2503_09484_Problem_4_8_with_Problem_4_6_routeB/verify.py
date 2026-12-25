# Independent brute check: S(16,12,2,1) (n=32) has a connected partition of every type.
# Forward generation: enumerate every connected partition's type directly.
# A connected partition = block S of the centre taking i,j,k,l vertices of the legs, plus an
# arbitrary partition of each remaining leg segment (paths: every integer partition occurs).
from sympy.utilities.iterables import partitions
def parts(n):
    if n==0: return [()]
    return [tuple(sorted(k for k,m in p.items() for _ in range(m))) for p in partitions(n)]
def types(legs):
    out=set(); n=sum(legs)+1
    import itertools
    P={m:parts(m) for m in range(max(legs)+1)}
    merged={}
    def mer(m1,m2):
        if (m1,m2) not in merged: merged[m1,m2]={tuple(sorted(x+y)) for x in P[m1] for y in P[m2]}
        return merged[m1,m2]
    for rest in itertools.product(*[range(l+1) for l in legs]):
        s=n-sum(rest)
        base=mer(rest[0],rest[1])
        for z in P[rest[2]]:
            for w in P[rest[3]]:
                t=(s,)+z+w
                out|={tuple(sorted(x+t)) for x in base}
    return out
for legs in [(6,4,1,1),(6,5,1,1),(16,12,2,1)]:
    n=sum(legs)+1; T=types(legs); A=set(parts(n))
    print(legs,n,len(T),len(A),"all types" if T==A else "missing %d"%len(A-T),flush=True)
