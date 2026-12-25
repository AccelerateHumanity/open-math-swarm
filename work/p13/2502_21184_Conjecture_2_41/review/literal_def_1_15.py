"""What if Definition 1.15 is read literally: a<=b iff Inv(a) subset Inv(b), Inv(a)={(i<j): a_i<a_j}."""
from itertools import permutations, combinations
inv=lambda a:frozenset((i,j) for i,j in combinations(range(len(a)),2) if a[i]<a[j])
def run(lam,ok):
    D=sorted((d for d in set(permutations(lam)) if ok(d)),reverse=True)
    I=[inv(d) for d in D]; n=len(D); c=lambda i,j:I[i]<=I[j] or I[j]<=I[i]
    print(lam,"covers",[(''.join(map(str,D[i])),''.join(map(str,D[j]))) for i in range(n) for j in range(n) if I[i]<I[j] and not any(I[i]<I[k]<I[j] for k in range(n))])
    C=[frozenset(s) for r in range(n+1) for s in combinations(range(n),r) if all(c(i,j) for i,j in combinations(s,2))]
    M=[x for x in C if not any(x<y for y in C)]
    fc=lambda F:{frozenset(s) for r in range(len(F)+1) for s in combinations(sorted(F),r)}
    def sh(o):
        for j in range(1,len(o)):
            J=fc(o[j])&set().union(*(fc(f) for f in o[:j]))
            if any(len(G)!=len(o[j])-1 for G in J if not any(G<H for H in J)): return False
        return True
    print("  maximal chains",[sorted(x) for x in M],"shellable:",any(sh(o) for o in permutations(M)))
run((3,3,2,1,1),lambda d:d[1]>=d[2]>=d[3])
run((3,2,2,1),lambda d:d[0]>=d[1])
