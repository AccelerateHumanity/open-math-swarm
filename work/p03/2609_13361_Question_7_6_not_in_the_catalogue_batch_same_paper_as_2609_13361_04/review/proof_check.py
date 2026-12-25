"""Independent recheck (PROOF review), Question 7.6 of arXiv:2609.13361.
A: the example, with U_{1,6} given only by its independent sets.
B: facts decided by the kernel in the Lean file (leaves, C_inj, collision).
C: corank g <= 4: elements of a cosimple binary matroid are nonzero vectors v in F_2^g
   (v_i = 1 iff the element is in C_i); cycles are the sets {v : a.v = 1}."""
from itertools import combinations, chain
def pw(X): X=list(X); return chain.from_iterable(combinations(X,r) for r in range(len(X)+1))
E=range(6); indep=lambda X: len(X)<=1
circ=[frozenset(X) for X in pw(E) if not indep(X) and all(indep(set(X)-{x}) for x in X)]
rank=max(len(X) for X in pw(E) if indep(X))
C=[frozenset(c) for c in ((0,1),(0,2),(0,3),(1,4),(1,5))]
def uu(S): return frozenset(e for e in E if sum(e in C[i] for i in S)==1)
assert len(circ)==15 and rank==1 and len(E)-rank==len(C)==len(set(C))==5 and all(c in circ for c in C)
assert all(any({x,y}<=c for c in circ) for x,y in combinations(E,2))
T={S:uu(S) for S in pw(range(5))}
assert all(not indep(T[S]) and len(T[S])>=2 for S in T if S)
inv={}
for S,v in T.items(): inv.setdefault(v,[]).append(S)
print("A,B ok; collisions:",[(sorted(v),s) for v,s in inv.items() if len(s)>1])
print("circuits hit twice:",[sorted(v) for v,s in inv.items() if len(s)>1 and v in circ])
def run(g):
    vec=range(1,2**g); tot=con=col=0
    dot=[[bin(a&v).count("1")%2 for v in range(2**g)] for a in range(2**g)]
    one=[[bin(a&v).count("1")==1 for v in range(2**g)] for a in range(2**g)]
    for m in range(1,2**len(vec)):
        X=[v for v in vec if m>>(v-1)&1]
        cyc=[sum(1<<v for v in X if dot[a][v]) for a in range(1,2**g)]
        if not all(cyc): continue                      # X must span F_2^g: corank is g
        mn=[c for c in cyc if not any(d!=c and d&c==d for d in cyc)]
        if any(cyc[(1<<i)-1] not in mn for i in range(g)): continue
        U=[sum(1<<v for v in X if one[a][v]) for a in range(1,2**g)]
        if any(not any(c&u==c for c in mn) for u in U): continue
        tot+=1
        k=sum(1<<v for v in X)
        if all(any(c>>x&1 and c>>y&1 for c in mn) for x,y in combinations(X,2)): con+=1
        col+=len(set(U+[0]))<2**g
    print("corank",g,"systems",tot,"connected",con,"with collision (connected or not)",col)
for g in range(1,5): run(g)
