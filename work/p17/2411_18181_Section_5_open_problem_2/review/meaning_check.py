# Checks of the relation definitions used in Swarm.Statement (small cases, by brute force).
from itertools import product, permutations
B=lambda a,b,c:(a<b<c)or(a>b>c)
C=lambda a,b,c:(a<b<c)or(b<c<a)or(c<a<b)
S=lambda a,b,c,d:(B(a,b,c)or B(a,d,c))and(B(b,a,d)or B(b,c,d))      # Lean sepRel
Sl=lambda a,b,c,d:B(a,b,c)or(B(a,d,c)and B(b,a,d))or B(b,c,d)        # reading without the brackets (the PDF does print them)
n=7
for a,b,c,d in product(range(n),repeat=4):
    if len({a,b,c,d})<4: usual=False
    else: usual=(min(a,c)<b<max(a,c))!=(min(a,c)<d<max(a,c))
    assert S(a,b,c,d)==usual
    # separation from cycle: b, d lie on different arcs of the circle cut at a, c
    assert S(a,b,c,d)==((C(a,b,c)and C(c,d,a))or(C(a,d,c)and C(c,b,a)))
for a,b,c in product(range(n),repeat=3): assert Sl(a,b,c,c)==B(a,b,c)
# order patterns of 5 points preserved by each relation: expected 1,2,5,10 permutations
def stab(R,k):
    P=list(product(range(5),repeat=k))
    return sum(all(R(*t)==R(*[g[i] for i in t]) for t in P) for g in permutations(range(5)))
print("stabilisers on 5 points  <,B,C,S,S_literal:",stab(lambda a,b:a<b,2),stab(B,3),stab(C,3),stab(S,4),stab(Sl,4))
# equality is definable from |x-y|=1 without using equality: x=y iff same neighbours
assert all((x==y)==({x-1,x+1}=={y-1,y+1}) for x in range(-20,20) for y in range(-20,20))
print("all checks passed")
