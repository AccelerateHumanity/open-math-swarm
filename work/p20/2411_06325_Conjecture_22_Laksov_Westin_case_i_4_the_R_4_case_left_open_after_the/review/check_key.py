# Sanity check of the key lemma over F_2: polynomials in F_2[T] as int bitmasks.
import itertools
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def pw(a,n):
    r=1
    for _ in range(n): r=mul(r,a)
    return r
count=0
for w in [(1,1),(1,2),(1,3),(2,3),(2,5),(1,1,2)]:
  for e in range(1,9):
    mons=[d for d in itertools.product(range(e+1),repeat=len(w)) if sum(a*b for a,b in zip(d,w))==e]
    if not mons or len(mons)>12: continue
    for mask in range(1,1<<len(mons)):
        P=[mons[i] for i in range(len(mons)) if mask>>i&1]
        def ev(x): return sum(all(x[j] or d[j]==0 for j in range(len(w))) for d in P)%2
        if any(ev(x)==0 for x in itertools.product([0,1],repeat=len(w)) if any(x)): continue
        # anisotropic weighted homogeneous p: evaluate at (T^2+T, g...) for all g deg<=3
        for gs in itertools.product(range(16),repeat=len(w)-1):
            F=(0b110,)+gs
            val=0
            for d in P:
                t=1
                for j in range(len(w)): t=mul(t,pw(F[j],d[j]))
                val^=t
            assert val!=0,(w,e,P,gs)
        count+=1
print(flush=True,*["anisotropic weighted-homogeneous polys checked:",count])
