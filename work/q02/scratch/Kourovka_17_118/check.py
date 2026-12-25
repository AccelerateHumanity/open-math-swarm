# checks (1) hyperplane-cover lemma, (2) explicit group with p independent exponent-p hyperplanes
import itertools,random,sys
for p,m in [(2,2),(2,4),(3,2),(3,4),(5,2),(5,3),(7,3)]:
    for v in itertools.product(range(p),repeat=m):
        e,y=v[0],v[1:]
        nz=e%p and all((e-c*t)%p for t in y for c in range(1,p))
        assert bool(nz)==(e!=0 and not any(y))
print("cover ok")
def test(p,full):
    r=p-1; subs=[frozenset(s) for k in range(r+1) for s in itertools.combinations(range(r),k)]
    # A = F_p[X_1..X_r]/(X_i^2)  (quotient of F_p[E] by the ideal (X_i^2), X_i=e_i-1)
    def mul(a,b):
        c={}
        for s,x in a.items():
            for t,y in b.items():
                if not s&t: c[s|t]=(c.get(s|t,0)+x*y)%p
        return c
    def act(e):
        z={frozenset():1}
        for i in range(r): z=mul(z,{frozenset():1,frozenset([i]):e[i]})
        return z
    def gm(g,h):
        t=mul(act(g[1]),h[0])
        return ({s:(g[0].get(s,0)+t.get(s,0))%p for s in subs},tuple((x+y)%p for x,y in zip(g[1],h[1])))
    if full: it=((dict(zip(subs,a)),e) for a in itertools.product(range(p),repeat=len(subs)) for e in itertools.product(range(p),repeat=r))
    else:
        R=random.Random(1); it=(({s:R.randrange(p) for s in subs},tuple(R.randrange(p) for _ in range(r))) for _ in range(20000))
    n=0
    for g in it:
        h=g
        for _ in range(p-1): h=gm(h,g)
        top=frozenset(range(r)); pr=g[0][frozenset()]
        for x in g[1]: pr=pr*x%p
        assert not any(h[1]) and all(h[0].get(s,0)==0 for s in subs if s!=top) and h[0].get(top,0)==(-pr)%p
        n+=1
    print("p",p,"elements",n,"full" if full else "random","ok")
test(2,True);test(3,True);test(5,False)
