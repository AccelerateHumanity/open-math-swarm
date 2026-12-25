"""Independent recomputation of the key facts of the counterexample (no Lean)."""
import itertools, random
random.seed(1)
# --- A. Free monoid on P,Q: words up to length L.  Squares U_a->U_c over f = elements of M_a
# commuting with f(M_c); vertical composite of rho over f, sigma over g = f(e_sigma) e_rho.
L=8
W=[''.join(w) for n in range(L+1) for w in itertools.product('PQ',repeat=n)]
centre=[w for w in W if w+'P'=='P'+w and w+'Q'=='Q'+w]
cP=[w for w in W if w+'P'=='P'+w]; cQ=[w for w in W if w+'Q'=='Q'+w]
assert centre==[''] and cP==['P'*n for n in range(L+1)] and cQ==['Q'*n for n in range(L+1)]
mon={'b':W,'p':range(L+1),'q':range(L+1),'k':[0]}
mul={'b':lambda x,y:x+y,'p':lambda x,y:x+y,'q':lambda x,y:x+y,'k':lambda x,y:0}
one={'b':'','p':0,'q':0,'k':0}
size={'b':len,'p':int,'q':int,'k':int}
arr={(x,x):(lambda m:m) for x in 'bpqk'}
arr.update({('b','p'):lambda n:'P'*n,('b','q'):lambda n:'Q'*n,('b','k'):lambda _:'',('p','k'):lambda _:0,('q','k'):lambda _:0})
# V^1 on unit-to-unit squares: start with globular (centre) and unit squares, close under composition
V={a:set() for a in arr}
for x in 'bpqk': V[x,x]|={m for m in mon[x] if all(mul[x](m,t)==mul[x](t,m) for t in mon[x])}
for a in arr: V[a].add(one[a[0]])
ch=True
while ch:
    ch=False
    for (a,c),(c2,e) in itertools.product(list(arr),repeat=2):
        if c!=c2: continue
        for r in list(V[a,c]):
            for s in list(V[c,e]):
                m=mul[a](arr[a,c](s),r)
                if size[a](m)<=L and m not in V[a,e]: V[a,e].add(m); ch=True
assert V['b','k']==set(cP)|set(cQ) and 'P' in V['b','k'] and 'Q' in V['b','k'] and 'PQ' not in V['b','k']
print('A ok: V1(U_b->U_k), length <=%d ='%L, sorted(V['b','k'],key=lambda w:(len(w),w)))
# --- B. res -| coind for finite monoids (used for framedness): enumerate Hom(res S,T)=Hom(S,coind T)
def trans_monoid(gens,n):
    M={tuple(range(n))}; fr=list(M)
    while fr:
        new=[tuple(g[x] for x in m) for g in gens for m in fr]
        fr=[m for m in set(new) if m not in M]; M|=set(fr)
    return sorted(M)
def comp(a,b): return tuple(a[x] for x in b)   # (a*b)(x)=a(b(x)), left action
tests=0
for _ in range(40):
    A=trans_monoid([tuple(random.randrange(3) for _ in range(3)) for _ in range(2)],3)
    if len(A)>8: continue
    c=random.choice(A); B=trans_monoid([c],3)      # submonoid B -> A
    n=3; S=range(n)                                 # A acts on {0,1,2}
    # T: B-set {0,1,2} by evaluation
    T=range(n)
    co=[f for f in itertools.product(T,repeat=len(A))
        if all(f[A.index(comp(b,a))]==b[f[i]] for b in B for i,a in enumerate(A))]
    act=lambda a,f: tuple(f[A.index(comp(x,a))] for x in A)
    assert all(act(a,f) in co for a in A for f in co)
    H1=[h for h in itertools.product(T,repeat=n) if all(h[b[s]]==b[h[s]] for b in B for s in S)]
    transp={tuple(tuple(h[a[s]] for a in A) for s in S) for h in H1}
    if len(co)**n<200000:
        H2={h for h in itertools.product(co,repeat=n) if all(h[a[s]]==act(a,h[s]) for a in A for s in S)}
        assert H2==transp and len(H1)==len(H2)
        e=A.index((0,1,2)); assert {tuple(u[e] for u in h) for h in H2}==set(H1); tests+=1
assert tests>5
print('B ok: res -| coind bijection h <-> (s -> (a -> h(as))) checked on',tests,'finite cases')
# --- C. the hand example K, K[x]/x^2, K[y]/y^2, M_2(K) for K=F_2,F_3
for p in (2,3):
    mm=lambda a,b:((a[0]*b[0]+a[1]*b[2])%p,(a[0]*b[1]+a[1]*b[3])%p,(a[2]*b[0]+a[3]*b[2])%p,(a[2]*b[1]+a[3]*b[3])%p)
    Mat=list(itertools.product(range(p),repeat=4))
    E12=(0,1,0,0);E21=(0,0,1,0)
    Z=[m for m in Mat if all(mm(m,t)==mm(t,m) for t in Mat)]
    def through(E):
        C=[m for m in Mat if mm(m,E)==mm(E,m)]            # squares U_c->U_b
        im=[(s,t*E[1]%p,t*E[2]%p,s) for s in range(p) for t in range(p)] # h(K[x]/x^2)
        return {mm(mm(z,m),i) for z in Z for m in C for i in im}
    V1=set(Z)|through(E12)|through(E21)
    assert E12 in V1 and E21 in V1 and mm(E12,E21)==(1,0,0,0) not in V1
    assert V1=={(s,t,0,s) for s in range(p) for t in range(p)}|{(s,0,t,s) for s in range(p) for t in range(p)}
print('C ok: Mod example, F_2 and F_3: E12,E21 in V1, E11 not')
