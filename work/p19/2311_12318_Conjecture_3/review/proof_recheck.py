"""Independent recheck (PROOF review). Hitting set H = complement of A in Z_N."""
from fractions import Fraction as F
from itertools import combinations
def val(n,p,cap):
    if n==0: return cap
    c=0
    while n%p==0 and c<cap: n//=p; c+=1
    return c
def hits(H,N,d,xs=None): return all(any(j*x%N in H for j in range(1,d)) for x in (xs or range(N)))
# (a) small example, plus other periodic lifts
H0={0,4,8,12,20,28,36}
print("d=5 N=40 hits:",hits(H0,40,5),"|A|=",40-len(H0),"bound",F(4,5)*40)
# (b) general construction from the valuations, on the base modulus and on N = that*d
def build(q,m,case,N):
    H=set()
    for n in range(N):
        v,w=val(n,2,99),val(n,3,2)
        if case==1: good = v==m-1 or v>=2*m-1
        elif w==0: good = v in(m,2*m) or v>=3*m
        elif w==1: good = v in(m-2,2*m-1) or v>=3*m-1
        else: good = v in(m-1,2*m-1) or v>=3*m-1
        if good: H.add(n)
    return H
for d in range(5,33):
    m=next(m for m in range(3,9) if 2**m>=d); q=2**m
    case=1 if 4*d<=3*q else 2
    base=2**(2*m-1) if case==1 else 9*2**(3*m)
    for N in ([base*d] if base*d<700000 else [])+[base]:
        H=build(q,m,case,N)
        dens=F(1,q)+F(2,q*q) if case==1 else F(1,q)*(F(8,9)+F(2,3*q)+F(4,3*q*q))
        assert F(len(H),N)==dens<F(1,d),(d,N)
        # checking on N=base suffices for all multiples, as H is a union of classes mod base
        assert hits(H,N,d),(d,N)
    print("d",d,"case",case,"base",base,"density",dens,"<1/d; ok",flush=True)
# (c) symbolic hitting over (a,w): all moves, m up to 40 (a beyond 3m behaves like 3m)
for m in range(3,41):
    def P(v,w):
        if w==0: return v in(m,2*m) or v>=3*m
        if w==1: return v in(m-2,2*m-1) or v>=3*m-1
        return v in(m-1,2*m-1) or v>=3*m-1
    for w in(0,1,2):
        for a in range(4*m+2):
            assert any(P(a+i,w) for i in range(m)) or any(P(a+i,min(w+1,2)) for i in range(m-1))
    for a in range(4*m): assert any(a+i==m-1 or a+i>=2*m-1 for i in range(m))
print("valuation case analysis ok, m=3..40")
# (d) exact minima
from ortools.sat.python import cp_model
def mn(N,d,mode="all"):
    M=cp_model.CpModel(); v=[M.NewBoolVar(str(i)) for i in range(N)]
    for x in range(N):
        s={j*x%N for j in range(1,d)}
        if mode=="nonzero" and x==0: continue
        if mode=="distinct" and len(s)<d-1: continue
        M.AddBoolOr([v[i] for i in s])
    M.Minimize(sum(v)); S=cp_model.CpSolver(); S.parameters.num_workers=1; S.parameters.max_time_in_seconds=15
    st=S.Solve(M); return round(S.ObjectiveValue()), st==cp_model.OPTIMAL
for d in(2,3,4,5):
    for mode in("all","nonzero","distinct"):
        r={N:mn(N,d,mode) for N in range(d,41,d)}
        print("d",d,mode,"viol:",[(N,a) for N,(a,o) in r.items() if d*a<N],"undecided:",[N for N,(a,o) in r.items() if not o],{N:a for N,(a,o) in r.items()},flush=True)
# (e) is the N=40 set A 5-cube-free? (Conjecture 2)
N=40;A=set(range(N))-H0
def ext(gens,sums,start):
    if len(gens)==5: return gens
    for a in range(start,N):
        if a in A:
            new={a}|{(s+a)%N for s in sums}
            if new<=A:
                r=ext(gens+[a],sums|new,a)
                if r: return r
print("5-cube inside A:",ext([],set(),0))
