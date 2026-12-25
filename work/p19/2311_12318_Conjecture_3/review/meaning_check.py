"""Independent check of the meaning of Conjecture 3: explicit d=5,N=40 set, and minimum hitting sets
under three readings of 'free' (all x; x != 0; only x whose d-1 multiples are distinct)."""
from itertools import combinations_with_replacement as cwr
from ortools.sat.python import cp_model
H={0,4,8,12,20,28,36}; N=40; A=set(range(N))-H
bad=[x for x in range(N) if all(j*x%N in A for j in range(1,5))]
print("d=5 N=40 |A|=",len(A)," bound",4*N/5," contained patterns:",bad)
def cube(d):
    # search a multiset S of size d with all nonempty subset sums in A
    def rec(S,sums,last):
        if len(S)==d: return S
        for a in sorted(A):
            if a<last: continue
            new={a}|{(s+a)%N for s in sums}
            if new<=A:
                r=rec(S+[a],sums|new,a)
                if r: return r
    return rec([],set(),0)
print("5-cube contained in A, generators:",cube(5))
def pats(N,d,r):
    P=set()
    for x in range(N):
        s=frozenset(j*x%N for j in range(1,d))
        if r=='nonzero' and x==0: continue
        if r=='distinct' and len(s)<d-1: continue
        P.add(s)
    return P
def mn(N,d,r):
    m=cp_model.CpModel(); v=[m.NewBoolVar(str(i)) for i in range(N)]
    for s in pats(N,d,r): m.AddBoolOr([v[i] for i in s])
    m.Minimize(sum(v)); s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=15
    st=s.StatusName(s.Solve(m)); return round(s.BestObjectiveBound()),round(s.ObjectiveValue()),st
for d,top in ((2,12),(3,36),(4,40),(5,40)):
    for r in ('all','nonzero','distinct'):
        out=[]
        for N in range(d,top+1,d):
            lo,up,st=mn(N,d,r); out.append(f"{N}:{up if lo==up else (lo,up)}{'<N/d' if up*d<N else ''}")
        print(d,r,' '.join(out),flush=True)
