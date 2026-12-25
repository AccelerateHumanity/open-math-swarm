# Exact check of O'Neill's Conjecture 1.1 for one n with CP-SAT: asks for a multiset m (cap 1 for odd n,
# cap 2 for even n) on the symplectic quotient space with M < sum m <= amax and f=(M/2)sum m - e(m) >= M^2/2+1.
# Symmetry breaking (valid WLOG): m_0 = cap; the fixed Lagrangian L0 maximizes the mass sum_{x in L} m_x.
import sys,itertools
from ortools.sat.python import cp_model
n=int(sys.argv[1]); tl=float(sys.argv[2]); use33=len(sys.argv)>3 and sys.argv[3]=='1'
k=n//2; M=2**k
r,cap=(k,1) if n%2 else (k-1,2)
V=1<<(2*r); msk=(1<<r)-1; amax=2*M-2**(n//4); T=M*M//2
def B(x,y): return bin(((x>>r)&y&msk)^((y>>r)&x&msk)).count('1')&1
# enumerate Lagrangians
Ls=set()
def ext(span,basis):
    if len(basis)==r: Ls.add(frozenset(span)); return
    perp=[y for y in range(V) if y not in span and all(B(y,b)==0 for b in basis) and y>max(basis,default=0)]
    for y in perp:
        ext(span|{s^y for s in span},basis+[y])
# simpler: canonical enumeration by closure, dedup by set
def lag():
    out=set(); stack=[frozenset([0])]; seen=set(stack)
    while stack:
        S=stack.pop()
        if len(S)==2**r: out.add(S); continue
        for y in range(1,V):
            if y in S: continue
            if all(B(y,s)==0 for s in S):
                T2=frozenset(S|{s^y for s in S})
                if T2 not in seen: seen.add(T2); stack.append(T2)
    return out
Ls=lag(); L0=frozenset(range(1<<r)); assert L0 in Ls
print("n",n,"M",M,"V",V,"cap",cap,"amax",amax,"#Lagrangians",len(Ls),flush=True)
md=cp_model.CpModel()
m=[md.NewIntVar(0,cap,f"m{x}") for x in range(V)]
md.Add(m[0]==cap)
bits=[]
for x in range(V):
    bs=[md.NewBoolVar(f"b{x}_{i}") for i in range(cap)]
    md.Add(m[x]==sum(bs))
    for i in range(cap-1): md.Add(bs[i]>=bs[i+1])
    bits.append(bs)
a=sum(m); md.Add(a>=M+1); md.Add(a<=amax)
eterms=[]
for x in range(V):
    for y in range(x+1,V):
        if B(x,y):
            for bx in bits[x]:
                for by in bits[y]:
                    z=md.NewBoolVar(""); md.Add(z>=bx+by-1); eterms.append(z)
mass0=sum(m[x] for x in L0)
for L in Ls:
    if L!=L0: md.Add(sum(m[x] for x in L)<=mass0)
if use33: md.Add(a-mass0>=M//2+1)   # Lemma 3.3 of Han-Zhang-Zhao (optional)
md.Add((M//2)*a-sum(eterms)>=T+1)
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=int(sys.argv[4]) if len(sys.argv)>4 else 2
st=s.Solve(md); print("status",s.StatusName(st),"time",s.WallTime(),flush=True)
if st in (cp_model.FEASIBLE,cp_model.OPTIMAL):
    sol=[s.Value(v) for v in m]; print("COUNTEREXAMPLE",[(x,sol[x]) for x in range(V) if sol[x]])
