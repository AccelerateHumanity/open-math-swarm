"""Exact checks for the write-up. (a) d=5, N=40; (b) the general deleted sets P1, P2 for d=5..16;
(c) exact minimum hitting sets of {x,2x,3x} in Z_N for small N (needs ortools)."""
from fractions import Fraction as F
def ok(H,N,d): return all(any(j*x%N in H for j in range(1,d)) for x in range(N))
H={0,4,8,12,20,28,36}; assert ok(H,40,5) and 40-len(H)==33>F(4,5)*40; print("d=5 N=40 ok")
def P1(k,n): return (n%2**k==0 and n%2**(k+1)!=0) or n%2**(2*k+1)==0
def ex(a,n): return n%2**a==0 and n%2**(a+1)!=0
def P2(k,n):
    if n%3: return ex(k+2,n) or ex(2*k+4,n) or n%2**(3*k+6)==0
    if n%9: return ex(k,n) or ex(2*k+3,n) or n%2**(3*k+5)==0
    return ex(k+1,n) or ex(2*k+3,n) or n%2**(3*k+5)==0
for d in range(5,17):
    k=1
    while 2**(k+2)<d: k+=1
    if d<=3*2**k: N=2**(2*k+3)*d; H={n for n in range(N) if P1(k+1,n)}; t='P1'
    else: N=9*2**(3*k+6)*d; H={n for n in range(N) if P2(k,n)}; t='P2'
    assert ok(H,N,d) and d*len(H)<N; print(d,t,N,len(H),len(H)/N,'<',1/d)
from ortools.sat.python import cp_model
def mn(N,d):
    """(certified lower bound, size found, status) for the minimum hitting set"""
    m=cp_model.CpModel(); v=[m.NewBoolVar(str(i)) for i in range(N)]
    for x in range(N): m.AddBoolOr([v[i] for i in {j*x%N for j in range(1,d)}])
    m.Minimize(sum(v)); s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=20
    st=s.StatusName(s.Solve(m)); return round(s.BestObjectiveBound()),round(s.ObjectiveValue()),st
if __name__=="__main__":
    opt=[];und=[]
    for N in range(1,49):
        lo,up,st=mn(N,4); assert 4*up>=N
        (opt if st=="OPTIMAL" else und).append(N)
        if st!="OPTIMAL": print("d=4 N",N,"not optimal:",lo,up,st,flush=True)
    print("d=4: exact min |H| >= N/4 for",len(opt),"values of N<=48; undecided by solver:",und)
    for N in range(5,41,5): print("d=5 N",N,"(bound, found, status)",mn(N,5),"N/5 =",N//5,flush=True)
