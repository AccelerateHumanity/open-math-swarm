"""SAT search for m-colour representations over Z_N (N not a prime power, 3 does not divide N) whose colour
classes are unions of orbits of a group H = <-1,u> of units. usage: multipliers.py m Nmin Nmax sec maxorbits"""
import sys, threading, time
from math import gcd
from pysat.solvers import Glucose4
m,lo,hi,tl,mo=map(int,sys.argv[1:6])
def pp(n):
    d=2
    while n%d: d+=1
    while n%d==0:n//=d
    return n==1
def solve(N,H):
    orb=[-1]*N; reps=[]
    for x in range(1,N):
        if orb[x]<0:
            for h in H: orb[h*x%N]=len(reps)
            reps.append(x)
    k=len(reps)
    if not m<=k<=mo: return "skip",k,None
    v=lambda o,c:o*m+c+1
    cnt=k*m; cl=[]
    for o in range(k):
        cl.append([v(o,c) for c in range(m)])
        cl+=[[-v(o,a),-v(o,b)] for a in range(m) for b in range(a)]
    for o,d in enumerate(reps):
        pairs={tuple(sorted((orb[z],orb[(d-z)%N]))) for z in range(1,N) if z!=d}
        for p,q in pairs:
            if p==q==o: return "UNSAT",k,None
            for c in range(m): cl.append(sorted({-v(o,c),-v(p,c),-v(q,c)}))
        for a in range(m):
            for b in range(a,m):
                ws=[]
                for p,q in pairs:
                    for (s,t) in {(p,q),(q,p)}:
                        if s==t and a!=b: continue
                        if a==b and s>t: continue
                        cnt+=1; ws.append(cnt); cl.append([-cnt,v(s,a)]); cl.append([-cnt,v(t,b)])
                cl.append(ws+([v(o,a)] if a==b else []))
    cl.append([v(0,0)])
    s=Glucose4(bootstrap_with=cl);t=threading.Timer(tl,s.interrupt);t.start()
    r=s.solve_limited(expect_interrupt=True);t.cancel();out=None
    if r:
        M=set(x for x in s.get_model() if x>0); out=[[x for x in range(1,N) if v(orb[x],c) in M] for c in range(m)]
    s.delete(); return {True:"SAT",False:"UNSAT",None:"timeout"}[r],k,out
tot={}
for N in range(lo,hi+1):
    if pp(N) or N%3==0: continue
    done=set()
    for u in range(1,N):
        if gcd(u,N)>1: continue
        H={1,N-1};x=u
        while x not in H or x==1 and u==1:
            H|={x,N-x}; x=x*u%N
            if x==1: break
        H=frozenset(h*g%N for h in H for g in H)
        if H in done: continue
        done.add(H); r,k,o=solve(N,H); tot[r]=tot.get(r,0)+1
        if r in("SAT","timeout"): print(m,N,"|H|=",len(H),"orbits",k,r,o or "",flush=True)
print("totals",m,lo,hi,tot)
