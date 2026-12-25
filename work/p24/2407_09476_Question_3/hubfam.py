"""For each hub graph H (graph6 on stdin, h vertices) decide whether an independent set of outside
vertices (each given by its neighbourhood A in H, a family F of subsets) can be added so that the
result is 3-non-compliant.  usage: geng h | hubfam.py"""
import sys, itertools, time
from pysat.solvers import Solver
def g6(s):
    s=s.strip(); n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        x=ord(ch)-63; bits+=[x>>(5-i)&1 for i in range(6)]
    N=[0]*n; k=0
    for j in range(n):
        for i in range(j):
            if bits[k]: N[i]|=1<<j; N[j]|=1<<i
            k+=1
    return n,N
def solve(n,N):
    full=(1<<n)-1; V=range(n)
    CN=[full&~N[a]&~(1<<a) for a in V]
    needdis=[]; needsup=[]
    for a in V:
        for b,c in itertools.combinations([x for x in V if x!=a],2):
            T=1<<a|1<<b|1<<c
            if N[a]>>b&1 and N[a]>>c&1 and not CN[a]&CN[b]&CN[c]: needdis.append(T)
            if CN[a]>>b&1 and CN[a]>>c&1 and not N[a]&N[b]&N[c]: needsup.append(T)
    needdis=set(needdis); needsup=set(needsup)
    ok=[]
    bad=[(a,b) for a in V for b in V if a!=b]
    for A in range(1<<n):
        g=True
        for a in V:
            if A>>a&1: continue
            if not A&N[a]: g=False;break
            for b in V:
                if b!=a and (not A>>b&1 or CN[a]>>b&1) and not A&N[a]&N[b]: g=False;break
            if not g: break
        if g: ok.append(A)
    for T in needdis:
        if not any(A&T==0 for A in ok): return None
    for T in needsup:
        if not any(A&T==T for A in ok): return None
    S=Solver(name='cadical153'); f={A:i+1 for i,A in enumerate(ok)}
    for T in needdis: S.add_clause([f[A] for A in ok if A&T==0])
    for T in needsup: S.add_clause([f[A] for A in ok if A&T==T])
    # (ii) f_A, a in A, b (in A or adjacent to a): undominated hub outside A or B disjoint {a,b}
    for A in ok:
        seen=set()
        for a in V:
            if not A>>a&1: continue
            for b in V:
                if b==a or not(A>>b&1 or N[a]>>b&1): continue
                k=1<<a|1<<b
                if k in seen: continue
                seen.add(k)
                if CN[a]&CN[b]&~A: continue
                S.add_clause([-f[A]]+[f[B] for B in ok if B&k==0])
    # every hub missed by some member (sufficient form of (iii); checked afterwards)
    while True:
        if not S.solve(): return None
        M=set(x for x in S.get_model() if x>0); F=[A for A in ok if f[A] in M]; add=0
        for A,B in itertools.combinations(F,2):
            I=A&B
            if any(not I>>a&1 and not I&N[a] for a in V) or not I: S.add_clause([-f[A],-f[B]]); add+=1
        if add: continue
        for A,B,C in itertools.combinations(F,3):
            if not A&B&C:
                S.add_clause([-f[A],-f[B],-f[C]]); add+=1
                if add>3000: break
        if not add: return F
if __name__=='__main__':
    t=time.time(); k=0
    for s in sys.stdin:
        n,N=g6(s); k+=1; F=solve(n,N)
        if F is not None: print('FOUND',s.strip(),F,flush=True)
        if k%2000==0: print(k,round(time.time()-t),flush=True)
    print('done',k,round(time.time()-t))
