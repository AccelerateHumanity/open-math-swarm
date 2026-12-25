"""Literal transcription of the Lean definitions (parent maps Fin n -> Option (Fin n),
transitive closure, embeddings v : Fin k -> Fin n), independent of ../check.py."""
import itertools, math
def anc(par):
    n=len(par); A=[]
    for v in range(n):          # list of proper ancestors, None if cyclic
        s=[];u=par[v]
        while u is not None:
            s.append(u)
            if u==v or len(s)>n: return None
            u=par[u]
        A.append(s)
    return A
def contains(A,p):
    n=len(A);k=len(p)
    for v in itertools.product(range(n),repeat=k):
        if all(v[i] in A[v[i+1]] for i in range(k-1)) and \
           all((v[i]<v[j])==(p[i]<p[j]) for i in range(k) for j in range(k)): return True
    return False
def covered(S): return any(p[0]==min(p) for p in S) and any(p[0]==max(p) for p in S)
P=lambda s:[tuple(int(c)-1 for c in w) for w in s.split()]
fam={k:P(k) for k in ["","21","21 132","132 231 321","132 213 231 312 321","123 132 213 231 312 321","213","132 312"]}
cnt={k:{} for k in fam}
for n in range(0,6):
    tot={k:[0,0] for k in fam}
    for par in itertools.product([None]+list(range(n)),repeat=n):
        A=anc(par)
        if A is None: continue
        tree=sum(x is None for x in par)==1
        memo={}
        for k,S in fam.items():
            ok=True
            for p in S:
                if p not in memo: memo[p]=contains(A,p)
                if memo[p]: ok=False;break
            if ok: tot[k][0]+=1; tot[k][1]+=tree
    for k in fam: cnt[k][n]=tuple(tot[k])
for k in fam: print("{"+k+"}","covered" if covered(fam[k]) else "uncovered",[cnt[k][n] for n in range(6)])
# recursion for f from t for the counterexample, ratio f_n/t_{n+1}
from fractions import Fraction as Fr
N=300
t=[0]+[sum(math.factorial(j) for j in range(n)) for n in range(1,N+2)]
f=[1]
for n in range(1,N+1): f.append(sum(math.comb(n-1,k)*t[k+1]*f[n-1-k] for k in range(n)))
print(f[:9],t[:9],[float(Fr(f[n],t[n+1])) for n in (10,50,100,200,300)],"max",float(max(Fr(f[n],t[n+1]) for n in range(N+1))))
