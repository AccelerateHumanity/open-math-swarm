# Exact verification of counterexample to Conj 5.4 (2604.06615): lambda=(3,3,3,3), nu=(2,1)
import sys, itertools
sys.argv=['x','none','0']
exec(open('/home/user/open-math-swarm/work/p06/scratch/c032/imm.py').read().split("if __name__")[0])
from fractions import Fraction
import sympy as sp
lam=tuple(int(x) for x in sys.argv_l) if False else (3,3,3,3)
nu=(2,1)
f,d,k=giam_imm(lam,nu)
print("k",k,"d",d); print("m-expansion:",sorted(f.items(),reverse=True))
# independent: 6 variables, hook Schur via bialternant, immanant via characters
X=sp.symbols('x1:7'); N=6
def schur(part):
    part=list(part)+[0]*(N-len(part))
    if len(part)>N: return sp.Integer(0)
    num=sp.Matrix(N,N,lambda i,j: X[j]**(part[i]+N-1-i)); den=sp.Matrix(N,N,lambda i,j: X[j]**(N-1-i))
    return sp.cancel(num.det()/den.det())
conj=[sum(1 for x in lam if x>j) for j in range(lam[0])]
al=[lam[i]-i-1 for i in range(k)]; be=[conj[i]-i-1 for i in range(k)]
H={}
for i in range(k):
    for j in range(k):
        H[i,j]=sp.expand(schur((al[i]+1,)+(1,)*be[j]))
F=0
for p in itertools.permutations(range(k)):
    ch=mn(nu,cycletype(p))
    if ch: F+=ch*sp.expand(sp.prod([H[i,p[i]] for i in range(k)]))
P=sp.Poly(sp.expand(F),*X)
mism=0
for kap in partitions(d):
    if len(kap)>N: continue
    mon=list(kap)+[0]*(N-len(kap))
    c=P.coeff_monomial(sp.prod([X[i]**mon[i] for i in range(N)]))
    if c!=f.get(kap,0): mism+=1; print("MISMATCH",kap,c,f.get(kap,0))
print("mismatches (<=6 parts):",mism)
def coef(v): return f.get(tuple(sorted([x for x in v if x>0],reverse=True)),0)
def inertia_pos(M):
    # exact count of positive eigenvalues via sympy
    M=sp.Matrix(M)
    ev=M.eigenvals()  # may be heavy; use charpoly sign changes instead
    return None
def npos(M):
    M=sp.Matrix(M); n=M.shape[0]
    cp=M.charpoly(sp.Symbol('t')).all_coeffs()
    # all eigenvalues real (symmetric); #positive roots = sign changes (Descartes exact for real-rooted)
    cs=[c for c in cp if c!=0]
    return sum(1 for a,b in zip(cs,cs[1:]) if a*b<0)
for n in range(4,d+1):
    fails=[]
    for a in partitions(d-2):
        if len(a)>n: continue
        alpha=list(a)+[0]*(n-len(a))
        Q=[[coef([alpha[t]+(t==i)+(t==j) for t in range(n)]) for j in range(n)] for i in range(n)]
        if npos(Q)>1: fails.append(a)
    print("n vars",n,"failing alpha:",fails[:5],len(fails))
