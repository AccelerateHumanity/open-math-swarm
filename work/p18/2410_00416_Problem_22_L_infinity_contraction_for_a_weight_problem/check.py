"""Numerical sanity check of the two counterexamples (pure Python; not part of the proof)."""
import math, cmath, random
def mul(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def expm(A,t):
    n=len(A); k=max(0,int(math.log2(1+t*max(sum(map(abs,r)) for r in A)))+6); s=t/2**k
    E=[[float(i==j) for j in range(n)] for i in range(n)]; P=[r[:] for r in E]
    for m in range(1,16):
        P=[[x*(-s)/m for x in r] for r in mul(P,A)]
        E=[[x+y for x,y in zip(a,b)] for a,b in zip(E,P)]
    for _ in range(k): E=mul(E,E)
    return E
ninf=lambda T:max(sum(map(abs,r)) for r in T)
# Example 1: A = J (3x3)
print("ex1 sup norm", max(ninf(expm([[1.]*3]*3,.1*k)) for k in range(100)), "(bound 4/3)")
P=[[2/3 if i==j else -1/3 for j in range(3)] for i in range(3)]; best=9
for _ in range(100000):
    g=[math.exp(random.gauss(0,1)) for _ in range(3)]
    best=min(best,max(sum(abs(P[i][j])*g[i]/g[j] for j in range(3)) for i in range(3)))
print("ex1 min weighted norm of T(inf)", best, ">= 4/3")
# Example 2: blocks A_q=[[q,-1],[0,1]] on measure (q^2,q)
for n in range(12):
    q=2.**-(n+1); m=0; err=0
    for k in range(60):
        t=.05*1.25**k
        if t>300: break
        T=expm([[q,-1.],[0.,1.]],t); m=max(m,ninf(T))
        c=(math.exp(-q*t)-math.exp(-t))/(1-q)
        err=max(err,abs(T[0][0]-math.exp(-q*t)),abs(T[0][1]-c),abs(T[1][1]-math.exp(-t)),abs(T[1][0]))
    sec=0
    for _ in range(5000):
        u=complex(random.gauss(0,1),random.gauss(0,1))/q; v=complex(random.gauss(0,1),random.gauss(0,1))
        z=q*q*(q*u-v)*u.conjugate()+q*abs(v)**2; assert z.real>0
        sec=max(sec,abs(z.imag)/z.real)
    c1=(math.exp(-q)-math.exp(-1))/(1-q)
    print(f"ex2 q=2^-{n+1} sup||T||={m:.4f} formula err={err:.1e} max|Im|/Re={sec:.3f} forced g(n,1)/g(n,0)>={c1/(1-math.exp(-q)):.1f}")
