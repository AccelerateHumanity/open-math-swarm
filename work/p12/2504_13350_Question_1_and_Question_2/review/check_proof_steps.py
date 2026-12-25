"""Independent exact check (rational coefficients, signs +-1) of the vector identities and
greedy-set hypotheses used in the proof.  Vectors = coefficient lists; no norm is involved."""
import random
from fractions import Fraction as F
random.seed(1)
def order(v):
    o=list(range(len(v))); random.shuffle(o); o.sort(key=lambda i:-abs(v[i])); return o
def isgreedy(v,A):
    A=set(A); return not A or min(abs(v[i]) for i in A)>=max([abs(v[i]) for i in range(len(v)) if i not in A]+[0])
def w(n,j): return F(1) if j<n else (F(2*n-j,n) if j<2*n else F(0))   # j from 0
def cesaro(v,o,n):
    r=[F(0)]*len(v)
    for j in range(1,min(n,len(o))+1): r[o[j-1]]=F(n+1-j,n)*v[o[j-1]]
    return r
def V(v,o,n):
    a,b=cesaro(v,o,2*n),cesaro(v,o,n); r=[2*p-q for p,q in zip(a,b)]
    assert r==[w(n,o.index(i))*v[i] for i in range(len(v))]
    return r
def Hvec(y,P,Q,tau):
    """V_L(y) along an ordering starting P, Q; all hypotheses asserted"""
    L=len(P); assert len(Q)==L>=1 and not set(P)&set(Q)
    assert all(abs(y[i])>=tau for i in P) and all(abs(y[i])==tau for i in Q)
    assert all(abs(y[i])<=tau for i in range(len(y)) if i not in P)
    o=sorted(P,key=lambda i:-abs(y[i]))+list(Q)
    o+=sorted((i for i in range(len(y)) if i not in o),key=lambda i:-abs(y[i]))
    assert all(isgreedy(y,o[:m]) for m in range(len(y)+1))
    return V(y,o,L)
sg=lambda a:1 if a>=0 else -1
cnt=dict(flat=0,trunc_n0=0,trunc_low=0,trunc_high=0,kill=0,quasi=0)
for it in range(60000):
    N=random.randint(2,14)
    x=[random.choice([-1,1])*F(random.choice([0,1,1,2,3,4,5,7,9,20,60,200]),random.choice([1,2])) for _ in range(N)]
    k=order(x); a=[abs(x[i]) for i in k]
    # Step 1
    n=random.randint(1,N//2); tau=F(3); y=[random.choice([-1,1])*tau if i<2*n else F(random.randint(-3,3)) for i in range(N)]
    A=list(range(2*n)); random.shuffle(A); P,Q=A[:n],A[n:]
    s=[sum(c) for c in zip(Hvec(y,P,Q,tau),Hvec(y,P,Q[::-1],tau),Hvec(y,Q,P,tau),Hvec(y,Q,P[::-1],tau))]
    assert s==[(3+F(1,n))*y[i] if i<2*n else 0 for i in range(N)]; cnt['flat']+=1
    # Step 3
    m=random.randint(1,N); t=a[m-1]
    if t>0:
        R=random.choice([8,9,20]); p=sum(b>2*t for b in a); n=(p+1)//2
        assert p<m and p<=2*n<=p+1<=m
        if n==0: assert max(a)<=2*t; cnt['trunc_n0']+=1
        else:
            assert n<m
            u=[p_-q for p_,q in zip(x,V(x,k,n))]
            assert all(u[k[j]]==0 for j in range(n)) and all(u[k[j]]==x[k[j]] for j in range(2*n,N))
            if a[n-1]<=R*t: assert max(map(abs,u))<=R*t; cnt['trunc_low']+=1
            else:
                y=u[:]
                for j in range(n): y[k[j]]+=2*t
                P=[i for i in range(N) if abs(y[i])>2*t]; L=len(P)
                assert L<=p-n<=n and all(n<=k.index(i)<p for i in P)
                z=y
                if L: z=[b-c for b,c in zip(y,Hvec(y,P,k[:L],2*t))]; cnt['kill']+=1
                assert max(map(abs,z))<=2*t and all(z[k[j]]==x[k[j]] for j in range(2*n,N)); cnt['trunc_high']+=1
    # Step 4
    n=random.randint(1,N//2); t=a[2*n-1]; Vx=V(x,k,n)
    Fl=[F(0)]*N
    for j in range(2*n): Fl[k[j]]=w(n,j)*t*sg(x[k[j]])
    y=[b-c+d for b,c,d in zip(x,Vx,Fl)]
    H=Hvec(y,k[n:2*n],k[:n],t)
    F2=[F(0)]*N
    for j in range(n): F2[k[j]]=F(n-j,n)*y[k[j]]
    for j in range(n,2*n): F2[k[j]]=Fl[k[j]]
    assert max(map(abs,F2+Fl))<=t
    G=[b+c-d for b,c,d in zip(Vx,H,F2)]
    assert G==[x[i] if k.index(i)<2*n else 0 for i in range(N)]; cnt['quasi']+=1
# constants of Step 3
for _ in range(20000):
    N2,N3,al,K=[F(random.randint(0,400),random.randint(1,20)) for _ in range(4)]
    R=8*(N2+1)*(1+K); T=4*(al+N2*(1+K)**2+N3*(1+K))
    assert T/2+al+max(N2,N3*(1+K),N2*(1+K)*(1+K+2*T/R))<=T
print("all assertions hold",cnt)
