"""Generates the integer certificates used in the Lean proof (scale N=2^44)."""
from mpmath import mp, mpf, sqrt, floor, ceil, sinh, cosh, exp
from rot import G
mp.dps=40
N=2**44; NT=45
def hL(w,n,i): return 0 if n==0 else N//(2*i+1)+w*hL(w,n-1,i+1)//N
def hU(w,n,i): return N*N//(N-w)+1 if n==0 else N//(2*i+1)+1+w*hU(w,n-1,i+1)//N+1
def logL(a,b):
    z=(b-a)*N//(b+a); return 2*z*hL(z*z//N,NT,0)//N
def logU(a,b):
    z=(b-a)*N//(b+a)+1; return 2*z*hU(z*z//N+1,NT,0)//N+1
def UP(M,S,T,A,B): return (0<A or (A==0 and S==0)) and A<=B<N and N**3+S*S*(logU(A,B) if A else 0)+T*T*logU(N-B,N-A)<=M*M*(B-A)
def LOW(M,S,T,A,B): return A<B<N and M*M*(A*B)<=S*S*N**2 and M*M*((N-A)*(N-B))<=T*T*N**2 and \
   M*M*(B-A)*N**2<=N**5+M*M*(A*B*(logL(A,B) if A else 0)+(N-A)*(N-B)*logL(N-B,N-A))
def roots(m,s,t):
    g=m*m;p=s*s;q=t*t;Bq=g+p-q;r=sqrt(Bq*Bq-4*g*p)
    return (Bq-r)/(2*g),(Bq+r)/(2*g)
def rat(M): return mpf(M)/N
def out(m,s,t):
    a,b=roots(m,s,t); return max(int(floor(a*N))-300,0),int(ceil(b*N))+300
J=86;K=2*J+4
T=[(0,0,0,0,0,0),(N,N,0,0,0,0)]
for k in range(2,K+1):
    sw=(lambda x,y:(y,x)) if k==2 else (lambda x,y:(x,y))
    l0,u0=T[k-2][0],T[k-2][1]
    mu=sqrt(G(mpf(1),rat(u0)**2)); d=2
    while True:
        U=int(ceil(mu*N))+d; a,b=out(rat(U),*sw(mpf(1),rat(u0))); a=max(a,1) if k>2 else 0
        if UP(U,*sw(N,u0),a,b): break
        d*=2; assert d<2**35,k
    ml=sqrt(G(mpf(1),rat(l0)**2)); d=2
    while True:
        L=int(floor(ml*N))-d; a2,b2=out(rat(L),*sw(mpf(1),rat(l0))); a2=0 if k==2 else a2
        if LOW(L,*sw(N,l0),a2,b2): break
        d*=2; assert d<2**35,k
    T.append((L,U,a,b,a2,b2))
print("width",float(max(rat(t[1]-t[0]) for t in T)))
rows=[]
def dcert(s):
    if s==0: return 0,int(floor(sqrt(mpf(2))*N))-2
    lo,hi=mpf(0),mpf(5)
    for _ in range(120):
        u=(lo+hi)/2
        if s*s*(sinh(2*u)-2*u)<1: lo=u
        else: hi=u
    return int(floor(s*exp(-lo)*N))-0, int(floor(s*exp(lo)*N))-3000
def SH(S,C,E): return C<E and C*E<=S*S and (E*E-C*C)*N<=2*N**3+2*(C*E*(logL(C,E) if C else 0))
tot=0
for j in [0]+list(range(2,J)):
    st=2 if j==0 else j
    c,e=dcert(rat(T[j][0])); 
    if j: 
        while c*e>T[j][0]**2: c-=1
    dd=1000
    while not SH(T[j][0],c,e): e-=dd; dd*=2
    n=st
    while not all(2*T[x+j+1][1]<=2*T[x][0]+c+e for x in (n,n+1)): n+=1
    cs=[]
    for x in range(st,n):
        a,b=out(rat(T[j+x+1][1]),rat(T[j][0]),rat(T[x][0]))
        if j==0:a=0
        assert LOW(T[j+x+1][1],T[j][0],T[x][0],a,b),(j,x)
        cs.append((a,b))
    tot+=len(cs); rows.append((j,c,e,cs))
for j in (J,J+1):
    assert T[2*j+1][1]<=2*T[j][0] and T[2*j+2][1]<=T[j][0]+T[j+1][0]
print("direct",tot)
f=lambda t:"("+",".join(map(str,t))+")"
def wrap(items,sep=",\n  "): return "["+sep.join(items)+"]"
with open('data.txt','w') as h:
    h.write("/-- `(lower, upper, a, b, a', b')`: bounds for `S k` (scale `2^44`) and their certificates -/\ndef tab : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := "+wrap([f(t) for t in T])+"\n\n")
    h.write("/-- for each `j ≠ 1`, `j < 86`: a shift certificate `(c,e)` and certificates for the first `n` -/\ndef rows : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := "+wrap([f((j,c,e,"["+",".join(f(x) for x in cs)+"]")) for j,c,e,cs in rows])+"\n")
