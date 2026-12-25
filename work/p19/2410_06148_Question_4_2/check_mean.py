"""Large-degree step: the conditional mean of c given g(x)=a and r red neighbours is quadratic in r, given by formula hbar;
compared with brute force on small n."""
import itertools, random
from fractions import Fraction as Q
random.seed(1)
def run(n):
    V=range(n); H={(i,j) for i in V for j in range(i) if random.random()<.5}
    A=lambda i,j:(max(i,j),min(i,j)) in H and i!=j
    col={(i,j):random.choice((-1,1)) for i in V for j in range(i)}
    c=lambda i,j: col[max(i,j),min(i,j)]
    x=a=0; Nx=[y for y in V if A(0,y)]; k=len(Nx); T=[y for y in V if y and y not in Nx]; N=n-1
    Rd=[p for p in V if p and c(0,p)==1]; Bl=[p for p in V if p and c(0,p)==-1]; R,B=len(Rd),len(Bl)
    if min(R,B)<2 or k<2 or N-k<2: return 0
    av=lambda P,S:Q(sum(c(p,q) for p in P for q in S if p!=q),sum(1 for p in P for q in S if p!=q))
    rr,rb,bb=av(Rd,Rd),av(Rd,Bl),av(Bl,Bl)
    e1=sum(A(i,j) for i in Nx for j in Nx)//2; e2=sum(A(i,j) for i in Nx for j in T); e3=sum(A(i,j) for i in T for j in T)//2
    def h(r):
        b=k-r; r2=R-r; b2=B-b
        return (r-b)+Q(e1,k*(k-1))*(r*(r-1)*rr+2*r*b*rb+b*(b-1)*bb)+Q(e2,k*(N-k))*(r*r2*rr+(r*b2+b*r2)*rb+b*b2*bb)\
          +Q(e3,(N-k)*(N-k-1))*(r2*(r2-1)*rr+2*r2*b2*rb+b2*(b2-1)*bb)
    S={}
    for p in itertools.permutations(range(1,n)):
        g=(0,)+p; r=sum(c(0,g[y])==1 for y in Nx); v=sum(c(g[i],g[j]) for i,j in H)
        s=S.setdefault(r,[0,0]); s[0]+=v; s[1]+=1
    for r,(s,m) in S.items(): assert Q(s,m)==h(r)
    return 1
print("checked",sum(run(random.choice((6,7,8))) for _ in range(40)))
