"""Independent checks for the disproof of arXiv:2604.02964, Conjecture 7.7(a), and for part (b).
1. brute force from the definitions (products of distinct s_i; formula (1.2)) against the recursion and the DP;
2. exact check in Q(sqrt5) of the certificate used in the proof;
3. exact-recursion values of E[FS]-n (floating point);  4. part (b): brute force, and E[FS]-n-sqrt(n/pi)."""
import itertools, math
from fractions import Fraction as Fr
import numpy as np

def boolean(n):
    S={tuple(range(1,n+1))}; L=[(tuple(range(1,n+1)),frozenset())]; seen=set(L)
    while L:
        w,used=L.pop(); S.add(w)
        for i in range(1,n):
            if i not in used:
                x=list(w); x[i-1],x[i]=x[i],x[i-1]; t=(tuple(x),used|{i})
                if t not in seen: seen.add(t); L.append(t)
    return S
def FS1(w):
    n=len(w)
    while n>1 and w[n-1]==n: n-=1
    return n
def Lam(i,w): return sum(1 for j in range(i,len(w)+1) if any(w[k]>w[j-1] for k in range(j-1)))
def FS(u,v): return max(Lam(i,u)+Lam(i,v)+i-1 for i in range(1,2+max(FS1(u),FS1(v))))
def mean(W): W=list(W); return Fr(sum(FS(u,v) for u in W for v in W),len(W)**2)

def dp(n):
    """E[max_{i<=n+1} Y_i]-n (upper bound for E[FS]-n) and E[FS]-n, by reading positions right to left."""
    T={0:[(0,0),(1,1)],1:[(0,0),(1,1),(1,0)]}   # b=a_j -> (a_{j-1}, chi_j)
    res=[]
    for true in(0,1):
        K=n+2;W=np.zeros((2,2,K));M=np.zeros((2,2,K));pre=1.0 if true else 0.0
        if not true: W[0,0,0]=1
        for j in range(n,0,-1):
            W2=np.zeros_like(W);M2=np.zeros_like(M);p2=0
            for bu,bv in itertools.product((0,1),repeat=2):
                for (au,cu),(av,cv) in itertools.product(T[bu],T[bv]):
                    if j==1 and (au or av): continue
                    st=cu+cv-1;w=W[bu,bv];m=M[bu,bv]
                    if st==0: W2[au,av]+=w;M2[au,av]+=m
                    elif st<0: W2[au,av,1:]+=w[:-1];M2[au,av,1:]+=m[:-1]
                    else:
                        W2[au,av,:-1]+=w[1:];M2[au,av,:-1]+=m[1:]
                        W2[au,av,0]+=w[0];M2[au,av,0]+=m[0]+w[0]
                    if bu==bv==0:
                        if st<0: p2+=pre
                        else: W2[au,av,0]+=pre;M2[au,av,0]+=pre*(j+st-n)
            s=W2.sum()+p2;W=W2/s;M=M2/s;pre=p2/s
        res.append(float(M.sum()+pre*(1-n)))
    return res

print("Boolean: n, |B_n|, brute-force E[FS]-n, DP (upper, exact)")
for n in range(1,8):
    B=boolean(n); e=mean(B)-n; d=dp(n); print(n,len(B),float(e),d); assert abs(float(e)-d[1])<1e-9

# certificate, numbers x+y*phi as pairs
class Z:
    def __init__(s,x,y=0): s.x=Fr(x);s.y=Fr(y)
    def __add__(s,o): o=o if isinstance(o,Z) else Z(o); return Z(s.x+o.x,s.y+o.y)
    __radd__=__add__
    def __mul__(s,o): o=o if isinstance(o,Z) else Z(o); return Z(s.x*o.x+s.y*o.y,s.x*o.y+s.y*o.x+s.y*o.y)
    __rmul__=__mul__
    def __neg__(s): return Z(-s.x,-s.y)
    def __sub__(s,o): return s+(-(o if isinstance(o,Z) else Z(o)))
    def nonneg(s):  # sign of x+y/2+(y/2)sqrt5
        a=s.x+s.y/2;b=s.y/2
        if a>=0 and b>=0: return True
        if a<0 and b<0: return False
        return (a*a>=5*b*b) if a>=0 else (5*b*b>=a*a)
    def f(s): return float(s.x)+float(s.y)*(1+5**.5)/2
phi=Z(0,1);H=[Z(1),phi]
b=[Fr(-1),Fr(-3,4),Fr(1,2)];c=[Fr(1,4),Fr(1,2),Fr(2)]
G=lambda p,q,r:H[p]*H[q]*Fr(r*(r+1),2)+b[p+q]*r+c[p+q]
T={0:[(0,0),(0,1)],1:[(1,0),(1,1),(0,1)]}
mu=phi*phi*phi*phi
print("certificate: slack at r=0, r=1 and slope for r>=1")
for p,q in itertools.product((0,1),repeat=2):
    s=[]
    for r in range(5):
        t=mu*G(p,q,r)-max(0,r+p+q-1)+Fr(5,2)
        for x,p2 in T[p]:
            for y,q2 in T[q]: t=t-G(p2,q2,max(0,r+x+y-1))
        s.append(t)
    d=[s[i+1]-s[i] for i in range(4)]
    assert d[1].x==d[2].x==d[3].x and d[1].y==d[2].y==d[3].y
    assert s[0].nonneg() and s[1].nonneg() and d[1].nonneg()
    print(p,q,round(s[0].f(),4),round(s[1].f(),4),round(d[1].f(),4))
for n in(50,200,500,1000,2000): print("n",n,"E[max over i<=n+1]-n, E[FS]-n =",dp(n))

def cogr(n):
    S=set()
    for k in range(n+1):
        for P in itertools.combinations(range(n),k):
            lo=iter(range(1,k+1));hi=iter(range(k+1,n+1));S.add(tuple(next(lo) if i in P else next(hi) for i in range(n)))
    return S
def words(n):
    """E over independent uniform L/H words of max_{i<=n+1} Y_i - n"""
    K=n+2;W=np.zeros((2,2,K));W[0,0,0]=1
    for _ in range(n):
        V=np.zeros_like(W)
        for hu,hv,bu,bv in itertools.product((0,1),repeat=4):
            x=(hu and not bu)+(hv and not bv)-1;w=W[hu,hv];t=V[hu|bu,hv|bv]
            if x==0: t+=w
            elif x==1: t[1:]+=w[:-1]
            else: t[:-1]+=w[1:];t[0]+=w[0]
        W=V/4
    return float((W.sum((0,1))*np.arange(K)).sum())
print("coGrassmannian: brute force E[FS]-n")
for n in range(2,8):
    C=cogr(n);assert len(C)==2**n-n;print(n,float(mean(C)-n))
for n in(100,400,1600): e=words(n);print(n,"E[max]-n",e,"minus sqrt(n/pi):",e-math.sqrt(n/math.pi))
