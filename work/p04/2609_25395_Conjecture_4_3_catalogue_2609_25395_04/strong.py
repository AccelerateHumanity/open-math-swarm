"""Exploratory floating-point test: python3 strong.py TYPE RANK (e.g. H 3, F 4).
For every w, with C the union of the inversion sets of the canonical joinands of w, look for a palindrome
for each b in Phi_w whose crossed roots gamma_r all lie in Phi_w (Section 7 of writeup.md)."""
import sys, math
from functools import lru_cache
def cox(T,n):
    M=[[2]*n for _ in range(n)]
    for i in range(n): M[i][i]=1
    def e(i,j,m=3): M[i][j]=M[j][i]=m
    if T=='D':
        for i in range(n-2): e(i,i+1)
        e(n-3,n-1)
    elif T=='F': e(0,1);e(1,2,4);e(2,3)
    elif T=='E':
        for i in range(n-2): e(i,i+1)
        e(2,n-1)
    else:
        for i in range(n-1): e(i,i+1)
        if T=='B': e(0,1,4)
        if T=='H': e(0,1,5)
    return M
T,n=sys.argv[1],int(sys.argv[2]); M=cox(T,n)
G=[[-math.cos(math.pi/M[i][j]) if i!=j else 1. for j in range(n)] for i in range(n)]
key=lambda v: tuple(round(x*1e6) for x in v)
def refl(i,v):
    c=2*sum(G[i][j]*v[j] for j in range(n)); w=list(v); w[i]-=c; return w
roots=[[1. if j==i else 0. for j in range(n)] for i in range(n)]
idx={key(v):i for i,v in enumerate(roots)}
q=0
while q<len(roots):
    for i in range(n):
        if q==i: continue
        w=refl(i,roots[q]); k=key(w)
        if k not in idx: idx[k]=len(roots); roots.append(w)
    q+=1
N=len(roots)
# signed roots: i and ~i -> use i, i+N
def look(v):
    k=key(v)
    return idx[k] if k in idx else idx[key([-x for x in v])]+N
neg=lambda a:(a+N)%(2*N)
simp=[]
for i in range(n):
    p=[look(refl(i,r)) for r in roots]; simp.append(tuple(p+[neg(a) for a in p]))
def ip(a,b): return sum(roots[a][i]*G[i][j]*roots[b][j] for i in range(n) for j in range(n))
IP=[[ip(a,b) for b in range(N)] for a in range(N)]
R=[]
for a in range(N):
    p=[look([roots[b][j]-2*IP[a][b]*roots[a][j] for j in range(n)]) for b in range(N)]
    R.append(tuple(p+[neg(x) for x in p]))
mul=lambda x,y: tuple(x[a] for a in y)
# w <-> images of simple roots tuple; inversion mask {a: w^-1 a<0} built incrementally
e=tuple(range(2*N)); W={0:e}; fr=[0]; order=[0]
while fr:
    nx=[]
    for m in fr:
        w=W[m]
        for i in range(n):
            if w[i]<N:
                m2=m|1<<w[i]
                if m2 not in W: W[m2]=mul(w,simp[i]); nx.append(m2)
    order+=nx; fr=nx
full=(1<<N)-1
def desc(m):
    w=W[m]; return [(i,w[i]-N) for i in range(n) if w[i]>=N]
def down(m,keep):
    while 1:
        for i,d in desc(m):
            if not keep>>d&1: m^=1<<d; break
        else: return m
def join(keep):  # least element whose mask contains keep, if keep is a union of inversion sets
    return down(full,keep)
bits=lambda m:[i for i in range(N) if m>>i&1]
PHI=[sum(1<<a for a in range(N) if R[b][a]>=N) for b in range(N)]
def strong(beta,C,wm):
    # palindromes with gamma_r in Phi_beta∩Phi_w and mirror too
    ok=PHI[beta]&wm
    al=bits(C); seen={e}; fr=[e]
    while fr:
        nx=[]
        for x in fr:
            for a in al:
                g=x[a]
                if g>=N or not ok>>g&1: continue
                if not ok>>(R[beta][g]-N)&1: continue
                if g==beta: return True
                y=mul(x,R[a])
                if y not in seen: seen.add(y); nx.append(y)
        fr=nx
    return False
def data(m):
    D=desc(m); js=[down(m,1<<d) for i,d in D]
    C=0
    for j in js:C|=j
    y=m
    # y = w w0(K)
    x=m
    K=[i for i,_ in D]
    while 1:
        w=W[x]
        for i in K:
            if w[i]>=N: x^=1<<(w[i]-N); break
        else: break
    y=x
    return D,js,C,y
pairs=fail=0
for m in order:
    D,js,C,y=data(m)
    for b in bits(m&~C):
        pairs+=1; fail+=not strong(b,C,m)
print(T,n,'elements',len(W),'pairs (w,b) with b outside C',pairs,'failures',fail)
