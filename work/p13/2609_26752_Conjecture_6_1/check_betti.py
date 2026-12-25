"""Independent check of Conjecture 6.1: Betti numbers of K[S], S=Gamma_m(n,n+1), from the
squarefree divisor complexes (Bruns-Herzog / Campillo-Marijuan):
  beta_d = sum_s dim H~_{d-1}(Delta_s;K),  Delta_s = {F subset gens : s - sum F in S}.
Uses nothing from the proof.  Usage: check_betti.py MMAX p1 p2 ..."""
import sys
from math import comb
from itertools import combinations
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def rank(cols,p):           # sparse columns {row:val}, elimination mod p
    piv={};r=0
    for c in cols:
        c=dict(c)
        while c:
            k=max(c)
            if k not in piv:
                inv=pow(c[k],-1,p); piv[k]={a:v*inv%p for a,v in c.items()}; r+=1; break
            q=c[k]
            for a,v in piv[k].items():
                w=(c.get(a,0)-q*v)%p
                if w: c[a]=w
                else: c.pop(a,None)
    return r
def betti(m,n,p):
    g=[a for a in range(m,2*m) if a not in (m+n,m+n+1)]; e=len(g)
    top=sum(g)+3*m+1                      # F(S) <= 3m, so Delta_s is a full simplex beyond
    S=[False]*(top+1); S[0]=True
    for s in range(1,top+1): S[s]=any(s>=a and S[s-a] for a in g)
    subs=[[(F,sum(g[i] for i in F)) for F in combinations(range(e),k)] for k in range(e+1)]
    b=[0]*(e+2)
    for s in range(top+1):
        if not S[s]: continue
        faces=[[F for F,w in L if w<=s and S[s-w]] for L in subs]
        rk=[0]*(e+3)
        for k in range(1,e+1):
            if faces[k]: rk[k]=rank([{F[:i]+F[i+1:]:(1 if i%2==0 else p-1) for i in range(k)} for F in faces[k]],p)
        for k in range(e+1): b[k]+=len(faces[k])-rk[k]-rk[k+1]
    return b[:e+1]
def conj(m,n,d):
    return 1 if d==0 else d*C(m-2,d+1)-2*C(m-3,d-1)+(n-1)*C(m-n,d-n+2)-(n-3)*C(m-n-1,d-n+1)
if __name__=="__main__":
    M=int(sys.argv[1])
    for p in map(int,sys.argv[2:]):
        for m in range(6,M+1):
            for n in range(4,m-1):
                b=betti(m,n,p); c=[conj(m,n,d) for d in range(m-1)]
                print(p,m,n,b,"OK" if b==c else "MISMATCH %s"%c,flush=True)
