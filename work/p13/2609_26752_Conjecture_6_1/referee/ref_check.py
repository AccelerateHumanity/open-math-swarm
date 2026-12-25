# Independent referee check: (a) squarefree divisor complexes, (b) pencil lemma, (c) formula identity.
from itertools import combinations
from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def conj(m,n,d): return d*C(m-2,d+1)-2*C(m-3,d-1)+(n-1)*C(m-n,d-n+2)-(n-3)*C(m-n-1,d-n+1)
def rank(rows,p):          # rows: dict col->val
    piv={};r=0
    for v in rows:
        v={c:x%p for c,x in v.items() if x%p}
        while v:
            c=min(v)
            if c not in piv:
                i=pow(v[c],-1,p); piv[c]={k:x*i%p for k,x in v.items()}; r+=1; break
            f=v[c]
            for k,x in piv[c].items():
                y=(v.get(k,0)-f*x)%p
                if y: v[k]=y
                else: v.pop(k,None)
    return r
def betti(m,n,p):
    g=[m+i for i in range(m) if i not in(n,n+1)]; e=len(g)
    top=sum(g)+3*m
    S=[False]*(top+1); S[0]=True
    for s in range(1,top+1): S[s]=any(s>=x and S[s-x] for x in g)
    subs=[[(F,sum(F)) for F in combinations(g,k)] for k in range(e+1)]
    b=[0]*(e+2)
    for s in range(top+1):
        if not S[s]: continue
        f=[[F for F,t in L if t<=s and S[s-t]] for L in subs]
        rk=[0]*(e+2)
        for k in range(1,e+1):
            rk[k]=rank([{F[:i]+F[i+1:]:(-1)**i for i in range(k)} for F in f[k]],p)
        for k in range(e+1): b[k]+=len(f[k])-rk[k]-rk[k+1]   # H~_{k-1}
    return b[:e+1]
def E(N,q,p):   # solutions (alpha,beta) of w_k^alpha + w_{k+1}^beta = 0
    B=list(combinations(range(N),q)); rows=[]
    for t,tag in((0,'a'),(1,'b')):
        for I in B:
            v={}
            for k in range(N):
                j=k+t
                if j<N and j not in I:
                    v[(k,tuple(sorted(I+(j,))))]=(-1)**sum(i<j for i in I)
            rows.append(v)
    return 2*len(B)-rank(rows,p)
for m in range(6,10):
    for n in range(4,m-1):
        want=[1]+[conj(m,n,d) for d in range(1,m-1)]
        for p in (2,3,32003):
            got=betti(m,n,p); assert got==want,(m,n,p,got,want)
        print(m,n,want,flush=True)
for N in range(3,9):
    for p in (2,3,5,32003):
        assert [E(N,q,p) for q in range(N+1)]==[0]*(N-1)+[N,2],(N,p)
print("pencil ok")
for m in range(6,80):       # proof's Step 5 against the conjecture, coefficientwise
    e=m-3
    for n in range(4,m-1):
        b2=lambda p:(n-1)*C(m-n-2,p-n+2)+2*C(m-n-2,p-n+1)
        h=lambda j:(-1)**j*(C(e,j)-e*C(e,j-1)+2*C(e,j-2))  # coeff t^j of (1+et+2t^2)(1-t)^e
        for d in range(1,m+3):
            # t^{d+1}: (-1)^d b1(d) + (-1)^{d-1} b2(d-1)
            b1=(-1)**d*h(d+1)+(b2(d-1) if d>1 else 0)
            assert b1>=0 and b1+b2(d)==conj(m,n,d),(m,n,d)
print("formula ok m<80")
