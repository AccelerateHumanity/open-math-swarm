"""The example itself for n=7..14 (rational and mod p b1, all splits), and the arithmetic lemma for n=7..60."""
from itertools import combinations
import sympy
def rank(rows,p):
    piv={}
    for r in rows:
        r={k:v%p for k,v in r.items() if v%p}
        while r:
            c=min(r)
            if c not in piv:
                iv=pow(r[c],-1,p); piv[c]={k:v*iv%p for k,v in r.items()}; break
            f=r[c]
            for k,v in piv[c].items():
                w=(r.get(k,0)-f*v)%p
                if w: r[k]=w
                else: r.pop(k,None)
    return len(piv)
for n in range(7,15):
    D={(0,1),(0,2),(1,2),(0,4)}|{(3,j) for j in range(4,n)}
    assert len(D)==n
    E=[e for e in combinations(range(n),2) if e not in D]; S=set(E)
    T=[t for t in combinations(range(n),3) if all(x in S for x in combinations(t,2))]
    d1=[{i:-1,j:1} for i,j in E]; d2=[{(j,k):1,(i,k):-1,(i,j):1} for i,j,k in T]
    out=[len(E)-rank(d1,p)-rank(d2,p) for p in (2,3,5,7,1000003)]
    Q=None
    if n<=9:
        ix={e:i for i,e in enumerate(E)}
        M=sympy.zeros(len(T),len(E))
        for a,r in enumerate(d2):
            for e,v in r.items(): M[a,ix[e]]=v
        Q=len(E)-(n-1)-M.rank()
    N3=[j for j in range(n) if (min(3,j),max(3,j)) in S]
    split=any(all((min(a,b),max(a,b)) in S for a in range(n) if A>>a&1 for b in range(n) if not A>>b&1) for A in range(1,2**(n-1)))
    print(n,"m",len(E),"4m>=n^2",4*len(E)>=n*n,"b1 mod p",out,"rational",Q,"N(3)",N3,"split",split)
for n in range(6,61):
    w=[(p,x,y) for p in range(1,n) for x in range(p) for y in range(n-p) if x*y>2 and 2*p*x-x*(x+1)+2*(n-p)*y-y*(y+1)<=2*n]
    if w: print("arithmetic lemma fails at n =",n,w)
print("arithmetic lemma checked for n = 7..60")
