# For every exponent vector: is the pair (A_abcd, B_{2-a,..}) nonnegative, over all ordered triples of distinct primes in a small box?
# Independent of the Lean file: polynomials are built from rational forms prod (1-x^n)^e with integer arithmetic.
import itertools
from collections import defaultdict
P=[2,3,5,7,11,13]; LIM=1500
def fac(n,ps): # phi_n (n>1 squarefree) as exponents of (1-x^d)
    r={1:1}
    for p in ps:
        r2=defaultdict(int)
        for d,e in r.items(): r2[d*p]+=e; r2[d]-=e
        r=r2
    return r
def poly(fs):
    E=defaultdict(int); 
    for ps,m in fs:
        for d,e in fac(0,ps).items(): E[d]+=e*m
    deg=sum(d*e for d,e in E.items()); assert sum(E.values())==0
    c=[0]*(deg+1); c[0]=1
    for d,e in E.items():
        for _ in range(e):
            for i in range(deg,d-1,-1): c[i]-=c[i-d]
        for _ in range(-e):
            for i in range(d,deg+1): c[i]+=c[i-d]
    assert c==c[::-1] and c[0]==1
    return c
V=list(itertools.product(range(3),repeat=4))
cor=lambda v:v[0]+v[1]+v[2]>4+v[3] or 6-sum(v[:3])>4-v[3]
T={(2,0,0,0),(2,1,0,1),(2,0,1,1),(2,1,1,1),(2,1,1,2),(2,2,0,2),(2,2,1,2),(2,0,2,2),(2,1,2,2),(2,2,2,2),(1,1,1,1)}
R=[v for v in V if not cor(v)]
print("excluded",81-len(R),"remaining",len(R),"minus Table 2:",len(set(R)-T),"Table 2 within remaining:",T<=set(R))
trip=[t for t in itertools.permutations(P,3) if t[0]*t[1]*t[2]<=LIM]
good=defaultdict(list)
for p,q,r in trip:
  for v in V:
    a,b,c,d=v
    A=poly([((p,),2),((q,),2),((p,q),a),((p,r),b),((q,r),c),((p,q,r),d)])
    B=poly([((r,),2),((p,q),2-a),((p,r),2-b),((q,r),2-c),((p,q,r),2-d)])
    assert sum(A)==(p*q)**2 and sum(B)==r*r
    ok=min(A)>=0 and min(B)>=0
    if ok: good[v].append((p,q,r))
    if ok and cor(v): print("Cor 6.3 violated",v,(p,q,r))
    if v==(2,2,1,1) and (p,q,r)==(2,3,7): print("A",A,"\nB",B)
print("triples",len(trip))
for v in V:
    if good[v]: print(v,"Table2" if v in T else "NOT in Table 2",len(good[v]),"ALL" if len(good[v])==len(trip) else good[v])
