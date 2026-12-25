"""Brute-force check of both counterexample families, straight from the paper's definitions.
A: G={(1,a,ma)}<U(3), S = N\\{1}.   B: G=U(3)xC, with C embedded by a->(1,a,ma); S = M\\{(1,1)}.
Elements are matrices truncated to max entry <= B; every factor of a matrix in U(n,N) is
entrywise bounded by the product, so decomposability inside the box is exact."""
import itertools
def matmul(x,y):
    n=len(x); return tuple(tuple(sum(x[i][k]*y[k][j] for k in range(n)) for j in range(n)) for i in range(n))
def A(a,m): return ((1,a,m*a),(0,1,0),(0,0,1))
def Bm(p,q,r,a,m):
    X=[[int(i==j) for j in range(6)] for i in range(6)]
    X[0][1],X[1][2],X[0][2]=p,q,r; X[3][4],X[3][5]=a,m*a
    return tuple(map(tuple,X))
mx=lambda x:max(map(max,x))
def invariants(M,hole):
    one=min(M,key=lambda x:sum(map(sum,x))); S=[x for x in M if x!=hole]
    r=mx(hole)+1                      # single hole: least k with U_k cap M in S
    n=len({one}|{x for x in S if mx(x)<r})
    T=[x for x in S if x!=one]; Ts=set(T)
    prods=set()
    for x in T:
        for y in T:
            if all(x[i][j]+y[i][j]-(i==j)<=B for i in range(len(x)) for j in range(len(x))):
                prods.add(matmul(x,y))
    gens=[x for x in T if x not in prods]
    return r,n,len(gens),max(map(mx,gens))
for m in range(1,9):
    B=5*m; M=[A(a,m) for a in range(6)]
    r,n,e,g=invariants(M,A(1,m)); print("A m=%d r=%d n=%d e=%d  d*c=%d  e*n=%d  holds=%s"%(m,r,n,e,r,e*n,r<=e*n))
# B: generators are computed with coordinates p,q,r<=3, a<=4 (e does not depend on m), n by direct count
def B_e():
    E=[t for t in itertools.product(range(4),range(4),range(4),range(5))]
    S={t for t in E if t not in((0,0,0,0),(0,0,0,1))}
    mul=lambda s,t:(s[0]+t[0],s[1]+t[1],s[2]+t[2]+s[0]*t[1],s[3]+t[3])
    P={mul(s,t) for s in S for t in S}
    return sorted(S-P)
g=B_e(); print("B generators",g)
for m in range(1,8):
    r=m+1; M=[(p,q,c,a) for p in range(r) for q in range(r) for c in range(r) for a in range(r) if m*a<r]
    n=len([t for t in M if t!=(0,0,0,1)])
    assert mx(Bm(0,0,0,1,m))==m
    print("B m=%d r=%d n=%d e=%d  d*c=%d  e*n=%d  holds=%s"%(m,r,n,len(g),4*r**4,len(g)*n,4*r**4<=len(g)*n))
