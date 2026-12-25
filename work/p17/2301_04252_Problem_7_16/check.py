"""Brute-force check of the relations ~_k on all semigroups of order <= 3 and on Z/3^m."""
from itertools import product
R=range
def natconj(M,n):
    r={(a,a) for a in R(n)}
    for a,b,g,h in product(R(n),repeat=4):
        if M[a][g]==M[g][b] and M[b][h]==M[h][a] and M[M[h][a]][g]==b and M[M[g][b]][h]==a: r.add((a,b))
    return r
def power(M,a,k):
    x=a
    for _ in R(k-1): x=M[x][a]
    return x
def C(M,a,k): return power(M,a,k)==power(M,a,k+1)!=power(M,a,k-1)
def rel(M,n,k,N):
    return {(a,b) for a in R(n) for b in R(n) if (a,b) in N or (C(M,a,k) and C(M,b,k) and (power(M,a,k),power(M,b,k)) in N)}
def equiv(r,n):
    return all((b,a) in r for a,b in r) and all((a,c) in r for a,b in r for c in R(n) if (b,c) in r)
cnt=0
for n in (1,2,3):
    for t in product(R(n),repeat=n*n):
        M=[t[i*n:i*n+n] for i in R(n)]
        if all(M[M[a][b]][c]==M[a][M[b][c]] for a in R(n) for b in R(n) for c in R(n)):
            cnt+=1; N=natconj(M,n); assert equiv(N,n)
            for k in (2,3,4): assert equiv(rel(M,n,k,N),n)
for m in (2,3):
    n=3**m; M=[[a*b%n for b in R(n)] for a in R(n)]; N=natconj(M,n)
    assert len(N)==n
    assert [k for k in R(2,7) if (3,n-3) in rel(M,n,k,N)]==[m]
print("ok",cnt,"semigroup tables")
