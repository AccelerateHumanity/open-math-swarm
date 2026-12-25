"""Literal evaluation of the Lean definitions Avoids132, AdjBounded, A (0-indexed)
against the paper's definition (1-indexed), and the paper's formulas for m=1, 2, m>=n-1."""
from itertools import permutations, combinations
from math import comb
def lean(m,n):
    return sum(1 for p in permutations(range(n))
      if all(abs(p[i+1]-p[i])<=m for i in range(n) if i+1<n)
      and not any(p[i]<p[k]<p[j] for i,j,k in combinations(range(n),3)))
def paper(m,n):
    c=0
    for p in permutations(range(1,n+1)):
        q=(None,)+p
        if any(abs(q[i+1]-q[i])>m for i in range(1,n)): continue
        if any(q[i]<q[k] and q[k]<q[j] for i in range(1,n+1) for j in range(i+1,n+1) for k in range(j+1,n+1)): continue
        c+=1
    return c
N=8
T={m:[lean(m,n) for n in range(N+1)] for m in range(0,6)}
for m in T: print(m,T[m])
assert all(paper(m,n)==T[m][n] for m in range(1,6) for n in range(1,8))
assert all(T[1][n]==2 for n in range(2,N+1))
a=T[2]
assert all(a[n]==3*a[n-1]-3*a[n-2]+2*a[n-3]-2*a[n-4]+a[n-5] for n in range(7,N+1))
assert all(T[m][n]==comb(2*n,n)//(n+1) for m in T for n in range(1,N+1) if m>=n-1)
print("ok")
