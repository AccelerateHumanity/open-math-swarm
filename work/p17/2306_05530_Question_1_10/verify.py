"""Checks from the paper's definitions, with explicit matrices (exact integers).
1. Lower bound: G = closure of the Jordan block J_n, M = {J_n^a : a in N}, holes 1,3,..,2g-1.
2. Upper bound: |{x in M : max entry < k}| <= k^d for some subgroups (this bounds g+1 when r = k)."""
from math import comb
from itertools import product
def mul(x,y):
    n=len(x); return tuple(tuple(sum(x[i][k]*y[k][j] for k in range(n)) for j in range(n)) for i in range(n))
mx=lambda x:max(map(max,x))
for n in (2,3,4,5):
    J=tuple(tuple(int(j in(i,i+1)) for j in range(n)) for i in range(n))
    one=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
    P=[one]
    for _ in range(40): P.append(mul(P[-1],J))
    assert all(P[a][i][j]==(comb(a,j-i) if j>=i else 0) for a in range(41) for i in range(n) for j in range(n))
    row=[]
    for g in range(1,9):
        H=set(range(1,2*g,2)); S=[a for a in range(41) if a not in H]
        assert all(a+b not in H for a in S for b in S)
        r=1
        while any(a and mx(P[a])>=r for a in H): r+=1
        row.append((g,r,"ok" if r//2<=g else "FAILS"))
    print("n=%d (g,r):"%n,row)
def count(k,n,test):   # unitriangular matrices with entries in [0,k-1] satisfying test
    pos=[(i,j) for i in range(n) for j in range(i+1,n)]
    return sum(1 for v in product(range(k),repeat=len(pos)) if test(dict(zip(pos,v))))
G={"U3 (d=3)":(3,3,lambda x:True),
 "Example 1.2 (d=2)":(3,2,lambda x:x[0,1]==x[1,2]),
 "Jordan 3 (d=1)":(3,1,lambda x:x[0,1]==x[1,2] and 2*x[0,2]==x[0,1]*(x[0,1]-1)),
 "x12=2x23 (d=2)":(3,2,lambda x:x[0,1]==2*x[1,2]),
 "x13=x12+x23, x14=2x24.. abelian (d=2)":(4,2,lambda x:x[0,1]==0 and x[2,3]==0 and x[0,3]==x[0,2]+x[1,3] and x[1,2]==0),
 "Toeplitz 4 (d=3)":(4,3,lambda x:x[0,1]==x[1,2]==x[2,3] and x[0,2]==x[1,3])}
for name,(n,d,t) in G.items():
    c=[(k,count(k,n,t),k**d) for k in range(2,6)]
    assert all(a<=b for _,a,b in c); print(name,c)
