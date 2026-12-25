"""Sanity checks (not part of the proof).
(1) products of H_i = R_{0^(i-1)} form a Z-basis of NSym in degree d (determinant +-1), using R_s R_t = R_{s0t}+R_{s1t}.
(2) the lifting formula of Lemma 1 in a nonabelian example: F(X^I) = pointed maps X^I -> S_3."""
import itertools, random
from sympy import Matrix
def mul(a,b):
    r={}
    for s,x in a.items():
        for t,y in b.items():
            for c in '01':
                r[s+c+t]=r.get(s+c+t,0)+x*y
    return r
def comps(d):
    if d==0: yield (); return
    for i in range(1,d+1):
        for c in comps(d-i): yield (i,)+c
for d in range(1,8):
    basis=[''.join(p) for p in itertools.product('01',repeat=d-1)]
    M=[]
    for c in comps(d):
        r={'0'*(c[0]-1):1}
        for i in c[1:]: r=mul(r,{'0'*(i-1):1})
        M.append([r.get(b,0) for b in basis])
    det=Matrix(M).det(); print('degree',d,'det',det); assert abs(det)==1
G=list(itertools.permutations(range(3)))
m_=lambda a,b: tuple(a[b[i]] for i in range(3))
def inv(a):
    r=[0]*3
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
e=(0,1,2)
for m in (2,3,4):
    pts=list(itertools.product(range(3 if m<4 else 2),repeat=m)); fat=[p for p in pts if 0 in p]
    for _ in range(200):
        E={p:random.choice(G) for p in fat}; E[(0,)*m]=e
        L={p:e for p in pts}
        for j in range(m):
            pr=lambda p: p[:j]+(0,)+p[j+1:]
            L={p:m_(L[p],m_(inv(L[pr(p)]),E[pr(p)])) for p in pts}
        assert all(L[p]==E[p] for p in fat)
print('lifting formula ok')
