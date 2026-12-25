# Independent recheck of both examples, following solution.lean.
# Maps N->N in example 1 are residue-class affine: value on n = 4k+r is c*k+d, stored as
# exact data ((c0,d0),...,(c3,d3)), so identities are proved for all n, not sampled.
from itertools import product
aff = lambda f: tuple((f(4+r)-f(r), f(r)) for r in range(4))
a = lambda n: 4*n
s = lambda n: 2*n
b = lambda n: n//2 if n % 4 == 0 else 2*n+1
# b(a(s(n))) = b(8n): 8n = 4*(2n) is in class 0, where b(4k)=2k, so it is 2*(2n)=4n
assert aff(b) == ((2,0),(8,3),(8,5),(8,7))
c, d = aff(b)[0]
assert (c*2, d) == (4, 0)            # coefficient of n and constant: b(8n) = 4n = a(n)
# injective: images of classes are 2k ; 8k+3 ; 8k+5 ; 8k+7: disjoint (parity, mod 8), slopes > 0
assert len({d % 8 for c, d in aff(b)[1:]}) == 3 and all(d % 2 for c, d in aff(b)[1:])
# 1 is missed: 2k is even, others are >= 3
assert all(d >= 3 for c, d in aff(b)[1:])
assert b(a(1)) == 2 and 2 % 4 != 0   # ba not in aS^1: values of a, ay are in 4N
for n in range(20000): assert b(a(s(n))) == a(n)

# Example 2. M = <su,pr> inside maps N->N: each element is n -> max(n-j,0)+i, i.e. (i,j).
def m(u, v):                          # u after v
    f = lambda n: max(max(n-v[1],0)+v[0]-u[1],0)+u[0]
    N = u[1]+v[1]+v[0]+5              # f is n -> max(n-J,0)+I; read off I and J
    I = f(0); J = N-(f(N)-I)
    assert all(f(n) == max(n-J,0)+I for n in range(2*N))
    return (I, J)
def t(u, v):
    if u[0] == v[0]: return (u[0], u[1]+v[1])
    return u if u[0] == 'y' else v
def P(*l):
    r = l[0]
    for z in l[1:]: r = (m(r[0], z[0]), t(r[1], z[1]))
    return r
one, su, pr = (0,0), (1,0), (0,1)
e = m(su, pr)
assert m(pr, su) == one and e != one
x, y = ('x',1), ('y',1)
A, B, g, h, st = (e,y), (one,y), (su,x), (pr,x), (e,x)
assert P(A,g)==P(g,B) and P(B,h)==P(h,A) and P(h,A,g)==B and P(g,B,h)==A
assert P(st,A)==A==P(st,B) and P(A,st)==A==P(B,st) and A!=B
E = [(c,i) for c in 'xy' for i in range(1,6)]
assert all(t(t(p,q),r)==t(p,t(q,r)) and t(p,q)==t(q,p) for p,q,r in product(E,repeat=3))
assert all(t(p,p)==(p[0],2*p[1]) for p in E)
print("ok")
