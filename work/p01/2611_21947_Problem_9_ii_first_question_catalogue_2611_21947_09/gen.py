# exact integer facets of the rational antiprism A (coordinates scaled by 10000, z in {-5000,5000})
from itertools import combinations
from fractions import Fraction
P=7071
V=[(10000,0,-5000),(0,10000,-5000),(-10000,0,-5000),(0,-10000,-5000),(P,P,5000),(-P,P,5000),(-P,-P,5000),(P,-P,5000)]
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cr(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
from math import gcd
F=set()
for a,b,c in combinations(V,3):
    n=cr(sub(b,a),sub(c,a))
    if n==(0,0,0): continue
    s=[dot(n,v)-dot(n,a) for v in V]
    if all(x<=0 for x in s) or all(x>=0 for x in s):
        if all(x>=0 for x in s): n=tuple(-x for x in n)
        g=0
        for x in n: g=gcd(g,abs(x))
        n=tuple(x//g for x in n); F.add((n,dot(n,a)))
F=sorted(F); print(len(F))
for n,b in F: print(*n,b); assert b>0
