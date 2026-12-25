# facets of C (H-representation), facets of the scaled polar body Q, and small triangulations of C
import itertools, numpy as np
from fractions import Fraction as F
exec(open('vertices.py').read().split("import collections")[0])
def facets(pts):
    S={}
    for t in itertools.combinations(pts,3):
        n=cr(sub(t[1],t[0]),sub(t[2],t[0]))
        if not any(n): continue
        h=[dot(n,sub(x,t[0])) for x in pts]
        if max(h)<=0 or min(h)>=0:
            on=tuple(x for x,y in zip(pts,h) if y==0)
            s=-1 if min(h)>=0 else 1
            S[on]=(tuple(s*x for x in n),s*dot(n,t[0]))
    return S
print("facets of C"); 
for on,(n,c) in facets(P).items(): print([P.index(p) for p in on],[int(x) for x in n],int(c))
print("facets of Q")
for on,(n,c) in facets(W).items(): print([tuple(str(x) for x in p) for p in on],[str(x/c) for x in n])
