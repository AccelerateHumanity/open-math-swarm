# Independent check: enumerate convex lattice polygons in B_R by walking strictly convex vertex chains
# from the lexicographically smallest vertex; classify by a canonical form built differently from kappa_small.py
# (Hermite normal form of the vertex-difference matrix, over all starts and both orientations).
import sys
sys.setrecursionlimit(10000)
def cr(a,b): return a[0]*b[1]-a[1]*b[0]
def hnf(cols):
    # row HNF under left GL(2,Z) of the 2 x n matrix (unique representative)
    r=[c[0] for c in cols]; s=[c[1] for c in cols]
    j=0
    while r[j]==0 and s[j]==0: j+=1
    while s[j]:
        q=r[j]//s[j]; r,s=s,[x-q*y for x,y in zip(r,s)]
    if r[j]<0: r=[-x for x in r]
    k=j+1
    while s[k]==0: k+=1
    if s[k]<0: s=[-x for x in s]
    q=r[k]//s[k]; r=[x-q*y for x,y in zip(r,s)]
    return tuple(r+s)
def canon(V):
    n=len(V); b=None
    for W in (V,V[::-1]):
        for i in range(n):
            o=W[i]
            t=hnf([(W[(i+j)%n][0]-o[0],W[(i+j)%n][1]-o[1]) for j in range(1,n)])
            if b is None or t<b: b=t
    return (n,b)
def run(R):
    P=sorted((x,y) for x in range(-R,R+1) for y in range(-R,R+1) if x*x+y*y<=R*R)
    N=0;C=set()
    for s in P:
        Q=[p for p in P if p>s]
        def rec(ch):
            nonlocal N
            a=ch[-1]; d=(a[0]-ch[-2][0],a[1]-ch[-2][1]); f=(ch[1][0]-s[0],ch[1][1]-s[1])
            back=(s[0]-a[0],s[1]-a[1])
            if len(ch)>2 and cr(d,back)>0 and cr(back,f)>0:
                N+=1; C.add(canon(ch))
            for q in Q:
                e=(q[0]-a[0],q[1]-a[1])
                if cr(d,e)>0 and cr(f,(q[0]-s[0],q[1]-s[1]))>0 and cr((a[0]-s[0],a[1]-s[1]),(q[0]-s[0],q[1]-s[1]))>0:
                    rec(ch+[q])
        for q in Q: rec([s,q])
    print("R",R,"N",N,"kappa",len(C),flush=True)
for R in map(int,sys.argv[1:]): run(R)
