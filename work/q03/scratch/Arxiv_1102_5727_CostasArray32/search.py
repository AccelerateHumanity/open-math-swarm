# Structured search: Welch / Lempel-Golomb arrays of nearby orders, then sequences of
# corner-dot removals and additions (in all 8 dihedral orientations), looking for order 32.
import itertools, sys
def is_costas(p):
    n=len(p)
    for d in range(1,n):
        s=set()
        for i in range(n-d):
            v=p[i+d]-p[i]
            if v in s: return False
            s.add(v)
    return True
def dihedral(p):
    n=len(p); out=set()
    q=tuple(p)
    for _ in range(4):
        out.add(q); out.add(q[::-1])
        # rotate 90: inverse then reverse
        inv=[0]*n
        for i,x in enumerate(q): inv[x]=i
        q=tuple(inv[::-1])
    return out
def canon(p): return min(dihedral(p))
def remove_corner(p):
    # if p[0]==0 remove it (corner dot at (0,0)); use dihedral to cover other corners
    if p and p[0]==0: return tuple(x-1 for x in p[1:])
    return None
def add_corner(p):
    q=(0,)+tuple(x+1 for x in p)
    return q if is_costas(q) else None
def gf_prime(p):
    return p
# finite fields GF(q) for q prime or 2^5
def field(q):
    if q==32:
        # GF(32) via x^5+x^2+1
        def mul(a,b):
            r=0
            while b:
                if b&1: r^=a
                b>>=1; a<<=1
                if a&32: a^=0b100101
            return r
        add=lambda a,b:a^b
    else:
        mul=lambda a,b:a*b%q; add=lambda a,b:(a+b)%q
    elems=list(range(q))
    prims=[]
    for g in range(1,q):
        x=1; seen=set()
        for _ in range(q-1):
            x=mul(x,g); seen.add(x)
        if len(seen)==q-1: prims.append(g)
    return mul,add,prims
def golomb(q):
    mul,add,prims=field(q)
    res=set()
    for a in prims:
        loga={}; x=1
        for i in range(1,q): x=mul(x,a); loga[x]=i
        for b in prims:
            logb={}; y=1
            for j in range(1,q): y=mul(y,b); logb[y]=j
            # alpha^i + beta^j = 1, i,j in 1..q-2
            perm=[None]*(q-2)
            pw=1
            for i in range(1,q-1):
                pw=mul(pw,a)
                t=add(1,pw) if q==32 else (1-pw)%q
                perm[i-1]=logb[t]-1
            assert sorted(perm)==list(range(q-2))
            res.add(tuple(perm))
    return res
def welch(p):
    mul,add,prims=field(p)
    res=set()
    for g in prims:
        base=[]; x=1
        for i in range(p-1):
            base.append(x-1); x=mul(x,g)
        for c in range(p-1):
            res.add(tuple(base[(i+c)%(p-1)] for i in range(p-1)))
    return res
seeds=set()
for q in [29,31,32,37]:
    for s in golomb(q): seeds.add(s)
for p in [29,31,37]:
    for s in welch(p): seeds.add(s)
assert all(is_costas(s) for s in seeds)
print("seeds",len(seeds),sorted(set(len(s) for s in seeds)),flush=True)
# BFS with corner removals and additions up to total 6 operations, orders in 27..37
frontier={canon(s) for s in seeds}; seen=set(frontier)
found=[]
byorder={}
for depth in range(6):
    new=set()
    for p in frontier:
        for q in dihedral(p):
            r=remove_corner(q)
            if r is not None and len(r)>=27:
                c=canon(r)
                if c not in seen: seen.add(c); new.add(c)
            if len(q)<=36:
                a=add_corner(q)
                if a is not None:
                    c=canon(a)
                    if c not in seen: seen.add(c); new.add(c)
    frontier=new
    for p in new:
        byorder[len(p)]=byorder.get(len(p),0)+1
        if len(p) in (32,33): found.append(p)
    print("depth",depth+1,"new",len(new),dict(sorted(byorder.items())),flush=True)
print("FOUND order 32/33:",found)
