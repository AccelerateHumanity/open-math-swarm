from fractions import Fraction as F
from itertools import permutations, chain, combinations
from math import factorial as f
from dp import run
from J import st
import collections
k=4
reps=[A for A in permutations(range(1,5)) if A<=tuple(5-x for x in A)]
W={A:collections.Counter() for A in reps} # (A,e,d,last) counts; e=0 => pairs
for L in range(5,11):
    for w in permutations(range(L)):
        win=None
        a=st(w[:4])
        z=st(w[-4:])
        for A in (a,(a[1],a[2],a[3],a[0]),):   # a is A, or a is R(A) => A = a2..ak a1
            B=(A[3],)+A[:3]
            if A not in W or z not in(A,B): continue
            Y='A' if z==A else 'B'
            D=L-4
            if D<=3: W[A][(0,D,Y)]+=1
            for d in range(1,4):
                e=D-d
                if 1<=e<=3 and st(w[e:e+4]) in (A,B): W[A][(e,d,Y)]+=1
for A in reps:
    # ratio constant
    r,al=run(A,12); best=None
    for s in range(4,12):
        u=F(sum(r[s]),f(s))
        for i in range(1000,1200):
            l=F(i,1000)
            if l*(1-u*l**(s-1))>=1 and all(F(al[m-1]*m,al[m])<=l for m in range(4,s+1)):
                if best is None or l<best[0]: best=(l,s)
                break
    res=[]
    for lam in (F(8,7),best[0]):
        opts=[]
        for r_ in range(1,4):
            for Sx in combinations((1,2,3),r_):
                t=[F(0)]*7
                for d in (1,2,3):
                    t[d]-=F(W[A][(0,d,'B')]*24,f(4+d))
                    if d in Sx:
                        t[d]+=F(W[A][(0,d,'A')]*24,f(4+d))
                        for e in (1,2,3): t[d+e]-=F(W[A][(e,d,'A')]*24,f(4+d+e))
                v=sum(c*(1 if c>0 else lam**(i-1)) for i,c in enumerate(t) if i)
                opts.append((float(v),Sx))
        res.append(max(opts))
    print(A,float(best[0]),best[1],res)
