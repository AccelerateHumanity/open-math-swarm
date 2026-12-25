# F(n,k)=u prod G(u+x_i)/G(1+u-x_i) * prod_{i<j} G(1-x_i-x_j)/G(1-sum x), u=k+tu n+u0, x_i=t_i n+x0_i
import itertools, math
from fractions import Fraction as Q
from collections import Counter
rng=[Q(i,2) for i in range(-4,5)]
D=24
forms=[]
for i in range(4):
    v=[0]*5; v[0]=1; v[1+i]=1; forms.append((tuple(v),0,1))
    v=[0]*5; v[0]=1; v[1+i]=-1; forms.append((tuple(v),1,-1))
for i in range(4):
    for j in range(i):
        v=[0]*5; v[1+i]=-1; v[1+j]=-1; forms.append((tuple(v),1,1))
forms.append(((0,-1,-1,-1,-1),1,-1))
import numpy as np
target=Counter({4:1,12:1,20:1}); target[0]-=3
rep=np.zeros(D,int)
for a,b in target.items(): rep[a]=b
seen=0
for t in itertools.product(rng,repeat=5):
    if t[0]<0 or list(t[1:])!=sorted(t[1:]): continue
    sl=[]
    ok=True;lg=0.0
    for v,c,s in forms:
        m=sum(a*b for a,b in zip(v,t))
        if m.denominator!=1: ok=False;break
        m=int(m)
        if m<0: m=-m; ss=-s; neg=1
        else: ss=s; neg=0
        sl.append((m,ss,neg))
        if m: lg+=ss*m*math.log(m)
    if not ok or abs(abs(lg)-math.log(64/27))>1e-9: continue
    sg=1 if lg<0 else -1   # orientation: rate 27/64 as n->+inf or n->-inf
    # offsets mod 1 in units 1/D : u0,x_i with u0 +- x_i arbitrary, brute force
    r=np.arange(D)
    sols=[]
    # constrain: iterate all 5 offsets (vectorised on last 2)
    A,B=np.meshgrid(r,r,indexing='ij'); A=A.ravel();B=B.ravel()
    good_any=[]
    for o in itertools.product(range(D),repeat=3):
        vals=[np.full(A.shape,o[0]),np.full(A.shape,o[1]),np.full(A.shape,o[2]),A,B]
        cnt=np.zeros((A.size,D),int); valid=np.ones(A.size,bool)
        for (v,c,s),(m,ss,neg) in zip(forms,sl):
            if m==0: continue
            off=sum(a*b for a,b in zip(v,vals))
            if neg: off=-off
            valid&=(off%m==0) if m>1 else True   # (off+iD)/m on the grid (coarse)
            if not valid.any(): break
            for i in range(m):
                np.add.at(cnt,(np.arange(A.size),((off+i*D)//m)%D),ss)
        if not valid.any(): continue
        g=valid&((cnt*1==rep*1).all(1) if sg==1 else (cnt[:,(-r)%D]==-rep).all(1))
        for q in np.nonzero(g)[0]: good_any.append(o+(int(A[q]),int(B[q])))
    print([str(z) for z in t],'dir',sg,len(good_any),good_any[:12],flush=True)
