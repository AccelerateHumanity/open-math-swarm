# corner tetrahedron, equality lambda=3: enumerate column types, LP-prune
import itertools, numpy as np
from scipy.optimize import linprog
# vars: m1,m2,m3,m0,g1,g2,g3
def lin(e,i,k):
    v=np.zeros(7)
    if e=='+': v[k]=1
    elif e=='-': v[k]=-1
    else: v[4+i]=-1
    return v
cols=list(itertools.product('+-g',repeat=3))
def lp(cs,I0):
    Aeq=[np.r_[1,1,1,1,0,0,0.]];beq=[1.];A=[];b=[]
    for i,c in enumerate(cs):
        s=sum(lin(e,i,k) for k,e in enumerate(c)); m0=np.eye(7)[3]
        if i in I0: Aeq.append(s+m0);beq.append(0)
        else:
            A+= [s-m0,-s-m0]; b+=[0,0]; Aeq.append(np.eye(7)[4+i]);beq.append(0)
        for k,e in enumerate(c):
            if e in '-g': A.append(np.eye(7)[4+i]-np.eye(7)[k]);b.append(0)
    r=linprog(np.zeros(7),A_ub=np.array(A) if A else None,b_ub=b if A else None,A_eq=np.array(Aeq),b_eq=beq,bounds=[(1/6,None)]*4+[(0,None)]*3)
    return r.status==0
def signs(c,on): return [1 if e=='+' else -1 if e=='-' else (-1 if on else 0) for e in c]
def orth(a,b):
    p=[x*y for x,y in zip(a,b)]
    return (min(p)<0<max(p)) or not any(p)
seen=set();tot=0
for size in (1,2,3):
    I0=set(range(size)); out=[]
    for cs in itertools.product(cols,repeat=3):
        S=[signs(c,i in I0) for i,c in enumerate(cs)]
        if not all(any(s) for s in S): continue
        if not all(orth(S[a],S[b]) for a,b in ((0,1),(0,2),(1,2))): continue
        # row must be nonzero in w
        if any(all(cs[i][k]=='g' for i in range(3)) for k in range(3)): continue
        key=min(tuple(sorted((i not in I0,)+tuple(c[p] for p in P) for i,c in enumerate(cs))) for P in itertools.permutations(range(3)))
        if (size,key) in seen: continue
        seen.add((size,key))
        if lp(cs,I0): out.append(cs)
    print(size,len(out)); [print('  ',[''.join(c) for c in cs]) for cs in out]
