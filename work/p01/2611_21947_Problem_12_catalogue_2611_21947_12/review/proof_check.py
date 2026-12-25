"""Independent test of the main lemma and of its flag construction on finite sets V in Z^N
(lifted points (1,x), or arc vectors of acyclic digraphs).  Determinants and ranks are exact
(integer); only the choice of the functionals h uses a floating-point LP."""
import itertools, random
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
random.seed(12)

def det(M):
    M=[list(map(int,r)) for r in M]; n=len(M); s=1; p=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]: M[k],M[i]=M[i],M[k]; s=-s; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//p
        p=M[k][k]
    return s*M[-1][-1]

def rank(rows):
    A=[[Fraction(int(x)) for x in r] for r in rows]; r=0
    for c in range(len(A[0])):
        q=next((i for i in range(r,len(A)) if A[i][c]),None)
        if q is None: continue
        A[r],A[q]=A[q],A[r]
        for i in range(r+1,len(A)):
            f=A[i][c]/A[r][c]
            A[i]=[a-f*b for a,b in zip(A[i],A[r])]
        r+=1
        if r==len(A): break
    return r

def functional(F,U,N):
    """h = 0 on F, h >= 1 on U, or None"""
    r=linprog(np.zeros(N),A_ub=-np.array(U,float),b_ub=-np.ones(len(U)),
              A_eq=np.array(F,float) if F else None,b_eq=np.zeros(len(F)) if F else None,
              bounds=[(None,None)]*N,method="highs")
    return r.x if r.status==0 else None

def maximal(V,N):
    d={B:abs(det([V[i] for i in B])) for B in itertools.combinations(range(len(V)),N)}
    M=max(d.values())
    return M,[set(B) for B in d if d[B]==M and M>0]

def good_index(V,B,M):
    """members j of B with L_j(y) != -1 on V  (det of B with j replaced by y, relative sign)"""
    B=sorted(B); P=[V[i] for i in B]; d=det(P); out=[]
    for j in range(len(B)):
        if all(det(P[:j]+[y]+P[j+1:])!=-d for y in V): out.append(B[j])
    return out

def flag(V,N,Bs,h,M):
    I=[]; B=Bs[0]
    for k in range(N-1):
        W=[X for X in Bs if set(I)<=X]
        U=sorted({i for X in W for i in X}-set(I))
        vals={i:float(np.dot(h,V[i])) for i in U}
        assert min(vals.values())>1e-7
        # a generic functional vanishing on F=span(I) is maximal over the classes u/h(u) at an extreme point
        g=np.random.default_rng(k).normal(size=N)
        if I:
            Q,_=np.linalg.qr(np.array([V[i] for i in I],float).T); g=g-Q@(Q.T@g)
        u=max(U,key=lambda i:float(np.dot(g,V[i]))/vals[i])
        I=I+[u]; B=next(X for X in W if u in X)
        U2=sorted({i for X in Bs if set(I)<=X for i in X}-set(I))
        for y in U2: assert rank([V[i] for i in I]+[V[y]])==len(I)+1
        h=functional([V[i] for i in I],[V[i] for i in U2],N)
        assert h is not None,("no functional",V,I)
    j=(set(B)-set(I)).pop()
    assert j in good_index(V,B,M),("end step fails",V,B,j)

stat=Counter()
def run(name,V,N,h0):
    V=[tuple(v) for v in dict.fromkeys(map(tuple,V))]
    if len(V)<N or rank(V)<N: return
    M,Bs=maximal(V,N)
    flag(V,N,Bs,np.array(h0,float),M)
    g=[len(good_index(V,B,M)) for B in Bs]
    assert max(g)>0
    stat[name,"sets"]+=1
    stat[name,"some maximal simplex has NO good index"]+=min(g)==0

for n in (2,3):
    run(f"full cube n={n}",[(1,)+p for p in itertools.product((0,1),repeat=n)],n+1,[1]+[0]*n)
for n,size,reps in((2,6,300),(3,8,400),(4,9,250),(5,9,80)):
    for name,vals in (("0/1",(0,1)),("-1/0/1",(-1,0,1)),("-3..3",range(-3,4))):
        for _ in range(reps):
            V=[(1,)+tuple(random.choice(vals) for _ in range(n)) for _ in range(size)]
            run(f"{name} n={n}",V,n+1,[1]+[0]*n)
# acyclic digraphs: arcs a<b give e_b-e_a, last coordinate dropped; h0 = positive on arcs
for m in (4,5,6):
    for _ in range(200):
        arcs=[a for a in itertools.combinations(range(m),2) if random.random()<.75]
        V=[[(i==b)-(i==a) for i in range(m)][:-1] for a,b in arcs]
        if V: run(f"acyclic digraph {m} vertices",V,m-1,[i-(m-1) for i in range(m-1)])
for k,v in sorted(stat.items()): print(k,v)
# control: without a positive functional the lemma fails (directed triangle)
V=[(1,-1),(0,1),(-1,0)]
M,Bs=maximal(V,2); print("control, directed 3-cycle, good indices:",[good_index(V,B,M) for B in Bs])
