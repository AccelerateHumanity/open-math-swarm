"""Independent recheck of the steps of the proof (written from the statement, not from simulate.py).
Exact rational arithmetic for the laws, random configurations for the pathwise steps."""
from fractions import Fraction as F
from itertools import product
import random, math
import numpy as np
PAR=[(F(4,5),F(7,10),F(19,20)),(F(11,20),F(1,2),F(14,25)),(F(9,10),F(3,10),F(1)),(F(3,5),F(3,5),F(3,5))]
def field_step(d,pr):
    a,b,g=pr; out={}
    for v,p in d.items():
        part={():p}
        for j in range(len(v)+1):
            l=v[j-1] if j>0 else 0; r=v[j] if j<len(v) else 0
            q=[F(0),b,a,g][2*l+r]; new={}
            for t,s in part.items():
                if q: new[t+(1,)]=new.get(t+(1,),0)+s*q
                if q!=1: new[t+(0,)]=new.get(t+(0,),0)+s*(1-q)
            part=new
        for t,s in part.items(): out[t]=out.get(t,0)+s
    return out
def marks(pr):
    a,b,g=pr; return {(1,1):a+b-g,(1,0):g-b,(0,1):g-a,(0,0):1-g}
def mark_step(d,pr):   # sum over actual mark configurations
    m=marks(pr); out={}
    for v,p in d.items():
        L=len(v)+1
        for w in product(m.items(),repeat=L):
            s=p
            for _,q in w: s*=q
            if s==0: continue
            t=tuple(int((w[j][0][0] and j>0 and v[j-1]) or (w[j][0][1] and j<len(v) and v[j])) for j in range(L))
            out[t]=out.get(t,0)+s
    return out
def shrink(d,pr):  # window [A,B] of level m -> window [A+1,B] of level m+1
    a,b,g=pr; out={}
    for v,p in d.items():
        part={():p}
        for j in range(1,len(v)):
            q=[F(0),b,a,g][2*v[j-1]+v[j]]; new={}
            for t,s in part.items():
                if q: new[t+(1,)]=new.get(t+(1,),0)+s*q
                if q!=1: new[t+(0,)]=new.get(t+(0,),0)+s*(1-q)
            part=new
        for t,s in part.items(): out[t]=out.get(t,0)+s
    return out
def full(n,width,pr):
    d={(1,)*(width+n):F(1)}
    for _ in range(n): d=shrink(d,pr)
    return d
def edge(n,pr):       # law of R_n from (-inf,0]
    d={tuple(1 if x<=0 else 0 for x in range(-n,n+1)):F(1)}
    for _ in range(n): d=shrink(d,pr)   # leaves the window [0,n]
    e=q=F(0)
    for v,p in d.items():
        r=max([x for x in range(n+1) if v[x]],default=0); e+=p*r; q+=p*r*r
    return e,q
for pr in PAR:
    d1=d2={(1,):F(1)}
    for n in range(4):
        d1=field_step(d1,pr); d2=mark_step(d2,pr); assert d1==d2
    rho=[full(n,1,pr).get((1,),F(0)) for n in range(8)]
    assert all(x>=y for x,y in zip(rho,rho[1:]))
    for n in range(1,6):
        d=full(n,6,pr)
        for k in range(1,6):
            pp=sum(p for v,p in d.items() if v[0] and v[k])
            for M in range(1,min(n,k)+1): assert pp<=rho[M]**2
    E={n:edge(n,pr) for n in range(1,6)}
    for m in E:
        for n in E:
            if m+n in E:
                assert E[m+n][0]<=E[m][0]+E[n][0]
                assert E[m+n][1]<=E[m][1]+2*E[m][0]*E[n][0]+E[n][1]
    print([str(x) for x in pr],"exact: law n<=4, rho decreasing n<=7, pair bound, edge inequalities OK",flush=True)
rng=random.Random(5); viol=0; tests=0
def run(S0,w,n,lo,hi):
    S=set(S0)
    for k in range(n):
        S={x for x in range(lo,hi+1) if (w(k,x)[0] and x-1 in S) or (w(k,x)[1] and x in S)}
    return S
for pr in [(.8,.7,.95),(.9,.3,1.),(.55,.5,.56),(.7,.7,.75)]:
    m=marks(pr); K=list(m); W=[max(0,m[k]) for k in K]
    alive=0
    for t in range(1000):
        n=rng.randint(1,22); mm=rng.randint(0,n); lo,hi=-2*n-2,3*n+2
        T={(k,x):rng.choices(K,W)[0] for k in range(n) for x in range(lo,hi+1)}
        w=lambda k,x:T.get((k,x),(0,0))
        A=run([0],w,n,lo,hi)
        # windows are wide enough that sites in [0,n] see the right initial set
        full_=run(range(lo,hi+1),w,n,lo,hi); mi=run(range(lo,1),w,n,lo,hi); pl=run(range(0,hi+1),w,n,lo,hi)
        R=max([x for x in mi if 0<=x<=n],default=0); L=min([x for x in pl if 0<=x<=n],default=n)
        Rm=max([x for x in run(range(lo,1),w,mm,lo,hi) if x>=0],default=0)
        D=max([x for x in run(range(lo-Rm,1),lambda k,x:T.get((mm+k,Rm+x),(0,0)),n-mm,lo-Rm,hi) if x>=0],default=0)
        tests+=1; viol+= R>Rm+D
        if A:
            alive+=1
            viol+= A!={x for x in full_ if L<=x<=R}
            viol+= not(R==max(A) and L==min(A))
            a,v=rng.random(),rng.random()
            N=sum(1 for x in full_ if (1-v)*n<=x<=a*n)
            viol+= abs(len(A)-N)>abs(R-a*n)+abs((n-L)-v*n)+4
    print(pr,"alive",alive,"of 1000, violations so far",viol,flush=True)
# extinction certificate: E Y_{m+n}<=E Y_m E Y_n, so E Y_n<1 for one n gives Y=0 eventually a.s.
# floating point (float64) law over all 2^(n+1) level sets
def meanY(pr,N):
    a,b,g=map(float,pr); p=np.zeros(2); p[1]=1; res=[1.0]
    for n in range(1,N+1):
        # process sites 0..n; state (new bits so far, old bits still needed)
        L=n # old length
        cur={0:p.copy()}
        # recursion: tensor with axes old bits; replace progressively
        t=p.reshape((2,)*L)            # axis i = old site i
        # site n uses old n-1 only as left parent; sites from right to left keep needed axes
        t=np.stack([t*(1-np.array([0,a])),t*np.array([0,a])],axis=-1)  # new site n appended
        for j in range(n-1,-1,-1):
            # old j no longer needed after new site j is made; needs old j-1, old j
            if j>0: q=np.array([[0,b],[a,g]]); sh=(1,)*(j-1)+(2,2)+(1,)*(t.ndim-j-1)
            else:   q=np.array([0,b]); sh=(2,)+(1,)*(t.ndim-1)
            q=q.reshape(sh); t=np.stack([(t*(1-q)).sum(axis=j),(t*q).sum(axis=j)],axis=j)
        p=t.reshape(-1); ones=np.array([bin(i).count('1') for i in range(len(p))]) if n<=20 else None
        res.append(float(p@ones))
    return res
for pr in PAR:
    r=meanY(pr,18); ex={(1,):F(1)}
    for _ in range(4): ex=field_step(ex,pr)
    assert abs(r[4]-float(sum(sum(v)*p for v,p in ex.items())))<1e-12
    print([str(x) for x in pr],"E Y_n, n=1..18:",[round(x,4) for x in r[1:]],flush=True)
