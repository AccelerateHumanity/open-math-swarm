# Exact checks for the write-up. Strand ends of edge i at a vertex/blob boundary: 2i, 2i+1.
import itertools
from fractions import Fraction as F
# ---- blobs: vertices 0..n-1, internal edges, two dangling half-edges at L and R (degree 2 inside)
def blob_stats(n,E,L,R):
    m=len(E); inc=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E): inc[a].append(2*i); inc[b].append(2*i+1)
    dl,dr=2*m,2*m+1; inc[L].append(dl); inc[R].append(dr)
    corner={}
    for v in range(n):
        assert len(inc[v])==3
        for k in range(3):
            d,e=inc[v][k],inc[v][(k+1)%3]; corner[(d,1)]=(e,0); corner[(e,0)]=(d,1)
    thr=0; bad={'S':0,'T1':0,'T2':0}
    cl={'S':{(dl,0):(dl,1),(dl,1):(dl,0),(dr,0):(dr,1),(dr,1):(dr,0)},
        'T1':{(dl,0):(dr,0),(dr,0):(dl,0),(dl,1):(dr,1),(dr,1):(dl,1)},
        'T2':{(dl,0):(dr,1),(dr,1):(dl,0),(dl,1):(dr,0),(dr,0):(dl,1)}}
    for tw in itertools.product((0,1),repeat=m):
        def cross(x):   # cross an internal edge, or None for dangling
            d,s=x
            return None if d>=2*m else (d^1,s^1^tw[d>>1])
        x=corner[(dl,0)]
        while cross(x): x=corner[cross(x)]
        thr+= x[0]==dr
        for c in cl:
            comp={};dirn={};f=0
            for x0 in list(corner):
                if x0 in comp: continue
                x=x0
                while True:
                    comp[x]=f;dirn[x]=0
                    y=cross(x) or cl[c][x]
                    comp[y]=f;dirn[y]=1
                    x=corner[y]
                    if x==x0: break
                f+=1
            bad[c]+=sum(comp[(2*i,0)]==comp[(2*i,1)] and dirn[(2*i,0)]!=dirn[(2*i,1)] for i in range(m))
    N=2**m
    return F(thr,N),F(bad['S'],N),(F(bad['T1'],N)+F(bad['T2'],N))/2
q,tS,tT=blob_stats(4,[(0,1),(0,2),(1,2),(1,3),(2,3)],0,3)
print("diamond q,t_S,t_T =",q,tS,tT)
for k in range(2,8):
    E=k*(1-q**k+tS+q**(k-1)*(tT-tS)); print(k,"E[bad]=",E,float(E),"m/3=",2*k,"closed form ok:",E==k*(F(9,4)-F(9,16)*F(23,32)**(k-1)))
q2=blob_stats(2,[(0,1),(0,1)],0,1); print("digon",q2)
# ---- vertex identity: average number of bad edges at a vertex over its 8 twists, by outer matching
def matchings(l):
    if not l: yield {}; return
    a=l[0]
    for b in l[1:]:
        for M in matchings([x for x in l if x not in(a,b)]): yield {**M,a:b,b:a}
C={1:2,2:1,3:4,4:3,5:0,0:5}
from collections import Counter
cnt=Counter()
for M in matchings(list(range(6))):
    j=sum(M[2*i]==2*i+1 for i in range(3)); tot=0
    for tw in itertools.product((0,1),repeat=3):
        t=lambda x:x^tw[x>>1]
        out={};comp={};f=0
        for x0 in range(6):
            if x0 in comp: continue
            x=x0
            while True:
                comp[x]=f;out[x]=1;y=t(M[t(x)]);comp[y]=f;out[y]=0;x=C[y]
                if x==x0:break
            f+=1
        tot+=sum(comp[2*i]==comp[2*i+1] and out[2*i]!=out[2*i+1] for i in range(3))
    cnt[(j,F(tot,8))]+=1
print("(#edges returning on themselves, average #bad): #matchings",dict(cnt))
