# Brute-force checks of every lemma of writeup.md, plus a random test of the (unproved) list form.
import random, itertools, sys, time
from math import comb
random.seed(int(sys.argv[1])); T=float(sys.argv[2])
def N(L,D,E,s,a,b,M):
    """configurations: |A_u|=a_u (u in L), |B_v|=b_v, B_v disjoint from D_v and from s_uv(A_u)"""
    if not L:
        r=1
        for v in range(len(D)): r*=comb(M-len(D[v]),b[v])
        return r
    u=L[0]
    return sum(N(L[1:],[D[v]|{s[u][v][i] for i in A} if (u,v) in E else D[v] for v in range(len(D))],E,s,a,b,M)
               for A in itertools.combinations(range(M),a[u]))
def mul(p,q): return [p[i] for i in q]
def closure2(M):   # a random 2-subgroup's generators: tree automorphisms on dyadic orbits
    orbs=[];x=0
    for k in (3,2,1,0):
        if (M>>k)&1: orbs.append((x,k)); x+=1<<k
    def rnd():
        p=[0]*M
        for x,k in orbs:
            fl={}
            for y in range(1<<k):
                z=0
                for lev in range(k):
                    pre=(lev,y>>(k-lev)); fl.setdefault(pre,random.randint(0,1))
                    z=z<<1|((y>>(k-1-lev)&1)^fl[pre])
                p[x+y]=x+z
        return p
    return rnd
cnt=dict(lists=0,two=0,chain=0,strict2=0,strictc=0); t0=time.time()
while time.time()-t0<T:
    M=random.choice([2,3,3,4,4,5,6]); nl=random.randint(1,4 if M<5 else 3); nr=random.randint(1,5)
    idp=list(range(M)); e=[[idp]*nr for _ in range(nl)]
    a=[random.randint(1,max(1,M-2)) for _ in range(nl)]; b=[random.randint(0,2) for _ in range(nr)]
    seg=lambda d:[frozenset(range(k)) for k in d]
    rset=lambda: frozenset(random.sample(idp,random.choice([0,0,random.randint(0,M)])))
    # (i) list form, arbitrary gains (conjectural)
    E={(u,v) for u in range(nl) for v in range(nr) if random.random()<.8}
    s=[[random.sample(idp,M) for v in range(nr)] for u in range(nl)]; D=[rset() for v in range(nr)]
    L=list(range(nl))
    assert N(L,D,E,s,a,b,M)<=N(L,seg(map(len,D)),E,e,a,b,M),("LIST FORM FAILS",M,E,s,a,b,D); cnt['lists']+=1
    # (ii) 2-group gains up to gauge, arbitrary D (Lemmas 1-3)
    rnd=closure2(M); g=[random.sample(idp,M) for _ in range(nl)]; h=[random.sample(idp,M) for _ in range(nr)]
    s2=[[mul(h[v],mul(rnd(),g[u])) for v in range(nr)] for u in range(nl)]
    x=N(L,D,E,s2,a,b,M); y=N(L,seg(map(len,D)),E,e,a,b,M); assert x<=y; cnt['two']+=1; cnt['strict2']+=x<y
    # (iii) theorem and the induction step: U=0..k-1 nested, arbitrary gains at U, 2-group gains elsewhere
    k=random.randint(1,nl); nb=[set()]
    for i in range(k): nb.append(nb[-1]|{v for v in range(nr) if random.random()<.6})
    E3={(u,v) for (u,v) in E if u>=k}|{(i,v) for i in range(k) for v in nb[i+1]}
    s3=[s[u] if u<k else s2[u] for u in range(nl)]
    for i in range(k):
        Di=[rset() if v in nb[i] else frozenset() for v in range(nr)]; d=[len(z) for z in Di]
        x=N(L[i:],Di,E3,s3,a,b,M); y=N(L[i:],seg(d),E3,e,a,b,M); m=0
        for A in itertools.combinations(range(M),a[i]):
            m+=N(L[i+1:],seg([len(Di[v]|{s3[i][v][z] for z in A}) if (i,v) in E3 else d[v] for v in range(nr)]),E3,e,a,b,M)
        assert x<=m<=y,(x,m,y); cnt['chain']+=1; cnt['strictc']+=x<y
print("ok",cnt)
