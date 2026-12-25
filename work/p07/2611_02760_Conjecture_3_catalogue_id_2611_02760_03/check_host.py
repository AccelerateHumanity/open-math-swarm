"""Numerical test of the within-set orderings (Lemmas 4-7 of writeup.md), one component.
usage: check_host.py P b Q"""
import sys, itertools, numpy as np
from math import factorial
P,b,Q=map(int,sys.argv[1:4])
def parts(l):
    if not l: yield []; return
    a,r=l[0],l[1:]
    for p in parts(r):
        yield [[a]]+p
        for i in range(len(p)): yield p[:i]+[[a]+p[i]]+p[i+1:]
def rooted_inj(F,f,G):
    """number of embeddings of F whose image contains v, for each v (Moebius over partitions)"""
    M=len(G); tot=np.zeros(M); Gf=G.astype(float)
    for p in parts(list(range(f))):
        cl={x:i for i,c in enumerate(p) for x in c}; k=len(p)
        E={(cl[x],cl[y]) for x,y in F}
        if any(x==y or (y,x) in E for x,y in E): continue
        mu=1
        for c in p: mu*=(-1)**(len(c)-1)*factorial(len(c)-1)
        sub=','.join(chr(97+x)+chr(97+y) for x,y in E)
        for r in range(k):   # each block r contains len(p[r]) roots
            cnt=np.einsum(sub+'->'+chr(97+r),*[Gf]*len(E),optimize='optimal')
            tot+=mu*len(p[r])*cnt
    return tot
def homs(F,f,H,h):
    return [m for m in itertools.product(range(h),repeat=f) if all((m[x],m[y]) in H for x,y in F)]
def minimalH(F,f):
    for h in range(2,f+1):
        pr=list(itertools.combinations(range(h),2))
        for o in itertools.product((0,1,2),repeat=len(pr)):
            H={(x,y) if t==1 else (y,x) for (x,y),t in zip(pr,o) if t}
            if homs(F,f,H,h): return H,h
def datum(F,f,H,h,g):
    U={frozenset(e) for e in F}
    for m in homs(F,f,H,h):
        for u,a,e in itertools.permutations(range(f),3):
            if m[u]==g and frozenset((u,a)) in U and frozenset((a,e)) in U: return m[a],m[e]
def host(F,f,H,h,x):
    V=[];idx={}
    def add(t): idx[t]=len(V);V.append(t)
    al={};ep={}
    for g in range(h):
        al[g],ep[g]=datum(F,f,H,h,g); n=b*x[g]; assert Q*(P+1)<=n
        for p in range(1,P+1):
            for v in range(1,n+1): add(('X',g,p,v))
        for i in range(1,P+2): add(('S',g,i,0))
        for v in range(1,n+1): add(('A',g,v,0)); add(('E',g,v,0))
    typ=lambda t:t[1] if t[0]=='X' else (ep[t[1]] if t[0]=='E' else al[t[1]])
    om=lambda p,i: i<=p if p<=P//2 else i>P+1-p
    M=len(V);G=np.zeros((M,M),dtype=np.int8)
    def adj(s,t):
        if s[0]=='X' and t[0]=='X': return True
        if t[0]=='X': s,t=t,s
        if s[0]=='X':
            if t[0]=='S' and t[1]==s[1]: return om(s[2],t[2])
            if t[0]=='A' and t[1]==s[1]: return s[3]!=t[2]
            return True
        if s[1]!=t[1]: return False
        if t[0]!='E': s,t=t,s
        if t[0]!='E' or s[0]=='E': return False
        return t[2]<=(s[2]*Q if s[0]=='S' else s[2])
    for i,s in enumerate(V):
        for j,t in enumerate(V):
            if (typ(s),typ(t)) in H and adj(s,t): G[i,j]=1
    return V,idx,G
C3={(0,1),(1,2),(2,0)}
import os
pats={'P3':([(0,1),(1,2)],3),'outstar2':([(0,1),(0,2)],3),'C3':([(0,1),(1,2),(2,0)],3),'TT3':([(0,1),(1,2),(0,2)],3),
'P4':([(0,1),(1,2),(2,3)],4),'antiP4':([(0,1),(2,1),(2,3)],4),'altC4':([(0,1),(2,1),(2,3),(0,3)],4),
'C4':([(0,1),(1,2),(2,3),(3,0)],4),'star12':([(0,1),(0,2),(3,0)],4),'paw':([(0,1),(1,2),(2,0),(2,3)],4),'outstar3':([(0,1),(0,2),(0,3)],4)}
ONLY=os.environ.get('ONLY')
for nm,(F,f) in pats.items():
    if ONLY and nm!=ONLY: continue
    H,h=minimalH(F,f); 
    if any(datum(F,f,H,h,g) is None for g in range(h)): H,h=C3,3
    V,idx,G=host(F,f,H,h,[1]*h)
    assert not (G&G.T).any()
    t=rooted_inj(F,f,G)
    bad={'Xv':0,'Xp':0,'S':0,'A':0,'E':0}
    for g in range(h):
        T=lambda *k:t[idx[k]]
        for p in range(1,P+1):
            for v in range(1,b):  bad['Xv']+= not T('X',g,p,v)>T('X',g,p,v+1)
            if p<P: bad['Xp']+= not min(T('X',g,p+1,v) for v in range(1,b+1))>max(T('X',g,p,v) for v in range(1,b+1))
        for i in range(1,P+1): bad['S']+= not T('S',g,i+1,0)>T('S',g,i,0)
        for v in range(1,b): bad['A']+= not T('A',g,v+1,0)>T('A',g,v,0); bad['E']+= not T('E',g,v,0)>T('E',g,v+1,0)
    print(nm,'H',sorted(H),'M',len(V),'violations',bad,'max',t.max(),flush=True)
