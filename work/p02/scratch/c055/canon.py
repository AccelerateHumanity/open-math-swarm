import sys
from math import comb
sys.setrecursionlimit(10000)
def ends_with(w,p,orbit):
    # does w contain p with last letter of p at last position of w
    m=len(p); L=len(w)
    asg={p[-1]:w[-1]}
    def ok(a,b):
        # check consistency of pattern letter a -> word letter b
        if a in asg: return asg[a]==b
        for c,d in asg.items():
            if d==b: return False
            if not orbit and ((c<a)!=(d<b)): return False
        return True
    def rec(j,pos):
        if j<0: return True
        for q in range(pos-1,j-1,-1):
            b=w[q]; a=p[j]
            if ok(a,b):
                new = a not in asg
                if new: asg[a]=b
                if rec(j-1,q): 
                    if new: del asg[a]
                    return True
                if new: del asg[a]
        return False
    return rec(m-2,L-1)
def count_lattice(n,k,pats,orbit=True):
    cnt=[0]*(n+1); w=[]
    tot=0
    def rec():
        nonlocal tot
        if len(w)==n*k: tot+=1; return
        for a in range(1,n+1):
            if cnt[a]<k and (a==1 or cnt[a-1]>cnt[a]):
                w.append(a); cnt[a]+=1
                if not any(ends_with(w,p,orbit) for p in pats): rec()
                w.pop(); cnt[a]-=1
    rec(); return tot
def count_canon(n,k,pats):
    # all sigma: canon perm = lattice word relabeled by sigma
    from itertools import permutations
    tot=0
    for s in permutations(range(1,n+1)):
        cnt=[0]*(n+1); w=[]
        def rec():
            nonlocal tot
            if len(w)==n*k: tot+=1; return
            for a in range(1,n+1):
                if cnt[a]<k and (a==1 or cnt[a-1]>cnt[a]):
                    w.append(s[a-1]); cnt[a]+=1
                    if not any(ends_with(w,p,False) for p in pats): rec()
                    w.pop(); cnt[a]-=1
        rec()
    return tot
C=lambda k: comb(2*k,k)//(k+1)
which=sys.argv[1]
if which=='A':
    for n in range(2,8):
        for k in range(2,8):
            if n*k>36: continue
            v=count_lattice(n,k,[(1,2,1,3)]); print('A',n,k,v,C(k),'OK' if v==C(k) else 'BAD',flush=True)
if which=='B':
    for n in range(1,7):
        for k in range(2,7):
            if n*k>24: continue
            v=count_lattice(n,k,[(1,2,1,1,2)]); t=comb(k*n,n-1)//n; print('B',n,k,v,t,'OK' if v==t else 'BAD',flush=True)
if which=='C':
    for k in range(1,6):
        a=[None,1,C(k)]
        for n in range(3,9): a.append(a[-1]+(C(k)-1)*a[-2])
        for n in range(1,9):
            if n*k>30: continue
            v=count_lattice(n,k,[(1,2,3,1)]); print('C',n,k,v,a[n],'OK' if v==a[n] else 'BAD',flush=True)
if which=='D':
    for k in range(1,9):
        v=count_canon(3,k,[(2,1,3),(3,1,2)]); print('D',k,v,4*C(k),'OK' if v==4*C(k) else 'BAD',flush=True)
