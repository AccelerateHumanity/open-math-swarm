# Tests Conj 5.1 (SNP of immanants of Jacobi-Trudi) and Conj 5.4 (Lorentzian normalized Giambelli immanants) of 2604.06615
import itertools, sys
from functools import lru_cache
import numpy as np
def partitions(n,maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for p in range(min(n,maxp),0,-1):
        for r in partitions(n-p,p): yield (p,)+r
@lru_cache(None)
def mn(shape,ct):
    # chi^shape at cycle type ct (tuple), Murnaghan-Nakayama via beta-sets
    if not ct: return 1 if sum(shape)==0 else 0
    r=ct[0]; rest=ct[1:]
    L=len(shape); beta=[shape[i]+L-1-i for i in range(L)]
    tot=0; bs=set(beta)
    for b in beta:
        if b-r>=0 and (b-r) not in bs:
            sign=(-1)**sum(1 for c in beta if b-r<c<b)
            nb=sorted([c for c in beta if c!=b]+[b-r],reverse=True)
            ns=tuple(nb[i]-(L-1-i) for i in range(L))
            ns=tuple(x for x in ns if x>0)
            tot+=sign*mn(ns,rest)
    return tot
def cycletype(p):
    n=len(p); seen=[0]*n; ct=[]
    for i in range(n):
        if not seen[i]:
            l=0;j=i
            while not seen[j]: seen[j]=1;j=p[j];l+=1
            ct.append(l)
    return tuple(sorted(ct,reverse=True))
@lru_cache(None)
def count(rows,kappa):
    # rows: tuple of (type,size) type 'h' or 'e'; number of matrices row sums size, col sums kappa, e-rows 0/1
    # DP over rows: state=remaining column vector (sorted, symmetric)
    if not rows: return 1 if all(x==0 for x in kappa) else 0
    (t,a)=rows[0]; tot=0
    ncol=len(kappa)
    def rec(i,left,cur):
        nonlocal tot
        if i==ncol:
            if left==0: 
                tot_add=count(rows[1:],tuple(sorted(cur,reverse=True)))
                res.append(tot_add)
            return
        mx=min(kappa[i],left) if t=='h' else min(kappa[i],left,1)
        for x in range(mx+1):
            rec(i+1,left-x,cur+[kappa[i]-x])
    res=[]
    rec(0,a,[])
    return sum(res)
def mexp(terms,d):
    # terms: list of (coef, rows); returns dict kappa->coef
    out={}
    for kap in partitions(d):
        s=0
        for c,rows in terms:
            if any(a<0 for _,a in rows): continue
            rr=tuple(sorted([r for r in rows if r[1]>0]))
            s+=c*count(rr,kap)
        if s: out[kap]=s
    return out
def dominated(nu,mu):
    a=b=0
    for i in range(max(len(nu),len(mu))):
        a+=nu[i] if i<len(nu) else 0; b+=mu[i] if i<len(mu) else 0
        if a>b: return False
    return True
def snp(sup,d):
    for mu in sup:
        for nu in partitions(d):
            if dominated(nu,mu) and nu not in sup: return False,(mu,nu)
    return True,None
def jt_imm(lam,mu,nu):
    n=len(lam); mu=list(mu)+[0]*(n-len(mu)); d=sum(lam)-sum(mu)
    agg={}
    for p in itertools.permutations(range(n)):
        ch=mn(tuple(nu),cycletype(p))
        if ch==0: continue
        rows=[]; ok=True
        for i in range(n):
            a=lam[i]-mu[p[i]]-i+p[i]
            if a<0: ok=False;break
            rows.append(('h',a))
        if not ok: continue
        key=tuple(sorted(r for r in rows if r[1]>0))
        agg[key]=agg.get(key,0)+ch
    return mexp([(c,r) for r,c in agg.items() if c],d),d
def giam_imm(lam,nu):
    k=0
    while k<len(lam) and lam[k]>k: k+=1
    conj=[sum(1 for x in lam if x>j) for j in range(lam[0])]
    al=[lam[i]-i-1 for i in range(k)]; be=[conj[i]-i-1 for i in range(k)]
    d=sum(lam); agg={}
    for p in itertools.permutations(range(k)):
        ch=mn(tuple(nu),cycletype(p))
        if ch==0: continue
        # product of s_(al_i|be_p(i)) = sum_t (-1)^t h_{a+1+t} e_{b-t}
        choices=[[((-1)**t,(('h',al[i]+1+t),('e',be[p[i]]-t))) for t in range(be[p[i]]+1)] for i in range(k)]
        for combo in itertools.product(*choices):
            c=ch; rows=[]
            for s,rr in combo: c*=s; rows+=list(rr)
            key=tuple(sorted(r for r in rows if r[1]>0))
            agg[key]=agg.get(key,0)+c
    return mexp([(c,r) for r,c in agg.items() if c],d),d,k
def lorentz(f,d):
    # f: dict partition->coef (symmetric, homogeneous deg d), n=d variables
    n=d
    if any(c<0 for c in f.values()): return False,'neg'
    mx=[m for m in f if not any(m2!=m and dominated(m,m2) for m2 in f)]
    if len(mx)!=1: return False,('notM',mx)
    ok,w=snp(set(f),d)
    if not ok: return False,('notSNP',w)
    if d<2: return True,None
    def coef(v):
        return f.get(tuple(sorted([x for x in v if x>0],reverse=True)),0)
    for a in partitions(d-2):
        if len(a)>n: continue
        alpha=list(a)+[0]*(n-len(a))
        # reduce variables: indices with equal alpha are symmetric but Q still full; fine n small
        Q=np.zeros((n,n))
        for i in range(n):
            for j in range(n):
                v=alpha[:]; v[i]+=1; v[j]+=1
                Q[i,j]=coef(v)
        ev=np.linalg.eigvalsh(Q)
        if sum(1 for e in ev if e>1e-9*max(1,abs(ev).max()))>1: return False,('eig',a,ev[-3:])
    return True,None
if __name__=='__main__':
    mode=sys.argv[1]; D=int(sys.argv[2])
    if mode=='test':
        f,d=jt_imm((3,2),(1,),(2,)); print(f, lorentz(f,d))
        f,d=jt_imm((3,2),(1,),(1,1)); print(f)
    if mode=='snp':
        for d in range(2,D+1):
            bad=0;tot=0
            for lam in partitions(d+6):
              pass
        # enumerate skew shapes lam/mu with |lam/mu|=d, rows n<=Nmax, lam_n>mu_n? allow
        Nmax=int(sys.argv[3])
        for n in range(2,Nmax+1):
            for dd in range(2,D+1):
                seen=0
                for lamsize in range(dd,dd+12):
                    for lam in partitions(lamsize):
                        if len(lam)!=n: continue
                        for mu in partitions(lamsize-dd):
                            if len(mu)>n or any(mu[i]>lam[i] for i in range(len(mu))): continue
                            for nu in partitions(n):
                                if nu==(1,)*n: continue
                                f,d=jt_imm(lam,mu,nu); seen+=1
                                if not f: continue
                                if any(c<0 for c in f.values()): print("NEGcoef",lam,mu,nu,flush=True)
                                ok,w=snp(set(f),d)
                                if not ok: print("SNPFAIL",lam,mu,nu,w,flush=True)
                print("n",n,"d",dd,"cases",seen,flush=True)
    if mode=='lor':
        for d in range(4,D+1):
            c=0
            for lam in partitions(d):
                k=0
                while k<len(lam) and lam[k]>k: k+=1
                if k<2: continue
                for nu in partitions(k):
                    if nu==(1,)*k: continue
                    f,dd,_=giam_imm(lam,nu); c+=1
                    ok,w=lorentz(f,d)
                    if not ok: print("LORFAIL",lam,nu,w,flush=True)
            print("d",d,"cases",c,flush=True)
