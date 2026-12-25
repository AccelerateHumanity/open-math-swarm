import subprocess, sys, os
KMAX=int(os.environ.get("KMAX","6"))
from math import comb, gcd
def lam_S(p,q):
    N=2*p; best=None; S=[]
    for b in range(0,p):
        for a in range(-p,p+1):
            if (a+q*b)%p or (a,b)==(0,0) or (b==0 and a<0): continue
            n=abs(a)+abs(b)
            if best is None or n<best: best,S=n,[]
            if n==best: S.append((a,b))
    return best,S
for p in [int(x) for x in sys.argv[1:]]:
    rows={}
    for q in range(1,p//2+1):
        if gcd(p,q)!=1: continue
        lam,S=lam_S(p,q); K=min(lam,KMAX)
        c=list(map(int,subprocess.check_output(['./check_lemma',str(p),str(q),str(K)]).split()))
        E=p*sum(comb(lam,abs(a)) for a,b in S)//lam if True else 0
        assert p*sum(comb(lam,abs(a)) for a,b in S)%lam==0
        rows[q]=(lam,S,c,E)
    # W_k(p) must be common to all q with lam>=k
    for k in range(1,KMAX+1):
        vals=set()
        for q,(lam,S,c,E) in rows.items():
            if lam>=k and len(c)>=k: vals.add(c[k-1]-(E if k==lam else 0))
        print(p,k,vals)
