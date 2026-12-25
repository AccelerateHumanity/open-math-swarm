# is there phi = phi0 * sum_letters F_class(start,length) with M phi >= mu phi ?
import numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix, vstack, diags
from spectra import words
from cand import rule
def feats(w,fam):
    t=0;i=0;s=sum(1 for c,a in w if a==0);o=[]
    for c,a in w:
        if a==0:
            i+=1
            if fam=='idx': o.append(('1',i,t,c))
            else: o.append(('1','F' if i==1 else 'L' if i==s else 'M',t,c))
        elif c>1:
            if fam=='idx': o.append(('X',i,t,c))
            else: o.append(('X','l' if i==0 else 'r' if i==s else 'm',t,c))
        t+=c
    return o
def run(n,r,k,fam):
    W=words(n+1,n+1-k,n+1-r); ix={w:i for i,w in enumerate(W)}
    p0=np.array([np.prod([c for c,a in w if a==0]) for w in W],float)
    fx={}; B=lil_matrix((len(W),6000)); M=lil_matrix((len(W),len(W)))
    for w in W:
        for f in feats(w,fam): B[ix[w],fx.setdefault(f,len(fx))]+=p0[ix[w]]
        dg,mv=rule(w); M[ix[w],ix[w]]+=dg
        for v in mv: M[ix[w],ix[v]]-=1
    B=csr_matrix(B)[:,:len(fx)]; M=csr_matrix(M); P=diags(1/p0)
    MB=P@M@B; PB=P@B
    def ok(mu):
        A=vstack([-(MB-mu*PB),-PB]); b=np.concatenate([np.zeros(len(W)),-np.ones(len(W))])
        return linprog(np.zeros(len(fx)),A_ub=A,b_ub=b,bounds=(None,None),method='highs').status==0
    lam=2-2*np.cos(np.pi/(n+2)); lo,hi=0,20.
    if not ok(1e-6): return "none"
    while hi-lo>.1:
        mid=(lo+hi)/2
        if ok(mid*lam): lo=mid
        else: hi=mid
    true=np.linalg.eigvalsh(M.toarray())[0]/lam if len(W)<3000 else 0
    return f"{lo:.2f} (true {true:.2f}) size {len(W)} feats {len(fx)}"
if __name__=="__main__":
    for n in range(4,int(sys.argv[1])+1):
        for r in range(3,n+1):
            for k in range(1,r-1):
                if len(words(n+1,n+1-k,n+1-r))>5000: continue
                print("n",n,"r",r,"k",k,"s",r-k,"FLM:",run(n,r,k,'flm'),"| idx:",run(n,r,k,'idx'),flush=True)
