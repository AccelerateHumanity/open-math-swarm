"""Hermitian Gram matrices of W^kappa(G2,G2(a1)) in low weight, exact, phi(u)=-ubar/2, phi(ubar)=-2u."""
from griess import *
import sys,time
w=W2(g2(F(1,6)))
def signature(M):
    """exact LDL^T with symmetric pivoting -> (pos,neg,zero)"""
    M=[r[:] for r in M];p=n=0
    while M:
        d=len(M);i=next((i for i in range(d) if M[i][i]!=0),None)
        if i is None:
            pr=next(((i,j) for i in range(d) for j in range(d) if M[i][j]!=0),None)
            if pr is None: return p,n,d
            i,j=pr
            for k in range(d): M[i][k]+=M[j][k]
            for k in range(d): M[k][i]+=M[k][j]
        a=M[i][i]
        if a>0:p+=1
        else:n+=1
        M=[[M[r][c]-M[r][i]*M[i][c]/a for c in range(d) if c!=i] for r in range(d) if r!=i]
    return p,n,0
if __name__=="__main__":
    top=int(sys.argv[1])
    for ks in sys.argv[2:]:
        kap=F(ks);H={}
        # expectation form computed from <y, a^dagger z> recursively, using coordinates in the chosen basis
        S,B,el,L=w.run(kap)
        ops={0:L,1:el[1],-1:el[2]};adj={0:(0,F(1)),1:(-1,F(-1,2)),-1:(1,F(-2))}
        basis={(0,0):[({():F(1)},None)]};ech={(0,0):None}
        def pair(word,z,wt):
            # H(word, z), word = list of (a,j,m): word = a_(j) y
            for a,j,m in word:
                b,c=adj[a]; z=canon(w,modes(w,ops[b],2-j,z,wt)); z={k:c*t for k,t in z.items()}; wt=m
            return z.get((),F(0))
        for n in range(2,top+1):
            t0=time.time();res=[]
            for q in (0,1,2):
                rows=[];vec=[]
                for a in (0,1,-1):
                    for m in range(n-1,-1,-1):
                        j=m+1-n
                        for y,wd in basis.get((m,(q-a)%3),[]):
                            v=canon(w,modes(w,ops[a],j,y,m));r=dict(v)
                            for pv,e in rows:
                                c=r.get(pv)
                                if c: r=lc((1,r),(-c,e))
                            if r:
                                pv=min(r);c=r[pv];rows.append((pv,{k:t/c for k,t in r.items()}))
                                vec.append((v,[(a,j,m)]+(wd or [])))
                basis[n,q]=vec
                M=[[pair(wd,z,n) for z,_ in vec] for _,wd in vec]
                assert all(M[i][j]==M[j][i] for i in range(len(M)) for j in range(i))
                res.append(signature(M))
            print("kappa",kap,"weight",n,"signatures by Z3 charge",res,"%.1fs"%(time.time()-t0),flush=True)
