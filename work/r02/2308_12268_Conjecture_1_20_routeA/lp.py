# LP relaxation of the hitting set problem for copies of P^(m) in K_n^(r).
# usage: lp.py r m n word   word in {0,1}^r, word[0]=0; block i increasing (0) / decreasing (1)
import sys, time
from itertools import combinations, product
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
def build(r,m,n,w):
    idx={};ind=[]
    for S in combinations(range(n),r*m):
        for j in range(m):
            e=tuple(S[i*m+(j if w[i]==0 else m-1-j)] for i in range(r))
            ind.append(idx.setdefault(e,len(idx)))
    R=len(ind)//m
    return idx,csr_matrix((np.ones(len(ind)),np.array(ind),np.arange(0,len(ind)+1,m)),shape=(R,len(idx)))
def lp(r,m,n,w):
    idx,A=build(r,m,n,w)
    s=linprog(np.ones(len(idx)),A_ub=-A,b_ub=-np.ones(A.shape[0]),bounds=(0,None),method='highs')
    return s.fun,idx,A,s
def words(r):
    out=set()
    for w in product((0,1),repeat=r-1):
        w=(0,)+w; v=w[::-1]; v=tuple(a^v[0] for a in v)
        out.add(min(w,v))
    return sorted(out)
if __name__=="__main__":
    maxrows=int(sys.argv[1])
    cases=[]
    for r in range(2,8):
        for m in range(3,9):
            for d in range(1,30):
                n=r*m+d
                if comb(n,r*m)<=maxrows and comb(n,r)<=60000: cases.append((comb(n,r*m)*m,r,m,n))
    for c,r,m,n in sorted(cases):
        for w in words(r):
            t=time.time(); v=lp(r,m,n,w)[0]; T=comb(n-r*(m-1),r)
            print(r,m,n,''.join(map(str,w)),round(v,5),T,"OK" if abs(v-T)<1e-5 else "*** GAP",round(time.time()-t,1),flush=True)
