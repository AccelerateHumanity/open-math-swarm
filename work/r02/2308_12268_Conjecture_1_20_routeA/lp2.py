# strengthened LP: for every P-clique with c>=m edges, sum x >= c-m+1. args: maxentries
import sys,time
from itertools import combinations
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
from lp import words
def build(r,m,n,w):
    idx={};ind=[];ptr=[0];rhs=[]
    for c in range(m,n//r+1):
        for S in combinations(range(n),r*c):
            for j in range(c):
                e=tuple(S[i*c+(j if w[i]==0 else c-1-j)] for i in range(r))
                ind.append(idx.setdefault(e,len(idx)))
            ptr.append(len(ind)); rhs.append(c-m+1)
    return idx,csr_matrix((np.ones(len(ind)),np.array(ind),np.array(ptr)),shape=(len(rhs),len(idx))),np.array(rhs,float)
if __name__=="__main__":
    M=int(sys.argv[1]);cases=[]
    for r in range(2,8):
        for m in range(3,9):
            for d in range(1,30):
                n=r*m+d
                sz=sum(comb(n,r*c)*c for c in range(m,n//r+1))
                if sz<=M: cases.append((sz,r,m,n))
    for s,r,m,n in sorted(cases):
        for w in words(r):
            t=time.time(); idx,A,b=build(r,m,n,w)
            v=linprog(np.ones(len(idx)),A_ub=-A,b_ub=-b,bounds=(0,None),method='highs').fun; T=comb(n-r*(m-1),r)
            print(r,m,n,''.join(map(str,w)),round(v,5),T,"OK" if abs(v-T)<1e-5 else "*** GAP",round(time.time()-t,1),flush=True)
