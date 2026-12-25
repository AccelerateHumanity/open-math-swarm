# exact E[FS(u,v)]-n with the true range 1<=i<=1+max(FS(u),FS(v)); FS(u)=last non-record position
import itertools,numpy as np
from fractions import Fraction as Fr
from collections import Counter
from fs_lib import *
def EFS2(D):
    T=sum(D.values());n=len(next(iter(D)));t=0
    for u,mu in D.items():
        for v,mv in D.items():
            L=max([1]+[j+1 for j in range(n) if u[j] or v[j]])
            best=s=L
            for j in range(L-1,-1,-1):
                s+=u[j]+v[j]-1; best=max(best,s)
            t+=best*mu*mv
    return Fr(t,T*T)
def boolE(n):
    K=n+2; T={0:[(0,0),(1,1)],1:[(0,0),(1,1),(1,0)]}
    W=np.zeros((2,2,K));M=np.zeros((2,2,K))
    pre=1.0; preb=n   # both trailing records, a=(0,0)
    for j in range(n,0,-1):
        W2=np.zeros_like(W);M2=np.zeros_like(M);p2=0
        for bu in(0,1):
            for bv in(0,1):
                for au,cu in T[bu]:
                    for av_,cv in T[bv]:
                        if j==1 and (au or av_): continue
                        st=cu+cv-1; w=W[bu,bv];m=M[bu,bv]
                        if st==0: W2[au,av_]+=w;M2[au,av_]+=m
                        elif st==-1: W2[au,av_,1:]+=w[:-1];M2[au,av_,1:]+=m[:-1]
                        else:
                            W2[au,av_,:-1]+=w[1:];M2[au,av_,:-1]+=m[1:]
                            W2[au,av_,0]+=w[0];M2[au,av_,0]+=m[0]+w[0]
                        if bu==bv==0:
                            if cu==cv==0: p2+=pre
                            else:
                                W2[au,av_,0]+=pre;M2[au,av_,0]+=pre*(j+max(st,0)-n)
        s=W2.sum()+p2;W=W2/s;M=M2/s;pre=p2/s
    return M.sum()+pre*(1-n)   # FS(id)=1
if __name__=="__main__":
    for n in range(2,8):
        A=Counter(chi(w) for w in itertools.permutations(range(1,n+1)) if av(w,(3,2,1)))
        G=Counter(chi(w) for w in cogr(n))
        print(n,"bool",float(EFS2(booldist(n))-n),boolE(n),"cogr",float(EFS2(G)-n),"321",float(EFS2(A)-n))
    for n in(50,100,500,1000,2000): print(n,repr(float(boolE(n))))
