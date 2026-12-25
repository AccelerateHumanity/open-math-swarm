# flag algebra SDP, N=5, apex-labelled theory given by the 11 allowed 4-point types
import itertools, numpy as np, sys, cvxpy as cp
from collections import defaultdict
A4=[(0,0,0,2),(0,0,1,2),(0,0,3,3),(0,0,3,4),(0,1,1,2),(0,1,4,3),(0,1,4,4),(0,4,4,4),(1,1,1,2),(1,1,3,3),(1,1,3,4)]
def trip(n): return list(itertools.combinations(range(n),3))
def relabel(s,n,p):  # p[old]=new
    T=trip(n); ix={t:i for i,t in enumerate(T)}; r=[0]*len(T)
    for i,t in enumerate(T):
        r[ix[tuple(sorted(p[v] for v in t))]]=0 if s[i]==0 else p[s[i]-1]+1
    return tuple(r)
def sub(s,n,V): # induced on ordered vertex list V
    T=trip(n); ix={t:i for i,t in enumerate(T)}; r=[]
    for t in trip(len(V)):
        o=s[ix[tuple(sorted(V[a] for a in t))]]
        r.append(0 if o==0 else V.index(o-1)+1)
    return tuple(r)
L4=set(relabel(a,4,p) for a in A4 for p in itertools.permutations(range(4)))
def extend5():
    T=trip(5); out=[]
    subs=[tuple(V) for V in itertools.combinations(range(5),4)]
    ix={t:i for i,t in enumerate(T)}
    s=[0]*10
    order=sorted(range(10),key=lambda i:max(T[i]))
    subsT=[[ix[tuple(V[a] for a in t)] for t in trip(4)] for V in subs]
    pos={i:k for k,i in enumerate(order)}
    chk=defaultdict(list)
    for q,tt in enumerate(subsT): chk[max(pos[i] for i in tt)].append(q)
    def rec(k):
        if k==10: out.append(tuple(s)); return
        i=order[k]
        for l in (0,)+tuple(v+1 for v in T[i]):
            s[i]=l
            if all(sub(s,5,subs[q]) in L4 for q in chk[k]): rec(k+1)
    rec(0); return out
def canon(s,n): return min(relabel(s,n,p) for p in itertools.permutations(range(n)))
if __name__=="__main__":
    lab=extend5(); seen={}; G=[]
    for s in lab:
        if s in seen: continue
        for p in itertools.permutations(range(5)): seen[relabel(s,5,p)]=len(G)
        G.append(s)
    print("labelled",len(lab),"types5",len(G))
    # restrict types: size1 -> flags size3 ; size3 -> flags size 4
    blocks=[]
    L3=[(0,),(1,),(2,),(3,)]
    fl1={(0,):0,(1,):1,(2,):2,(3,):2}
    for sigma in [None,(0,),(1,)]:
        k=1 if sigma is None else 3; m=3 if k==1 else 4
        fi={}
        M=[defaultdict(float) for _ in G]
        for g,s in enumerate(G):
            for r in itertools.permutations(range(5),k):
                if sigma is not None and sub(s,5,r)!=sigma: continue
                rest=[v for v in range(5) if v not in r]
                for X in itertools.combinations(rest,m-k):
                    Y=[v for v in rest if v not in X][:m-k] if k==3 else [v for v in rest if v not in X]
                    f=sub(s,5,r+X); h=sub(s,5,r+tuple(Y))
                    if k==1: f=min(f,sub(s,5,r+X[::-1])); h=min(h,sub(s,5,r+tuple(Y)[::-1]))
                    a=fi.setdefault(f,len(fi)); b=fi.setdefault(h,len(fi))
                    M[g][a,b]+=1
        n=len(fi); print(sigma,"flags",n); blocks.append((n,M,list(fi)))
    obt=np.array([sum(x>0 for x in s)/10 for s in G])
    Q=[cp.Variable((n,n),PSD=True) for n,_,_ in blocks]; lam=cp.Variable()
    import scipy.sparse as sp
    ex=lam-obt
    for (n,M,_),q in zip(blocks,Q):
        R=[];C=[];V=[]
        for g,d in enumerate(M):
            for (a,b),v in d.items(): R.append(g);C.append(a+n*b);V.append(v/60)
        ex=ex+sp.csr_matrix((V,(R,C)),shape=(len(G),n*n))@cp.vec(q,order='F')
    pr=cp.Problem(cp.Maximize(lam),[ex<=0]); pr.solve(solver=cp.CLARABEL)
    print(pr.status,lam.value, 4/9)
