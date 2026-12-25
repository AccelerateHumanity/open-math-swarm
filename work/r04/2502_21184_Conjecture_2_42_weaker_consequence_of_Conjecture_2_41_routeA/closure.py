"""Closure of the column operators for R rows, all column contents (no cap on multiplicities).
State (e,F): e_i = D_i-D_{i-1} in {+1,0,-1}; F = set of covered neutral letters (e_i=0, D_i>0) already used.
e_i=+1 is always blocked, e_i=-1 must be unblocked (else dead), letters at height 0 are free."""
import sys
from functools import lru_cache
R=int(sys.argv[1])
@lru_cache(None)
def moves(D,F,y):
    """all successors after b reads y, a reads x: list (D',F',sign)"""
    out=[]
    for x in range(R):
        Dx=D[x]; Dm=D[x-1] if x else 0
        e=Dx-Dm
        if e==1 or (e==0 and F>>x&1): continue      # blocked
        E=list(D)
        for i in range(R-1): E[i]+=(x<=i)-(y<=i)
        if min(E)<0: continue
        used=F|1<<x
        for i in range(R):
            if D[i]-(D[i-1] if i else 0)==1: used|=1<<i
        G=0; ok=True
        for i in range(R):
            g=E[i]-(E[i-1] if i else 0)
            if g<-1 or (g==-1 and used>>i&1): ok=False;break
            assert g<=1 and (g<1 or used>>i&1)
            if g==0 and E[i]>0 and used>>i&1: G|=1<<i
        if ok: out.append((tuple(E),G,(-1)**(D[x]+(E[y-1] if y else 0))))
    return out
def T(W,y):
    o={}
    for (D,F),c in W.items():
        for E,G,s in moves(D,F,y):
            k=(E,G);o[k]=o.get(k,0)+s*c
    return {k:c for k,c in o.items() if c}
def nf(W):
    it=tuple(sorted(W.items()))
    return it if not it or it[0][1]>0 else tuple((k,-c) for k,c in it)
if __name__=="__main__":
    z=(0,)*R
    start=nf({(z,0):1}); cols={start}; todo=[start]; inner=set(); mc=1
    while todo:
        v=todo.pop(); st=[(0,v)]
        while st:
            n=st.pop()
            if n in inner: continue
            inner.add(n); y,W=n
            if y+1<R: st.append((y+1,W))
            N=nf(T(dict(W),y))
            if not N: continue
            if (y,N) not in inner: st.append((y,N))
            comp={}
            for (D,F),c in N: comp.setdefault(D,{})[(D,F)]=c
            for D,u in comp.items():
                u=nf(u); mc=max(mc,max(abs(c) for _,c in u))
                if u not in cols: cols.add(u); todo.append(u)
        if len(cols)%50==0: print(len(cols),len(inner),len(todo),mc,file=sys.stderr)
    print("R",R,"column vectors",len(cols),"inner",len(inner),"max |coef|",mc)
    print("vectors at D=0:",[u for u in cols if not any(u[0][0][0])])
    for u in sorted(cols)[:int(sys.argv[2])]:
        print("".join("+0-"[1-(a-b)] for a,b in zip(u[0][0][0],(0,)+u[0][0][0]))," ".join(("+" if c>0 else "-")+(str(abs(c)) if abs(c)>1 else "")+"{"+"".join(str(i+1) for i in range(R) if F>>i&1)+"}" for (_,F),c in u))
