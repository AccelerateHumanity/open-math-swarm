"""Transfer-operator form of mu for contingency tables with R rows (letters 1..R, bit i-1).
mu(a,b) = +- sum over words w_a of (-1)^inv ; w_b = columnwise sorted word of b.
State: D=(D_1..D_{R-1}) >=0, D_i = #letters<=i of w_a minus same for w_b; M = blocked letters
(letter i is blocked after a use, until D_{i-1}=D_i=0)."""
import sys, itertools, random
from functools import lru_cache
def step(D,M,x,y,R):
    # x letter of a, y letter of b (0-based)
    if M>>x&1: return None
    D=list(D)
    for i in range(R-1):
        D[i]+=(x<=i)-(y<=i)
        if D[i]<0: return None
    M|=1<<x
    for i in range(R):
        if (i==0 or D[i-1]==0) and (i==R-1 or D[i]==0): M&=~(1<<i)
    return tuple(D),M
def column(vec,b,R):
    """vec: dict M->coef at common D. returns dict content a -> (D', dict)"""
    D0,v=vec
    cur={((0,)*R,D0,M):c for M,c in v.items()}
    for y in range(R):
        for _ in range(b[y]):
            nx={}
            for (ct,D,M),c in cur.items():
                for x in range(R):
                    s=step(D,M,x,y,R)
                    if s is None: continue
                    sg=-1 if sum(ct[x+1:])&1 else 1
                    ct2=ct[:x]+(ct[x]+1,)+ct[x+1:]
                    k=(ct2,)+s; nx[k]=nx.get(k,0)+sg*c
            cur=nx
    out={}
    for (ct,D,M),c in cur.items():
        if c: out.setdefault((ct,D),{})[M]=c
    return out
def norm(D,v):
    it=tuple(sorted(v.items())); 
    if it[0][1]<0: it=tuple((m,-c) for m,c in it)
    return D,it
if __name__=="__main__":
    R=int(sys.argv[1]);cap=int(sys.argv[2])
    start=((0,)*(R-1),((0,1),)); seen={start:None}; todo=[start]; bs=[b for b in itertools.product(range(cap+1),repeat=R) if 0<sum(b)<=int(sys.argv[3])]
    while todo:
        nt=[]
        for s in todo:
            for b in bs:
                for (ct,D),v in column((s[0],dict(s[1])),b,R).items():
                    k=norm(D,v)
                    if k not in seen: seen[k]=(s,b,ct); nt.append(k)
        todo=nt; print("new",len(nt),"total",len(seen),flush=True)
    print("max coef",max(abs(c) for k in seen for _,c in k[1]),"at D=0:",[k for k in seen if not any(k[0])])
    for k in sorted(seen)[:80]: print(k[0]," ".join(f"{'+' if c>0 else '-'}{'' if abs(c)==1 else abs(c)}{{{''.join(str(i+1) for i in range(R) if m>>i&1)}}}" for m,c in k[1]))
