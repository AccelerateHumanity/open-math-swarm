# Independent check: X_T = sum over edge subsets (Stanley) via tree DP on block types, then p -> e by Newton
# (log of 1+e2 t^2+e3 t^3, modulo e3^2), not by the paper's brick-tabloid formula.
from collections import Counter
from fractions import Fraction as F
def btypes(par):                      # par[v]<v, par[0]=None; returns Counter{type: number of connected partitions}
    n=len(par); st=[{(1,()):1} for _ in range(n)]
    for v in range(n-1,0,-1):
        out=Counter()
        for (a,t),x in st[par[v]].items():
            for (b,s),y in st[v].items():
                out[(a+b,tuple(sorted(t+s)))]+=x*y
                out[(a,tuple(sorted(t+s+(b,))))]+=x*y
        st[par[v]]=out; st[v]=None
    r=Counter()
    for (a,t),x in st[0].items(): r[tuple(sorted(t+(a,),reverse=True))]+=x
    return r
def coeff(par,b=None):                # [e_3 e_2^k] X_T
    n=len(par); k=(n-3)//2; b=b or btypes(par)
    # log(1+u t^2+v t^3)=log(1+u t^2)+v t^3/(1+u t^2); p_m=(-1)^(m-1) m [t^m]; e_2=u=1 wlog by degree
    def p(m):
        if m%2==0: j=m//2; return (-m*F((-1)**(j-1),j),0)
        return (0,m*(-1)**((m-3)//2) if m>=3 else 0)
    tot=0
    for ty,x in b.items():
        A,B=F((-1)**(n-len(ty))*x),F(0)
        for m in ty:
            c,d=p(m); A,B=A*c,A*d+B*c
        tot+=B
    return tot
def nparts(n):
    q=[1]+[0]*n
    for i in range(1,n+1):
        for j in range(i,n+1): q[j]+=q[j-i]
    return q[n]
def tree(edges):
    adj={}
    for a,b in edges: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    r=min(adj); idx={r:0}; par=[None]; q=[r]
    for v in q:
        for w in adj[v]:
            if w not in idx: idx[w]=len(par); par.append(idx[v]); q.append(w)
    return par
def spider(*L):
    par=[None]
    for l in L:
        p=0
        for _ in range(l): par.append(p); p=len(par)-1
    return par
def deg(par):
    d=Counter()
    for v,p in enumerate(par):
        if v: d[v]+=1; d[p]+=1
    return sorted(d.values(),reverse=True)
def show(name,par):
    b=btypes(par); n=len(par)
    print(name,"n",n,"degrees",deg(par)[:4],"types",len(b),"/",nparts(n),"b(3,2^k)",b[(3,)+(2,)*((n-3)//2)],"coeff",coeff(par,b),flush=True); return b
if __name__=="__main__":
    show("P5 (known 7)",spider(4)); show("K14",spider(1,1,1,1))
    show("S(6,4,1,1)",spider(6,4,1,1))
    # T exactly as par in solution.lean
    show("Lean T",[None]+[{12:10,14:12,15:12}.get(i,i-1) for i in range(1,23)])
    # caterpillars: path of m vertices, one leaf at i, two leaves at j (search for the paper's T1..T4 and size check)
    for m in range(8,20):
        n=m+3
        if n%2==0 or n>21: continue
        for j in range(2,m):
            for i in range(2,m):
                if i==j: continue
                e=[(x,x+1) for x in range(1,m)]+[(i,m+1),(j,m+2),(j,m+3)]
                par=tree(e); b=btypes(par)
                if len(b)==nparts(n) and j<=m+1-j: print("caterpillar path",m,"leaf",i,"two leaves",j,"n",n,"coeff",coeff(par,b),"b(4^4,3)",b.get((4,4,4,4,3)),"b(8,4,4,3)",b.get((8,4,4,3)),"b(16,3)",b.get((16,3)),flush=True)
