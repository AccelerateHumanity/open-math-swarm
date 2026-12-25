"""PROOF review: closure of the trap in the 12-vertex cubic graph R and in R x K_{1,1}, R x K_{2,2} (write-up, Section 2; not in Lean)."""
from collections import Counter
from itertools import combinations
def R():
    # cube on bit strings; corners 000 and 111 replaced by triangles
    E=[]; col=[]
    for u in range(8):
        for b in range(3):
            v=u^(1<<b)
            if u<v:
                a=('t',u,b) if u in(0,7) else u; c=('t',v,b) if v in(0,7) else v
                E.append((a,c)); col.append(b)         # b = proper colouring by direction
    for w in(0,7):
        for x,y in combinations(range(3),2):
            E.append((('t',w,x),('t',w,y))); col.append(3-x-y)
    return E,col
E0,pi=R()
tri=lambda e: all(isinstance(z,tuple) for z in e)
outer=lambda e: sum(isinstance(z,tuple) for z in e)==1
# trap on R: colour 2 on the six outer edges, 0/1 alternating on the hexagon, 0,0,1 on triangles
hexa=[e for e in E0 if not tri(e) and not outer(e)]; hc={}
cur=hexa[0]; end=cur[1]; c=0
while cur not in hc:
    hc[cur]=c; c^=1
    cur=next(e for e in hexa if end in e and e!=cur); end=cur[0] if cur[1]==end else cur[1]
trap0=[2 if outer(e) else hc[e] if e in hc else (1 if (e[0][2],e[1][2])==(1,2) else 0) for e in E0]
def psi(E,s):
    d=Counter()
    for (u,v),c in zip(E,s): d[u,c]+=1; d[v,c]+=1
    return sum(x*(x-1)//2 for x in d.values())
def run(t):
    if t==0: E,s,g=E0,trap0,pi
    else:
        E=[];s=[];g=[]
        for y in range(2*t):
            for (u,v),a,b in zip(E0,trap0,pi): E.append(((u,y),(v,y))); s.append(a if y==0 else b); g.append(b)
        for x in {z for e in E0 for z in e}:
            for i in range(t):
                for j in range(t): E.append(((x,i),(x,t+j))); c=3+(i+j)%t; s.append(c); g.append(c)
    D=3+t; deg=Counter(z for e in E for z in e)
    seen={tuple(s)}; st=[tuple(s)]
    while st:
        q=st.pop(); p=psi(E,q)
        for k in range(len(E)):
            for c in range(D):
                r=q[:k]+(c,)+q[k+1:]
                if r not in seen and psi(E,r)<=p: seen.add(r); st.append(r)
    print("Delta",D,"n",len(deg),"regular",set(deg.values())=={D},"proper Delta-colouring exists",psi(E,g)==0,"closure",len(seen),"psi",{psi(E,q) for q in seen})
for t in(0,1,2): run(t)
