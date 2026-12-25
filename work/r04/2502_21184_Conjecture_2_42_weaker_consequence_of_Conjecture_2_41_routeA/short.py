"""Shortest words (fewest letters m) with |mu|>=2 for R rows: layered search over vectors."""
import sys
Rr=int(sys.argv[1]); mx=int(sys.argv[2]); want=int(sys.argv[3]) if len(sys.argv)>3 else 2
import closure as K
from closure import T,nf,R
z=(0,)*R; s=nf({(z,0):1})
layer={(0,s):None}; hist=[layer]; found=0
par={}
def split(N):
    comp={}
    for (D,F),c in N: comp.setdefault(D,{})[(D,F)]=c
    return [nf(u) for u in comp.values()]
def back(k,n):
    path=[]
    while n>0:
        p=par[n,k]; path.append(p); k=p[0]; n-=1
    return path[::-1]
cur={(0,s)}
for n in range(1,mx+1):
    nx={}
    for (y0,V) in cur:
        d=dict(V)
        for y in range(y0,R):
            N=nf(T(d,y))
            if not N: continue
            nx.setdefault((y,N),((y0,V),y,None))
            for u in split(N): nx.setdefault((0,u),((y0,V),y,u[0][0][0]))
    for k,v in nx.items(): par[n,k]=v
    cur=set(nx)
    print(n,len(cur),max(abs(c) for y,V in cur for _,c in V),flush=True)
    for (y,V) in cur:
        if y==0 and not any(V[0][0][0]) and abs(V[0][1])>=want:
            path=back((0,V),n); cols=[];b=[0]*R;D0=z
            for _,y,D in path:
                b[y]+=1
                if D is not None:
                    a=[b[i]+(D[i]-(D[i-1] if i else 0))-(D0[i]-(D0[i-1] if i else 0)) for i in range(R)]
                    cols.append((tuple(a),tuple(b)));b=[0]*R;D0=D
            print("mu",V[0][1],"m",n,"cols (a,b):",cols); found+=1
    if found: break
