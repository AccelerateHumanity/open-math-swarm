# Literal finite evaluation of the Lean definitions on K_{d,d} and on the paper's Proposition 5.1 digraphs.
def analyse(V, adj):
    out={v:{w for w in V if (v,w) in adj} for v in V}; inn={v:{w for w in V if (w,v) in adj} for v in V}
    eul=all(len(out[v])==len(inn[v]) for v in V)
    ecc=[]
    for s in V:
        d={s:0}; q=[s]
        for x in q:
            for y in out[x]:
                if y not in d: d[y]=d[x]+1; q.append(y)
        if len(d)<len(V): return None
        ecc.append(max(d.values()))
    return eul, min(min(len(out[v]),len(inn[v])) for v in V), sum(ecc)/len(V)
def check(name,V,adj,X):
    bip=all((u in X)!=(v in X) for u,v in adj)
    r=analyse(V,adj); n=len(V)
    print(name,"n",n,"bip",bip,"(eul,delta,avec)",r,"avec-2n/(delta+1)",r and r[2]-2*n/(r[1]+1))
for d in (3,4):
    V=[(s,i) for s in 'xy' for i in range(d)]
    check(f"K{d}{d}",V,{(u,v) for u in V for v in V if u[0]!=v[0]},{v for v in V if v[0]=='x'})
for d in (3,4,5):
  for k in (3,6,12):
    V=[];A=set();X=set()
    for i in range(k):
        xs=[(i,'a'),(i,'c')]+[(i,'x',j) for j in range(d-1)]; ys=[(i,'b'),(i,'d')]+[(i,'y',j) for j in range(d-1)]
        V+=xs+ys; X|=set(xs)
        A|={(u,v) for u in xs for v in ys}|{(v,u) for u in xs for v in ys}
        A-={((i,p),(i,q)) for p,q in ('ab','bc','cd','da','ba')}
    A|={((i,'b'),((i+1)%k,'a')) for i in range(k)}
    check(f"D' delta={d} k={k}",V,A,X)
