# Independent recomputation from the written description (no code shared with example.py or the Lean file).
from itertools import combinations
from collections import Counter
def order_map(i,j):
    return dict(zip([x for x in range(5) if x!=i],[x for x in range(5) if x!=j]))
def build(m):
    C=lambda c:('C',c%m); G={}
    def glue(s,i,t,j):
        assert (s,i)!=(t,j) and (s,i) not in G and (t,j) not in G
        G[s,i]=(t,j,order_map(i,j)); G[t,j]=(s,i,order_map(j,i))
    for c in range(m):
        for j in range(3):
            b=('B',c,j); glue(b,0,b,1); glue(b,2,b,3); glue(b,4,C(c),j)
        glue(C(c),4,C(c+1),3)
    return G
def analyse(G):
    P=sorted({s for s,_ in G}, key=str); assert len(G)==5*len(P)
    # connectivity
    seen={P[0]}; st=[P[0]]
    while st:
        s=st.pop()
        for i in range(5):
            t=G[s,i][0]
            if t not in seen: seen.add(t); st.append(t)
    assert len(seen)==len(P)
    fv=[]; ok=True; classes={}
    for k in range(1,6):
        # ordered faces via DFS on (pentachoron, increasing tuple) tracking orientation of labels
        done={}; n=0
        for s in P:
            for f in combinations(range(5),k):
                if (s,f) in done: continue
                n+=1; done[s,f]=f; st=[(s,f)]; comp=[(s,f)]
                while st:
                    (t,g)=st.pop(); w=done[t,g]   # w: ordered image of the base face
                    for i in range(5):
                        if i in g: continue
                        u,_,p=G[t,i]; w2=tuple(p[x] for x in w); g2=tuple(sorted(w2))
                        if (u,g2) in done:
                            if done[u,g2]!=w2: ok=False
                        else: done[u,g2]=w2; st.append((u,g2)); comp.append((u,g2))
                classes.setdefault(k,[]).append(comp)
        fv.append(n)
    return fv,ok,classes
for m in range(1,7):
    fv,ok,cl=analyse(build(m)); n=4*m
    print(m,"f =",fv,"no nontrivial self-identification:",ok,"f0 - (f4/2+4) =",fv[0]-n/2-4)
    if m==3:
        for c in cl[1]: print("  vertex class size",len(c),c if len(c)<3 else "")
        print("  edge class sizes",sorted(Counter(len(c) for c in cl[2]).items()))
