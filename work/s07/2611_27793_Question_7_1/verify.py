# Checks the counterexample: H = complement of the prism C_m x K_2 (m=7).
import random, networkx as nx
I=[1,1]
for n in range(2,41): I.append(I[-1]+(n-1)*I[-2])
for m in range(2,12): print("n",2*m,"matchings",I[2*m],"2^{e(J)}",8**m,I[2*m]>8**m)
def extend(M,n):
    f=list(range(n))
    for a,b in M: f[a]=b;f[b]=a
    fx=[x for x in range(n) if f[x]==x]
    for a,b in zip(fx[::2],fx[1::2]): f[a]=b;f[b]=a
    return f
def embed(f,g):
    # each even cycle v_0..v_{2k-1} goes to k new columns, v_0..v_{k-1} in row 0, back in row 1
    n=len(f);pos={};col=0
    for s in range(n):
        if s in pos: continue
        c=[s];x=f[s];t=1
        while x!=s: c.append(x);x=(g if t else f)[x];t^=1
        k=len(c)//2; assert len(c)==2*k
        for i,v in enumerate(c): pos[v]=(col+i,0) if i<k else (col+2*k-1-i,1)
        col+=k
    return pos
def randmatch(n):
    p=list(range(n));random.shuffle(p);k=random.randint(0,n//2)
    return [(p[2*i],p[2*i+1]) for i in range(k)]
for m in range(4,12):
    J=nx.circular_ladder_graph(m)   # nodes i and i+m
    H=nx.complement(J)
    assert nx.is_connected(H) and H.number_of_edges()==m*(2*m-1)-3*m
    for _ in range(4000):
        A,B=randmatch(2*m),randmatch(2*m)
        pos=embed(extend(A,2*m),extend(B,2*m))
        assert len(set(pos.values()))==2*m and all(0<=c<m for c,_ in pos.values())
        q={v:c+m*r for v,(c,r) in pos.items()}
        assert all(J.has_edge(q[a],q[b]) for a,b in A+B)
print("embedding verified on random pairs")
