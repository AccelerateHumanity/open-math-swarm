"""Independent check: iterate the NF-operator by the Lean definition (on all subsets) and by the
paper's Lemma 2.2 (complements of minimal vertex covers); test genuine isomorphism with the dumbbell."""
import itertools, networkx as nx
def maximal(face,N): # face: bytearray over masks, a lower set
    return [F for F in range(1<<N) if face[F] and not any(not F>>v&1 and face[F|1<<v] for v in range(N))]
def delta(fac,N):
    up=bytearray(1<<N)
    for f in fac: up[f]=1
    for v in range(N):
        for F in range(1<<N):
            if F>>v&1 and up[F^(1<<v)]: up[F]=1
    return bytearray(1-x for x in up)
def mvc(fac,N):
    full=(1<<N)-1; cov=bytearray(1 if all(C&f for f in fac) else 0 for C in range(1<<N))
    return {full^C for C in range(1<<N) if cov[C] and not any(C>>v&1 and cov[C^(1<<v)] for v in range(N))}
def graph(fac,N):
    if any(bin(f).count('1')>2 or not f for f in fac): return None
    g=nx.Graph(); g.add_nodes_from(range(N)) # an isolated vertex (face or not) also blocks isomorphism
    for f in fac:
        vs=[v for v in range(N) if f>>v&1]
        if len(vs)==2: g.add_edge(*vs)
    return g
for n in range(2,9):
  for m in range(n,9):
    N=n+m
    if N>10: continue
    e=[(i,j) for i,j in itertools.combinations(range(N),2) if (i<n)==(j<n) or (i,j)==(0,n)]
    face=bytearray(1<<N); face[0]=1
    for v in range(N): face[1<<v]=1
    for i,j in e: face[1<<i|1<<j]=1
    f0=set(maximal(face,N)); assert f0=={1<<i|1<<j for i,j in e}
    G=graph(f0,N); fac=f0; iso=lab=None; q=0
    while lab is None:
        q+=1; new=set(maximal(delta(fac,N),N))
        if N<=8: assert new==mvc(fac,N)
        fac=new; g=graph(fac,N)
        if iso is None and g is not None and nx.is_isomorphic(g,G): iso=q
        if fac==f0: lab=q
    print(n,m,"iso",iso,"labelled",lab,"n+m+2 =",N+2,flush=True)
