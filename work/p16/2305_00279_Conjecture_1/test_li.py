import sys,numpy as np,networkx as nx
from pairs import isint
from irreps import spectrum
from nu import nu,schur
for fn in sys.argv[1:]:
    tot=pi=0
    for line in open(fn):
        if line[0]=='#': continue
        g=line.split()[0]; H=nx.from_graph6_bytes(g.encode()); n=len(H); tot+=1
        # both ends: lowest (G) and, through the complement, highest
        w=n*(n-1)//2  # A on (n-2,2)
        m=H.number_of_edges(); L2spec=m-spectrum((n-2,2),list(H.edges),n)
        ok=np.abs(L2spec-np.round(L2spec)).max()<1e-7
        out=[]
        for GG in (H,nx.complement(H)):
            G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(GG.edges)
            L=nx.laplacian_matrix(G,nodelist=range(n)).toarray().astype(float); e,U=np.linalg.eigh(L); lam=int(round(e[1])); E=U[:,abs(e-lam)<1e-7]
            s=min(schur(E@(z/np.linalg.norm(z)),L,E,lam) for z in np.random.randn(1 if E.shape[1]==1 else 300,E.shape[1]))
            v=nu(G,L); out+=[f"lam={lam} mult={E.shape[1]} nu={v:.4f} schur={s:.4f}"+(" !!nu>=2lam" if v>2*lam-1e-9 else "")+(" S+" if s>-1e-9 else "")]
        if ok:
            pi+=1; tri=[]
            for lam_ in [(n-3,3),(n-3,2,1),(n-4,4)]:
                a=spectrum(lam_,list(H.edges),n); tri.append(bool(np.abs(a-np.round(a)).max()<1e-7))
        print(g,"PAIRS INTEGRAL, further irreps:"+str(tri) if ok else "",*out,sep=" | ")
    print("##",fn,"graphs",tot,"pair-integral",pi,flush=True)
