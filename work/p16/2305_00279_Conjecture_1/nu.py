import numpy as np, sys, itertools as it, networkx as nx, subprocess
from pairs import L2
def nu(G,L):
    n=len(L); P=list(it.combinations(range(n),2)); M=L2(G)
    Q=np.zeros((len(P),n))
    for k,(i,j) in enumerate(P): Q[k,i]=Q[k,j]=1
    q,_=np.linalg.qr(Q); M=M+1000*q@q.T
    return np.linalg.eigvalsh(M)[0]
def schur(f,L,E,lam):
    n=len(L); s=f@f; X=lam*(f**4).sum()-sum((f[i]-f[j])**2*(f[i]**2+f[j]**2) for i in range(n) for j in range(i) if L[i,j])
    # <u_f',(L-2lam)u_f'>=-(lam)(n-2); <1,..>=-2lam N ; general lam
    c=lam*s*s/(n*(n-1)); d=E.T@(f*f); return X+c+lam*(d@d)/(n-2)
if __name__=="__main__":
  for n in range(4,int(sys.argv[1])+1):
      cnt=bad=badS=0; worst=9; mn=9
      for line in subprocess.run(["nauty-geng","-cq",str(n)],capture_output=True,text=True).stdout.split():
          G=nx.from_graph6_bytes(line.encode())
          if not nx.is_connected(nx.complement(G)): continue
          L=nx.laplacian_matrix(G,nodelist=range(n)).toarray().astype(float); w,U=np.linalg.eigh(L); lam=w[1]
          G2=nx.Graph(); G2.add_nodes_from(range(n)); G2.add_edges_from(G.edges)
          v=nu(G2,L); cnt+=1; worst=min(worst,2-v/lam); mn=min(mn,v/lam-1)
          if v>2*lam-1e-9: bad+=1; print("nu>=2lam",line,lam,v)
          E=U[:,abs(w-lam)<1e-7]; sc=[schur(E@z/np.linalg.norm(z),L,E,lam) for z in ([np.ones(1)] if E.shape[1]==1 else np.random.randn(30,E.shape[1]))]
          if min(sc)>=-1e-10: badS+=1
      print(n,cnt,"nu>=2lam:",bad,"min(2-nu/lam)",worst,"min(nu/lam-1)",mn,"schur fails",badS,flush=True)
  