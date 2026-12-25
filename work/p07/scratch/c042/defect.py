# search strongly connected aperiodic digraphs whose adjacency matrix has a nontrivial Jordan block at -1 (p=2) or at a primitive cube root of unity (p=3)
import itertools, sympy as sp, networkx as nx, random
x=sp.symbols('x')
def check(A):
    n=len(A); M=sp.Matrix(A)
    G=nx.DiGraph(); G.add_nodes_from(range(n))
    for i in range(n):
        for j in range(n):
            if A[i][j]: G.add_edge(i,j)
    if not nx.is_strongly_connected(G): return None
    cp=M.charpoly(x).as_expr()
    res=[]
    for p,phi in [(2,x+1),(3,x**2+x+1),(5,x**4+x**3+x**2+x+1)]:
        q,r=sp.div(cp,phi**2,x)
        if r==0:
            # geometric multiplicity: nullity of phi(M) over Q equals deg(phi)*geom mult
            PM=sp.zeros(n)
            coeffs=sp.Poly(phi,x).all_coeffs()
            for c in coeffs: PM=PM*M+c*sp.eye(n)
            nul=n-PM.rank()
            alg=0; c2=cp
            while sp.div(c2,phi,x)[1]==0: c2=sp.div(c2,phi,x)[0]; alg+=1
            if nul//sp.degree(phi,x) < alg: res.append((p,alg,nul//sp.degree(phi,x)))
    return res, nx.is_aperiodic(G)
if __name__=="__main__":
    found=0
    for n in [3,4]:
        for ent in itertools.product(range(3),repeat=n*n):
            A=[list(ent[i*n:(i+1)*n]) for i in range(n)]
            r=check(A)
            if r and r[0]:
                print(n,A,r); found+=1
                if found>6: raise SystemExit
    