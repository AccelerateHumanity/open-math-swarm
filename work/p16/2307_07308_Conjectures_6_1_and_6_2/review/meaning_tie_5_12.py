"""Exact check of the tie f(3;5,12)=f(4;5,12)=4: list the 5-regular graphs on 12 vertices with AC=4."""
import subprocess, numpy as np, networkx as nx, sympy as sp
for l in subprocess.run(["nauty-geng","-q","-d5","-D5","12"],capture_output=True).stdout.split():
    A=nx.to_numpy_array(nx.from_graph6_bytes(l)).astype(int)
    if np.linalg.eigvalsh(A)[-2]<1+1e-6:
        x=sp.symbols('x'); t=int(np.trace(A@A@A))//6
        print(l.decode(),"triangles",t,"charpoly",sp.factor(sp.Matrix(A).charpoly(x).as_expr()))
