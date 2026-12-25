"""Independent cross-check for n<=8: compute D for every connected graph in Python,
test multiquadratic splitting fields directly with PARI (no mod-p filter)."""
import subprocess, networkx as nx, cypari2
from analyze import fieldclasses
G6='/root/lab/tmp/nauty/pynauty-2.8.8.1/src/nauty2_8_8/geng'
res=set(); polys=set()
for n in range(2,9):
    for line in subprocess.run([G6,'-cq',str(n)],capture_output=True,text=True).stdout.split():
        G=nx.from_graph6_bytes(line.encode()); V=list(G)
        nb=[(1<<i)|sum(1<<V.index(u) for u in G[v]) for i,v in enumerate(V)]
        full=(1<<n)-1; c=[0]*(n+1); dom=[0]*(1<<n)
        for S in range(1,1<<n):
            low=S&-S; v=low.bit_length()-1; dom[S]=dom[S^low]|nb[v]
            if dom[S]==full: c[bin(S).count('1')]+=1
        polys.add(tuple(c))
for c in polys:
    ok,cl=fieldclasses(list(c))
    if ok: res.add(tuple(sorted(cl)))
print(len(polys),"distinct polys;", "multiquadratic fields:",sorted(res))
