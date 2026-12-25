import numpy as np, networkx as nx, itertools as it
from pairs import L2
def ev(G): return np.linalg.eigvalsh(L2(nx.convert_node_labels_to_integers(G)))
def has(w,x): return min(abs(w-x))<1e-6
K=nx.complete_graph
for a in range(2,7):
  for b in range(a,7):
    w=ev(nx.cartesian_product(K(a),K(b))); s=[a+b+e*((a-b)**2+4)**.5 for e in(1,-1)]
    if a==b>=3: s+=[(5*a+e*(a*a+16)**.5)/2 for e in(1,-1)]
    print("rook",a,b,[has(w,x) for x in s],"pair-integral",np.abs(w-np.round(w)).max()<1e-6)
for n in range(5,11):
    w=ev(nx.line_graph(K(n))); print("T",n,[has(w,(5*n-2+e*((n-2)**2+32)**.5)/2) for e in(1,-1)],"pair-integral",np.abs(w-np.round(w)).max()<1e-6, sorted({round(float(x),4) for x in w if abs(x-round(x))>1e-6}))
