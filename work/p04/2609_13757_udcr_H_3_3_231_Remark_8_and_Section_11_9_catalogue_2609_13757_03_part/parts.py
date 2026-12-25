# split of the crossing count by classes of edges, over random twists
import numpy as np,itertools
from collections import Counter
V=list(itertools.product(range(3),repeat=3));idx={v:i for i,v in enumerate(V)}
E=[(idx[u],idx[v]) for u in V for v in V if u<v and sum(a!=b for a,b in zip(u,v))==1]
P=[(e,f) for e,f in itertools.combinations(E,2) if len({*e,*f})==4]
def cl(e): return [i for i in range(3) if V[e[0]][i]!=V[e[1]][i]][0]
def key(e,f):
    i,j=sorted((cl(e),cl(f)))
    others=[k for k in range(3) if k not in (i,j)]
    full=all(V[e[0]][k]!=V[f[0]][k] for k in others)
    return (i,j) if full else 'planar'
K=[key(e,f) for e,f in P];names=sorted(set(K),key=str)
M=np.array([[k==n for n in names] for k in K],float)
print(names,M.sum(0))
a,b,c,d=[np.array([p[i][j] for p in P]) for i,j in ((0,0),(0,1),(1,0),(1,1))]
Va=np.array(V);w=np.exp(2j*np.pi*np.arange(3)/3)/np.sqrt(3)
def cnt(T):
    pos=sum(np.exp(1j*T[:,i])[:,None]*w[Va[:,i]][None,:] for i in range(3))
    A,B,C,D=pos[:,a],pos[:,b],pos[:,c],pos[:,d]
    cr=lambda p,q,r:((q-p).conj()*(r-p)).imag
    return ((cr(A,B,C)*cr(A,B,D)<0)&(cr(C,D,A)*cr(C,D,B)<0)).astype(float)@M
rng=np.random.default_rng(1);H=Counter()
for _ in range(60):
    T=np.zeros((400,3));T[:,1:]=rng.random((400,2))*2*np.pi/3
    for r in cnt(T): H[tuple(int(x) for x in r)]+=1
for k,v in sorted(H.items(),key=lambda t:-t[1]): print(k,sum(k),v)
