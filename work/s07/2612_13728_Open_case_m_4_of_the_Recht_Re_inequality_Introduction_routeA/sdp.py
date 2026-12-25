# symmetric SDP: lam -/+ W = SOS(words<=2) + sum w^T(E_i d_ij - E_iE_j)w' + sum w^T H w'
import sys, itertools, numpy as np, cvxpy as cp, scipy.sparse as sp
n=int(sys.argv[1]); sign=int(sys.argv[2]); useH=int(sys.argv[3]) if len(sys.argv)>3 else 1
c=1.0
for k in range(4): c*=n/(n-k)
def canon(w):
    d={};return tuple(d.setdefault(x,len(d)) for x in w)
W1=[()]+[(i,) for i in range(n)]
W2=W1+[(i,j) for i in range(n) for j in range(n)]
G=[(i,w) for i in range(n) for w in W1]
def pcanon(a,b):   # orbit of ordered pair, symmetrised
    def f(a,b):
        d={};return (tuple(d.setdefault(x,len(d)) for x in a),tuple(d.setdefault(x,len(d)) for x in b))
    return min(f(a,b),f(b,a))
def orbits(idx,key):
    N=len(idx);d={};pos=[]
    for a in range(N):
        for b in range(N):
            o=pcanon(key(idx[a]),key(idx[b])); d.setdefault(o,len(d)); pos.append(d[o])
    return d,sp.csr_matrix((np.ones(N*N),(range(N*N),pos)),shape=(N*N,len(d))),np.array(pos).reshape(N,N)
key0=lambda w:w; keyG=lambda u:(u[0],)+u[1]
eqs={}
def add(word,var,coef):
    w=min(canon(word),canon(word[::-1]))
    e=eqs.setdefault(w,{}); e[var]=e.get(var,0)+coef
blocks=[]
def mk(idx,key,name):
    d,A,pos=orbits(idx,key); y=cp.Variable(len(d)); N=len(idx)
    M=cp.reshape(A@y,(N,N),order='C'); blocks.append((name,y,d,A,N)); return pos
p0=mk(W2,key0,'Y'); 
for a,u in enumerate(W2):
    for b,v in enumerate(W2): add(u[::-1]+v,('Y',p0[a,b]),1)
pG=mk(G,keyG,'G')
for a,(i,u) in enumerate(G):
    for b,(j,v) in enumerate(G):
        if i==j: add(u[::-1]+(i,)+v,('G',pG[a,b]),1)
        add(u[::-1]+(i,j)+v,('G',pG[a,b]),-1)
if useH:
    pH=mk(W1,key0,'H')
    for a,u in enumerate(W1):
        for b,v in enumerate(W1):
            add(u[::-1]+v,('H',pH[a,b]),1)
            for k in range(n): add(u[::-1]+(k,)+v,('H',pH[a,b]),-1)
ys={b[0]:b[1] for b in blocks}; lam=cp.Variable()
cons=[]
for w,e in eqs.items():
    r=0
    # total number of distinct words in orbit (and reversal)
    if w==(): r=lam
    if w==(0,1,2,3): r=-sign*c*n*(n-1)*(n-2)*(n-3)
    cons.append(sum(co*ys[v[0]][v[1]] for v,co in e.items())==r)
for nm,y,d,A,N in blocks:
    M=cp.reshape(A@y,(N,N),order='C'); cons.append((M+M.T)/2>>0)
pr=cp.Problem(cp.Minimize(lam),cons); pr.solve(solver=cp.CLARABEL)
print(n,sign,useH,pr.status,lam.value)
for nm,y,d,A,N in blocks:
    print(nm,N,'eigs',np.round(np.linalg.eigvalsh((A@y.value).reshape(N,N)),6))
    if len(sys.argv)>4:
        for o,k in d.items(): print('  ',o,y.value[k])
