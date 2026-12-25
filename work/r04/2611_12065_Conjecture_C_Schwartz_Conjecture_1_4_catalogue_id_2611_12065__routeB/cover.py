# for each sampled coloring with 3 flowers and dim 4: range of a/b (beta=a+b alpha) over the positive cone
import sys, numpy as np
from collections import deque
from scipy.optimize import linprog
from macro import *
def betafun(S,fl,out,ed):
    """beta as two integer vectors in the edge variables"""
    ix={e:i for i,e in enumerate(ed)}; m=len(ed); can=S['canon']; be=S['be']; cs=[(0,0),be]
    fk=set(ed)
    def nbrs(z):
        for k in S['rays'](z):
            e=S['ekey'](z,k)
            if e in ix: yield S['edge'](z,k)[0],k,ix[e]
    rot=lambda c0,z:add(c0,mul((0,1),(z[0]-c0[0],z[1]-c0[1])))
    def isv(z): return S['real'](z) or can(z) in S['cones']
    def bfs(s,goal):
        pre={s:None};q=deque([s])
        while q:
            z=q.popleft()
            if goal(z):
                v=np.zeros((2,m),int)
                y=z
                while pre[y]: y0,k,i=pre[y]; v[0,i]+=D[k][0]; v[1,i]+=D[k][1]; y=y0
                return z,v
            for w,k,i in nbrs(z):
                if w not in pre and max(abs(w[0]),abs(w[1]))<4*(S['A']+S['B']): pre[w]=(z,k,i); q.append(w)
        return None,None
    A1=np.array([[0,-1],[1,1]]) # mult by alpha
    # boundary vertices of flowers
    bd=[]
    for t in (0,1):
        c0=cs[t]
        if fl[t][2] is None: bd.append({c0:np.zeros((2,m),int)}); continue
        r2=fl[t][2][0]; dd={}
        nn=lambda v:(lambda x,y:x*x+x*y+y*y)(v[0]-c0[0],v[1]-c0[1])
        R=int((r2*4/3)**.5)+2
        for x in range(-R,R+1):
            for y in range(-R,R+1):
                z=add(c0,(x,y))
                if nn(z)==r2 and isv(z) and any(True for _ in nbrs(z)):
                    # path along outside graph from z to rot(z)
                    w,v=bfs(z,lambda u:u==rot(c0,z))
                    if w is None: continue
                    # p=z-c0; alpha p - p = v => p = v/(alpha-1) ; alpha-1=alpha^2; inverse = alpha^4
                    dd[z]=np.linalg.matrix_power(A1,4)@v
        bd.append(dd)
    z0=next(iter(bd[0])); w,v=bfs(z0,lambda u:u in bd[1])
    if w is None: return None
    return bd[0][z0]+v-bd[1][w]
def lens(S,out,ed):
    ix={e:i for i,e in enumerate(ed)}; x=np.zeros(len(ed),int)
    for path,c in out:
        for p,d,n in path: x[ix[S['ekey'](p,d)]]=n
    return x
def rng(rows,bf):
    r=[];m=bf.shape[1]
    A=np.vstack([np.array(rows),bf[1:2]]); b=np.zeros(len(A)); b[-1]=1
    for s in(1,-1):
        q=linprog(s*bf[0],A_eq=A,b_eq=b,bounds=[(0,None)]*m,method='highs'); r.append(round(s*q.fun,4) if q.status==0 else (None if q.status!=3 else -s*1e9))
    return r
if __name__=='__main__':
    for fn in sys.argv[1:]:
        n=len(open(fn).read().strip().split('\n'))
        for k in range(n):
            try:
                S=analyse(fn,k); fl,out,ed,rows,dim=system(S)
                if dim<4: continue
                bf=betafun(S,fl,out,ed); x=lens(S,out,ed)
                if bf is None: print(fn,k,'nobeta'); continue
                assert tuple(bf@x)==S['be'],(bf@x,S['be'])
                assert not (np.array(rows)@x).any()
                print(fn,k,S['be'],'f',S['f'],'out',len(out),'dim',dim,[f[2] for f in fl],'a/b range',rng(rows,bf),flush=True)
            except Exception as ex: print(fn,k,'ERR',repr(ex))
