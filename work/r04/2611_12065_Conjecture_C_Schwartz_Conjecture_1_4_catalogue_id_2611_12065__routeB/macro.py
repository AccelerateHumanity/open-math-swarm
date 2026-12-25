# extract polygon structure of a good coloring; linear system for edge lengths; free parameters
import sys, sympy as sp
from plot import *
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def add(p,q): return (p[0]+q[0],p[1]+q[1])
def analyse(fn,k=-1,verbose=True):
    A,B,f,col=load(fn,k); g=cover(A,B,col); N=A*A+A*B+B*B; be=(A,B)
    L=mul(be,(1,1)); con=(L[0]+L[1],-L[1])
    def red(z,m=1):
        w=mul(z,con); n=3*N*m; t=mul(L,(w[0]//n,w[1]//n)); return (z[0]-m*t[0],z[1]-m*t[1])
    def canon(z,m=1):
        b=red(z,m)
        for _ in range(2): z=mul((-1,1),z); b=min(b,red(z,m))
        return b
    # face = (z,k): triangle z,z+Dk,z+D(k+1) color
    def color(z,k): return sgn([g(z),g(add(z,D[k%6])),g(add(z,D[(k+1)%6]))])
    # sgn depends on order; ccw order => orientation
    def rays(z): return [k for k in range(6) if color(z,k)!=color(z,k-1)]
    cones={canon((0,0)):0,canon(be):1,canon(mul(be,(0,1))):2,canon(mul(be,(1,1))):2}
    cones={canon((0,0)):0,canon(be):1}; cones.setdefault(canon(mul(be,(0,1))),2)
    def real(z):
        r=rays(z); return len(r) in(4,6)
    # half edges: from real vertex z along ray k to next real vertex
    def edge(z,k):
        n=0; w=z
        while True:
            w=add(w,D[k]); n+=1
            if real(w) or canon(w) in cones: return w,n
    def ekey(z,k):
        w,n=edge(z,k); return canon(add(z,w),2)
    # polygons: trace face boundary with sector between ray k and next ray
    polys={}
    verts={canon(z) for z in col if real(z) or canon(z) in cones}
    for z in verts:
        rs=rays(z)
        for i,k in enumerate(rs):
            k2=rs[(i+1)%len(rs)]
            # polygon in sector k..k2, traverse ccw from z along k
            path=[];w,d=z,k
            while True:
                w2,n=edge(w,d); path.append((w,d,n))
                back=(d+3)%6; r2=rays(w2)
                # next: interior on left; next ray clockwise from back
                j=(r2.index(back)-1)%len(r2); w,d=w2,r2[j]
                if (w,d)==(z,k): break
            # orbit key: centroid*? use sum of vertices times 1 -> key from sorted canonical edge keys
            cx=(sum(p[0][0] for p in path),sum(p[0][1] for p in path)); m=len(path)
            key=(m,canon(cx,m))
            polys.setdefault(key,(path,color(z,k)))
    return dict(A=A,B=B,f=f,polys=polys,edge=edge,ekey=ekey,canon=canon,cones=cones,rays=rays,color=color,verts=verts,N=N,be=be,real=real)
def area(path):
    w=[(p[0],p[1]) for p,_,_ in path]; return sum(w[i][0]*w[(i+1)%len(w)][1]-w[i][1]*w[(i+1)%len(w)][0] for i in range(len(w)))
def shape(path): return [(d,n) for _,d,n in path]
def flowers(S):
    """polygon orbits lying in flowers, and equalities forced by 6-fold symmetry of the flower outline"""
    can=S['canon']; be=S['be']; res=[]
    key=lambda path: (len(path),can((sum(p[0][0] for p in path),sum(p[0][1] for p in path)),len(path)))
    for t,c0 in enumerate([(0,0),be,mul(be,(0,1))]):
        nn=lambda v:(lambda x,y:x*x+x*y+y*y)(v[0]-c0[0],v[1]-c0[1])
        def trace(z,k):
            path=[];w,d=z,k
            while True:
                w2,n=S['edge'](w,d); path.append((w,d,n)); r2=S['rays'](w2); w,d=w2,r2[(r2.index((d+3)%6)-1)%len(r2)]
                if (w,d)==(z,k): return path
        core=[trace(c0,k) for k in S['rays'](c0)] if len(S['rays'](c0))==6 else []
        if not core or not all(area(p)<=2 for p in core) : res.append((set(),[],None)); continue
        rot=lambda z:add(c0,mul((0,1),(z[0]-c0[0],z[1]-c0[1])))
        star=[(1,1),(-1,2),(-2,1),(-1,-1),(1,-2),(2,-1)]
        if not all(S['real'](add(c0,s)) for s in star) or not all(S['real'](add(c0,s)) for s in D): res.append((set(),[],None)); continue
        F={frozenset(p[0] for p in q):q for q in core}
        for s in star:
            z=add(c0,s)
            for k in S['rays'](z):
                q=trace(z,k); vs=frozenset(p[0] for p in q)
                if all(nn(v)<=3 for v in vs): F[vs]=q
        ch=True
        while ch:
            ch=False; inn={}
            # directed edges inside
            de={(p[0],q[(i+1)%len(q)][0]) for q in F.values() for i,p in enumerate(q)}
            for (u,v) in list(de):
                if (v,u) in de: continue
                d=next(k for k in range(6) if S['edge'](v,k)[0]==u and k in S['rays'](v))
                q=trace(v,d); vs=frozenset(p[0] for p in q)
                orb=[q];ok=vs not in F
                for _ in range(5):
                    q0=orb[-1]; z,k,_n=q0[0]; z2=rot(z);k2=(k+1)%6
                    if not (S['real'](z2) or can(z2) in S['cones']) or k2 not in S['rays'](z2) or S['color'](z,k)!=S['color'](z2,k2): ok=False;break
                    q1=trace(z2,k2)
                    if {rot(p[0]) for p in q0}!={p[0] for p in q1}: ok=False;break
                    orb.append(q1)
                if ok and max(nn(w) for w in vs)<S['N']*1.01:
                    for q1 in orb: F[frozenset(p[0] for p in q1)]=q1
                    ch=True;break
        de={(p[0],q[(i+1)%len(q)][0]):p for q in F.values() for i,p in enumerate(q)}
        eq=[];ab=set()
        for (u,v),p in de.items():
            if (v,u) in de: continue
            z,k,n=p; ab.add(n)
            eq.append((S['ekey'](z,k),S['ekey'](rot(z),(k+1)%6)))
        res.append(({key(q) for q in F.values()},eq,(max(nn(v) for vs in F for v in vs),sorted(ab))))
    return res
def system(S,use=(0,1,2)):
    import numpy as np
    fl=flowers(S); fk=set();eq=[]
    for t in use: fk|=fl[t][0]; eq+=fl[t][1]
    out=[(p,c) for kk,(p,c) in S['polys'].items() if kk not in fk]
    ed=sorted({S['ekey'](p,d) for path,c in out for p,d,n in path}); ix={e:i for i,e in enumerate(ed)}
    rows=[]
    for path,c in out:
        r1=[0]*len(ed);r2=[0]*len(ed)
        for p,d,n in path: j=ix[S['ekey'](p,d)]; r1[j]+=D[d][0]; r2[j]+=D[d][1]
        rows+=[r1,r2]
    for a,b in eq:
        if a!=b and a in ix and b in ix: r=[0]*len(ed); r[ix[a]]=1;r[ix[b]]=-1; rows.append(r)
    rk=np.linalg.matrix_rank(np.array(rows)) if rows else 0
    return fl,out,ed,rows,len(ed)-rk
if __name__=='__main__':
    n=len(open(sys.argv[1]).read().strip().split('\n')); seen={}
    for k in range(n):
        try:
            S=analyse(sys.argv[1],k); fl,out,ed,rows,dim=system(S)
        except Exception as ex: print(k,'ERR',repr(ex)); continue
        print(k,(S['A'],S['B']),'f',S['f'],'eta %.2f'%(S['f']**2/2/S['N']),'flowers',[f[2] for f in fl],'outside',len(out),'dim',dim)
