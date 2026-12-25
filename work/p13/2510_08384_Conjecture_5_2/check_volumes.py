"""Numerical check (not part of the proof) of volume additivity under *_m.

A one-row motif is an arc (x(t),y(t),z(t)), 0<=x<=1, y in R/Z (lifted), |z|<1, from (0,0,0) to (1,0,0),
with interior in 0<x<1.  A word of motifs is concatenated in x and closed up in T^2 x I.  T^2 x I is
embedded in S^3 as a neighbourhood of a round torus; f(l) = core circle, f(m) = axis (closed at infinity,
drawn as a large polygon).  The 3-component link is projected generically and passed to SnapPy.
"""
import math, random, sys, itertools
import numpy as np, snappy
from spherogram import Crossing, Strand, Link

def stitch(sign, a=0.13, h=0.72, d=0.5, n=48):
    # standard stockinette curve; both ends moved to the common point (0,0,0)
    P=[]
    for i in range(n+1):
        t=i/n; x=t+a*math.sin(4*math.pi*t); y=h*(math.cos(2*math.pi*t)-1)
        w=min(1,min(x,1-x)/0.04) if 0<x<1 else 0
        P.append((x,y,sign*d*math.cos(4*math.pi*t)*w))
    return np.array(P)

def rnd(k, rng):
    P=[(0,0,0)]+[(rng.uniform(.08,.92),rng.uniform(-1.1,1.1),rng.uniform(-.8,.8)) for _ in range(k)]+[(1,0,0)]
    P=np.array(P); Q=[]
    for p,q in zip(P,P[1:]):
        for s in range(14): Q.append(p+(q-p)*s/14)
    return np.array(Q+[P[-1]])

def link(motifs):
    N=len(motifs); pts=[]
    for i,m in enumerate(motifs):
        for x,y,z in m[:-1]: pts.append(((x+i)/N,y,z))
    def emb(x,y,z):
        r=1+0.6*z; a=2*math.pi*x; b=2*math.pi*y; rho=4+r*math.cos(b)
        return (rho*math.cos(a),rho*math.sin(a),r*math.sin(b))
    # refine in torus coordinates so that chords follow the torus
    ref=[]
    for p,q in zip(pts,pts[1:]+[(pts[0][0]+1,)+tuple(pts[0][1:])]):
        s=max(1,int(max(abs(q[0]-p[0])*60,abs(q[1]-p[1])*30))+1)
        for j in range(s): ref.append(tuple(p[c]+(q[c]-p[c])*j/s for c in range(3)))
    K=[emb(*p) for p in ref]
    core=[(4*math.cos(2*math.pi*i/60),4*math.sin(2*math.pi*i/60),0) for i in range(60)]
    axis=[(0.03,0.02,-30),(0.01,0.05,30),(40,1,30),(40,1.3,-30)]
    return [np.array(axis),np.array(core),np.array(K)]

def project(comps, seed=0):
    rng=np.random.default_rng(seed); Q,_=np.linalg.qr(rng.normal(size=(3,3)))
    if np.linalg.det(Q)<0: Q[:,0]*=-1
    C=[c@Q for c in comps]
    A=np.vstack(C); B=np.vstack([np.roll(c,-1,axis=0) for c in C])
    comp=np.concatenate([[i]*len(c) for i,c in enumerate(C)]); idx=np.concatenate([np.arange(len(c)) for c in C])
    n=len(A); on={i:[] for i in range(len(C))}; X=[]
    d=B-A
    for i in range(n):
        e=A[i+1:]-A[i]; dj=d[i+1:]
        den=d[i,0]*dj[:,1]-d[i,1]*dj[:,0]
        with np.errstate(all='ignore'):
            s=(e[:,0]*dj[:,1]-e[:,1]*dj[:,0])/den; t=(e[:,0]*d[i,1]-e[:,1]*d[i,0])/den
        for j in np.nonzero((s>1e-9)&(s<1-1e-9)&(t>1e-9)&(t<1-1e-9))[0]:
            J=i+1+j; zi=A[i,2]+s[j]*d[i,2]; zj=A[J,2]+t[j]*d[J,2]
            assert abs(zi-zj)>1e-7
            k=len(X); (u,v)=(i,J) if zi<zj else (J,i)    # u under, v over
            sg=d[u,0]*d[v,1]-d[u,1]*d[v,0]
            X.append((Crossing(k),sg)); 
            for seg,par in((i,s[j]),(J,t[j])): on[comp[seg]].append((idx[seg]+par,k,seg==u))
    for c in on:
        L=sorted(on[c]); m=len(L)
        for (_,k,un),(_,k2,un2) in zip(L,L[1:]+L[:1]):
            def out(k,un): return 2 if un else (1 if X[k][1]>0 else 3)
            def inn(k,un): return 0 if un else (3 if X[k][1]>0 else 1)
            X[k][0][out(k,un)]=X[k2][0][inn(k2,un2)]
    return Link([x for x,_ in X])

def vol(motifs):
    best=None
    for seed in range(4):
        L=project(link(motifs),seed); L.simplify('global'); M=L.exterior()
        assert M.num_cusps()==3
        for _ in range(12):
            if M.solution_type()=='all tetrahedra positively oriented':
                return float(M.volume()),len(L.crossings),True
            M.randomize()
        try: best=(float(M.volume()),len(L.crossings),False)
        except ValueError: best=(0.0,len(L.crossings),False)   # no hyperbolic structure found
    return best

if __name__=='__main__':
    k,p=stitch(1),stitch(-1); D={'k':k,'p':p}
    for w in ['k','p','kk','kp','pp','kkp','kkpp','kpkp']:
        print(w,vol([D[c] for c in w]),flush=True)
    rng=random.Random(5); pool=[]
    while len(pool)<10:
        m=rnd(rng.choice([3,4,5]),rng); v=vol([m])
        if v[2] and v[0]>1: pool.append((m,v[0])); print('random',len(pool)-1,v,flush=True)
    bad=0; tot=0; pos=0
    P=pool+[(k,vol([k])[0]),(p,vol([p])[0])]
    for i,j in itertools.combinations_with_replacement(range(len(P)),2):
        v=vol([P[i][0],P[j][0]]); err=v[0]-P[i][1]-P[j][1]; tot+=1; pos+=v[2]
        if v[2] and abs(err)>1e-6: bad+=1; print('BAD',i,j,v,err)
    print('pairs',tot,'positively oriented',pos,'violations',bad)
