"""Sanity test of Lemma 2: billiard maps of smooth convex tables that C^0-converge to a
polygon converge to the polygon's billiard map near chords joining two open edges.
Table m: level set {G_m = 1}, G_m(x) = (sum_i <n_i,x>_+^m)^(1/m), normalised to length 1."""
import numpy as np
V0=np.array([[0,0],[1,-.1],[1.3,.7],[.4,1.2],[-.3,.6]],float)
def normals(V):
    N=[]
    for a,b in zip(V,np.roll(V,-1,0)):
        d=b-a; n=np.array([d[1],-d[0]]); N.append(n/np.dot(n,a))
    return np.array(N)
def curve(V,m,M=400001):
    c=V.mean(0); W=V-c; N=normals(W)
    t=np.linspace(0,2*np.pi,M)+np.arctan2(*(0.6*W[0]+0.4*W[1])[::-1])
    U=np.stack([np.cos(t),np.sin(t)],1); H=np.maximum(U@N.T,0); mx=H.max(1)
    g=mx if m is None else mx*((H/mx[:,None])**m).sum(1)**(1/m)
    X=U/g[:,None]; s=np.r_[0,np.cumsum(np.hypot(*np.diff(X,axis=0).T))]
    return s/s[-1],X/s[-1]
def ev(c,q): q=q%1; return np.array([np.interp(q,c[0],c[1][:,k]) for k in(0,1)])
def tan(c,q,h=2e-5):
    d=ev(c,q+h)-ev(c,q-h); return d/np.hypot(*d)
def bmap(c,q,p):
    x,T=ev(c,q),tan(c,q); u=p*T+np.sqrt(1-p*p)*np.array([-T[1],T[0]])
    f=lambda Q:(lambda d:u[0]*d[1]-u[1]*d[0])(ev(c,Q)-x)
    lo,hi=q+1e-4,q+1-1e-4   # f<0 before the exit point, >0 after
    for _ in range(50):
        mid=(lo+hi)/2
        if f(mid)<0: lo=mid
        else: hi=mid
    return lo%1,float(u@tan(c,lo))
rng=np.random.default_rng(1); P=curve(V0,None)
corners=[P[0][np.argmin(np.hypot(*(P[1]*1-w).T))] for w in (V0-V0.mean(0))/ (np.hypot(*(V0-np.roll(V0,-1,0)).T).sum())]
dist=lambda q:min(abs((q-c+.5)%1-.5) for c in corners)
pts=[]
while len(pts)<200:
    q,p=rng.random(),rng.uniform(-.95,.95)
    if dist(q)>.02 and dist(bmap(P,q,p)[0])>.02: pts.append((q,p))
ref=[bmap(P,*x) for x in pts]
for m in (20,80,320,1280,5120):
    C=curve(V0,m); g=np.linspace(0,1,5000)
    c0=max(np.hypot(*(ev(C,t)-ev(P,t))) for t in g)
    e=[(abs((a-c+.5)%1-.5),abs(b-d)) for (a,b),(c,d) in zip((bmap(C,*x) for x in pts),ref)]
    print(f"m={m:5d}  C0 dist={c0:.2e}  max|dQ|={max(x[0] for x in e):.2e}  max|dP|={max(x[1] for x in e):.2e}")
