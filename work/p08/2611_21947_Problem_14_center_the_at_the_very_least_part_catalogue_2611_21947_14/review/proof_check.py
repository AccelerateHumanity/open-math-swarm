# Independent review checks. (a), (b) exact; (c) floating point, illustration only.
import itertools, random, math
import sympy as sp, numpy as np
from scipy.optimize import minimize
random.seed(12345)
# (a) the two-variable identity of the rank lemma: only the zero solution
x,y=sp.symbols('x y'); W=sp.symbols('A B C D E F'); A,B,C,Dd,E,F=W
P=sp.Poly(sp.expand((A*x+B*y)*(-x-y)**5+(C*x+Dd*y)*x**5+(E*x+F*y)*y**5),x,y)
print('(a)',sp.solve(P.coeffs(),W,dict=True))
# (b) rank of the contact matrix over the FULL grid mod p; full rank mod p implies full rank over Q
p=2147483629
def rank(M):
    M=[r[:] for r in M]; r=0
    for c in range(len(M[0])):
        k=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; inv=pow(M[r][c],-1,p); M[r]=[v*inv%p for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                f=M[i][c]; M[i]=[(a-f*b)%p for a,b in zip(M[i],M[r])]
        r+=1
    return r
for n in (2,3,4):
    for t in range(6):
        while True:
            u=[[random.randint(-20,20) for _ in range(n)] for _ in range(n)]
            if sp.Matrix(u).det()!=0: break
        u.append([-sum(c) for c in zip(*u)])
        rows=[]
        for a in itertools.product(range(7),repeat=n):
            s=[sum(i*j for i,j in zip(a,v)) for v in u]; rows.append([s[j]**5*s[k]%p for j in range(n+1) for k in range(n)])
        # transpose: n(n+1) rows
        R=rank([list(c) for c in zip(*rows)]); assert R==n*(n+1); 
    print('(b) n',n,'rank',R,'of',n*(n+1),'parameters',n*n,'|A|',7**n)
# (c) n=2: numerical d_ctr(T,M). A tight simplex is given by linear y_j, sum y_j=0, offsets d_j=h_M(y_j).
th=np.linspace(0,2*np.pi,20001)[:-1]; U=np.stack([np.cos(th),np.sin(th)])
def dist(g,tries=60,seed=1):          # g = gauge of M on columns
    bd=U/g(U); rng=np.random.default_rng(seed)
    def lam(v):
        Y=v.reshape(2,2); Y3=np.vstack([Y,-Y.sum(0)])
        if abs(np.linalg.det(Y))<1e-9: return 1e6
        h=(Y3@bd).max(1); S=h.sum(); Y3=Y3/S; d=h/S
        V=np.linalg.solve(Y3[:2],np.eye(3)[:2]-d[:2,None])   # columns = vertices
        return g(V).max()
    best=9
    for _ in range(tries):
        r=minimize(lam,rng.normal(size=4),method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-12,maxiter=6000,maxfev=6000))
        r=minimize(lam,r.x,method='Nelder-Mead',options=dict(xatol=1e-11,fatol=1e-13,maxiter=6000,maxfev=6000))
        best=min(best,r.fun)
    return best
print('(c) disc (2):',dist(lambda X:np.sqrt((X**2).sum(0)),10),' square (1+sqrt2):',dist(lambda X:np.abs(X).max(0),40))
rng=np.random.default_rng(7); G=np.array(list(itertools.product(range(7),repeat=2)),float)
for t in range(3):
    c2=np.exp(rng.normal(size=49)*2)
    if t==2: c2=np.exp(rng.normal(size=49)*0.01)*1e-6; c2[[1,7]]=1  # near x^6+y^6
    for s in range(1):
        S=(G.T*c2)@G; L=np.linalg.inv(np.linalg.cholesky(S))      # affine normalisation, harmless
        H=G@L.T
        print('(c) generic M',t,dist(lambda X:((c2[:,None]*(H@X)**6).sum(0))**(1/6)))
