"""Hecke-point simulation (d=2) of Lambda_prim = {x/h : (x,h) primitive in L, 1<=h<=3}.
L = p^{-1/3} {(a,b,c) in Z^3 : c = r a + s b mod p}, r,s uniform: equidistributes to Haar as p->oo.
Prints mean / variance of the number of points in a square of side S, P(empty), and the share of samples
having a collinear triple.  Heuristic illustration only; the proof does not use it."""
import numpy as np, math, itertools
rng=np.random.default_rng(1); p=1000003; sc=p**(1/3); S=0.9; N=4000
M=int(3*S/2*sc)+1
A,B=np.meshgrid(np.arange(-M,M+1),np.arange(-M,M+1),indexing="ij"); A=A.ravel();B=B.ravel()
H0=int(math.ceil(sc)); H1=int(3*sc)
def prim(a,b,c,r,s):
    # primitive in L: no v/q in L for q>1. As p is prime and v is short (<p), v/q in L iff q | gcd(a,b,c).
    return math.gcd(a,b,c)==1
def coll(P):
    for u,v,w in itertools.combinations(P,3):
        (a,b,c),(d,e,f),(g,h,i)=u,v,w
        if a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)==0: return True
    return False
cnt=[];cols=0;ge3=0
for _ in range(N):
    r,s=map(int,rng.integers(0,p,2)); c=(r*A+s*B)%p
    m=(c>=H0)&(c<=H1)&(np.abs(A)<=S/2*c)&(np.abs(B)<=S/2*c)
    P=[(int(a),int(b),int(z)) for a,b,z in zip(A[m],B[m],c[m]) if prim(int(a),int(b),int(z),r,s)]
    cnt.append(len(P))
    if len(P)>=3: ge3+=1; cols+=coll(P)
cnt=np.array(cnt); z3=sum(1/k**3 for k in range(1,100000)); vol=S*S*(27-1)/3
print("expected mean vol/zeta(3) =",vol/z3); print("mean",cnt.mean(),"var",cnt.var(),"P(0)",(cnt==0).mean(),"Poisson",math.exp(-vol/z3))
print("samples>=3 points",ge3,"with collinear triple",cols)
