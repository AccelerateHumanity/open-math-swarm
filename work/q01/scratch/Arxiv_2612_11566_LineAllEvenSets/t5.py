import sys; sys.path.insert(0,sys.path[0])
import lae,time,itertools; from lae import *
from collections import Counter
lae.setprime(60); P=lae.P; z60=root(60)
z5=pow(z60,12,P); phi=(-(pow(z5,2,P)+pow(z5,3,P)))%P; ip=(phi-1)%P
A10=[(0,2,1),(0,6,1),(1,4,1),(3,3,1),(3,4,1),(4,4,1),(5,4,1),(6,2,1),(6,4,1),(6,6,1)]
def lift(A,K): return [(k*x%P,k*y%P,k%P) for k in K for x,y,_ in A]
random.seed(1); t=random.randrange(P)          # generic scale
K5=[-t*t,-1,1,t,t*t]
def spanning(S): return len({p[2] for p in S})>1
print('CONTROL A10 x generic K5: line-all-even =',checkcounts(lift(A10,K5))[0],len(lift(A10,K5)),flush=True)
c=lift(A10,K5); c[0]=((c[0][0]+1)%P,c[0][1],c[0][2]); print('perturbed control:',checkcounts(c)[0],flush=True)
r,S=solve(lift(A10,K5),tl=100); print('solver on control pool:',r,len(S) if r=='FOUND' else S,flush=True)
# 8-point planar set over Q(sqrt5)
zi=lambda z:pow(z,-1,P)
def rg(m,r): 
    z=pow(z60,60//m,P); return [(r*pow(z,k,P)%P,r*pow(zi(z),k,P)%P,1) for k in range(m)]
R=[1,phi,phi*phi%P,ip]
S8=None
for nm,pool in (('gold',[(a%P,b%P,1) for a in (-phi,-1,-ip,0,ip,1,phi) for b in (-phi,-1,-ip,0,ip,1,phi)]),('pent',[q for r_ in R for q in rg(10,r_)]+[(0,0,1)]),('hept',None)):
    if pool is None: continue
    r,S=solve(pool,maxn=8,tl=200,planar=True); print('planar8',nm,r,len(S) if r=='FOUND' else S,flush=True)
    if r=='FOUND': S8=S; print(S); break
for nm,A in (('S8',S8),('A10',A10)):
    if not A: continue
    print(nm,'x K5 LAE',checkcounts(lift(A,K5))[0],flush=True)
    for kn,K in {'K5':K5,'t^-1..3 signed':[s*pow(t,j,P) for s in (1,-1) for j in range(4)],'t 3 signed':[s*pow(t,j,P) for s in (1,-1) for j in range(3)]}.items():
        for m in (None,38):
            t0=time.time(); r,S=solve(lift(A,K),maxn=m,tl=200); print('cone',nm,kn,m,r,len(S) if r=='FOUND' else S,round(time.time()-t0,1),flush=True)
            if r=='FOUND' and len(S)<40: print('SMALLER',S,flush=True)
# three-layer family over F2[Z^2]: a=lam, c=1+lam (lam symmetric), layers A=g a^2, C=a c, B=gbar cbar^2 
def mul(X,Y):
    c=Counter((a+x,b+y) for a,b in X for x,y in Y); return {k for k,v in c.items() if v%2}
half=[(a,b) for a in range(0,3) for b in range(-2,3) if (a,b)>(0,0)]
best=Counter(); cnt=0; t0=time.time(); mn=None
for n in (1,2,3):
  for hs in itertools.combinations(half,n):
    for zero in (0,1):
      lam=set(hs)|{(-a,-b) for a,b in hs}|({(0,0)} if zero else set())
      c1=lam^{(0,0)}; C=mul(lam,c1)
      for hh in itertools.product(range(-6,7),repeat=2):
        if hh<=(0,0): continue
        # scale by 2 so that g may contain half-integer shifts
        sc=lambda X:{(2*a,2*b) for a,b in X}
        g={(0,0),hh}; gb={(0,0),(-hh[0],-hh[1])}
        A=mul(g,mul(sc(lam),sc(lam))); B=mul(gb,mul(sc(c1),sc(c1))); C2=sc(C)
        S=[(a%P,b%P,1) for a,b in A]+[(a%P,b%P,P-1) for a,b in B]+[(a%P,b%P,0) for a,b in C2]
        if len(S)>38 or len(S)%2: continue
        cnt+=1; L=linegroups(S); N=len(S)
        bad=sum((N-sum(len(s)-1 for s in q.values()))%2 for q in L.values())
        if mn is None or bad<mn[0]: mn=(bad,N,hs,zero,hh); print('3layer best',mn,flush=True)
    if time.time()-t0>500: break
print('3layer checked',cnt,'fewest odd directions',mn)
