"""Checks of each step of writeup.md.  usage: python3 verify.py NMAX"""
import numpy as np, sys, itertools, sympy as sp
from spectra import words
from cand import rule
from pair import excess_sets
lamf=lambda t:2-2*np.cos(t)
# --- 1. supersolutions for every sector used, N=n+1 <= NMAX
NMAX=int(sys.argv[1]); worst={'k0':9,'s1':9,'pairs':9,'bump':9,'allcontact':9}
contact=lambda w:any(w[i][1]==0==w[i+1][1] for i in range(len(w)-1))
for N in range(2,NMAX+1):
    lam=lamf(np.pi/(N+1))
    for r in range(2,N+1):
        for k in range(0,r):
            s=r-k; W=words(N,N-k,N-r)
            if not W or not(k==0 or s==1 or k>=2): continue
            if k==0:
                t=np.pi/(N+1)
                def phi(w):
                    p=[i+1 for i,l in enumerate(w) if l[1]==0]; return sum(np.sin(t*j) for j in range(p[0],p[-1]+1))
                tag='k0'
            elif s==1:
                t=np.pi/(N+1); phi=lambda w:sum(np.sin(t*p) for P in excess_sets(w) for p in P); tag='s1'
            elif 2*s+k>=N+2:
                assert all(contact(w) for w in W); phi=lambda w:float(np.prod([c for c,a in w if a==0])); tag='allcontact'
            else:
                t=np.pi/(N+s+1); H=[np.sin(t*j) for j in range(N+s+2)]
                g=lambda w:sum(H[P[i]]*H[P[j]+1] for P in excess_sets(w) for i in range(len(P)) for j in range(i+1,len(P)))
                if 3*s>N: phi=lambda w:g(w)*(1 if contact(w) else 1+1/(4*N)); tag='bump'
                else: phi=g; tag='pairs'
            v={w:phi(w) for w in W}; assert min(v.values())>1e-12
            for w in W:
                dg,mv=rule(w); worst[tag]=min(worst[tag],(dg*v[w]-sum(v[u] for u in mv))/v[w]/lam)
    print("N",N,{a:round(float(b),5) for a,b in worst.items()},flush=True)
# --- 2. block lemma in even/odd form: P_e>=0, P_e+cot^2 P_o>=0 and the intermediate bounds
def P(h,n,lam):
    # h: values at L,...,U (n+2 values)
    S=sum(h[i]*h[j] for i in range(1,n+1) for j in range(i+2,n+1)); W=sum(h[1:n+1])
    return 4*S-(n-2)*(h[0]*(W-h[1])+h[-1]*(W-h[n]))-4*lam*S
bad=0; mr=9
for n in range(3,41):
    E=(n+1)/2
    for D in sorted(set(list(range(max(8,n+1),n+60))+[200,1000])):   # theta=pi/D
        th=np.pi/D; lam=lamf(th); idx=np.arange(-E,E+.5)
        pe=P(np.cos(th*idx),n,lam); po=P(np.sin(th*idx),n,lam); A=np.cos(th*E); d=np.sin(th*E)/E
        cot2=(A/np.sin(th*E))**2
        mr=min(mr,(pe+min(0,po)*cot2)/lam)
        if n>=5:
            lo=lam*A*A*(n-2)*(n*(n+5)/12*(2*(n-4)-4*lam*(n-3))+n*(1-4*lam)+2)
            if pe<lo-1e-9: bad+=1
        if n>=7:
            if po<-lam*d*d*E**5-1e-9: bad+=1
            if (n-2)*(n*(n+5)/12*(2*(n-4)-4*lam*(n-3))+n*(1-4*lam)+2)<E**3: bad+=1
print("block lemma: violations",bad,"min of (P_e+cot^2 min(P_o,0))/lam:",mr)
# --- 3. n=5,6 constants and power sums
for n in (5,6):
    E=sp.Rational(n+1,2); I=[E-j for j in range(1,n+1)]; w=lambda i:i*(E**2-i**2)/6; L=2-sp.sqrt(2+sp.sqrt(2))
    mid=[i for i in I if abs(i)!=E-1]
    po=sp.Rational((n*n-1)*(n-2),2)-6*sp.pi*sum(i*w(i) for i in mid)-sp.pi/2*abs(w(E-1))*(n-2)*(7-n)-sp.Rational(3,2)*sp.pi**2*L*sum(w(i)**2 for i in I)
    pe=(n-2)*(sp.Rational(n*(n+5),12)*(2*(n-4)-4*L*(n-3))+n*(1-4*L)+2)
    print("n",n,"P_o/(lam d^2 E^2) >=",sp.N(po/E**2),"  P_e/(lam A^2) >=",sp.N(pe))
E_,j=sp.symbols('E j'); i=j-E_
for f,b in ((i**2*(E_**2-i**2),4*E_**5/15),(i**2*(E_**2-i**2)**2,16*E_**7/105)):
    print("bound - sum =",sp.factor(b-sp.summation(sp.expand(f),(j,1,2*E_-1))))
c=sp.symbols('c'); print("n=3 even identity:",sp.expand(4*c**2*(2*c-1)-2*(2*c**2-1)*(1+c)-2*(1-c)*(1+2*c-2*c**2)))
