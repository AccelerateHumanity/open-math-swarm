# Follow-up to proof_recheck.py: its last "arc" figure for minimal radii printed -0.0000.
# Locate it, and redo the arc check in 40-digit arithmetic, where radii near 0 lose no accuracy.
from mpmath import mp, mpf, sin, cos, pi, floor, atan, findroot
mp.dps=40
ph=mpf(1)/10; ep=mpf(1)/100; L=pi+ph; P=2*L; s=100*sin(mpf(9)/100)
def red(x): return x-P*floor((x+L)/P)
g0=-cos(ep-ph)+s*ep**2/2
def G(x):
    a=abs(red(x)); return g0-s*a*a/2 if a<=ep else -cos(a-ph)
def f(y): return -s*y if y<=ep else sin(y-ph)          # 0<=y<=L
def A(y,r): return (G(y+r)-G(y-r))/(2*r)
def rt(c): return findroot(lambda r:r-atan(r)-c,c+mpf(1.3)) 
C=[rt(ph),rt(2*ph),rt(pi),rt(pi+ph),rt(pi+2*ph)]
import sys
ys=[L*k/200 for k in range(1,200)]+[mpf(k)/1000+mpf(10)**-5 for k in range(0,150)]+[pi-mpf(3)/100+mpf(k)/1000 for k in range(0,130)]+[ph,pi]
gM=(9,);gm=(9,);n=0
for y in ys:
    w=min(y,L-y)
    vals=[f(y)]+[A(y,c) for c in C]                       # competitors only: gives lower bound for the gap
    M=max(vals); m=min(vals)
    for k0,c in ((1,y),(2,P-y)):
        lo=max(c-ep,mpf(10)**-9)
        for i in range(41):
            r=lo+(c+ep-lo)*i/40; a=A(y,r)
            gM=min(gM,((M-a)/w,y,r,k0))
            if a<f(y)-mpf(10)**-25: n+=1    # exact equality holds for y+r<=1/100
            if a<f(y)-mpf(10)**-25: gm=min(gm,((a-m)/w,y,r,k0))
for nme,g in (('max',gM),('min, where A_r<A_0',gm)):
    print(nme,'smallest scaled gap',mp.nstr(g[0],8),'at y,r =',mp.nstr(g[1],8),mp.nstr(g[2],8),'kind',g[3])
print('cases with A_r<A_0:',n,'')
b=0;worst=mpf(9)
for k in range(1,200):
    y=ep*k/200
    for i in range(1,101):
        r=(y+ep)*i/100; d=A(y,r)-f(y); worst=min(worst,d); b+= d<-mpf(10)**-30
print('y<1/100, r<=y+1/100: violations of A_r>=A_0:',b,' min difference',mp.nstr(worst,5))
