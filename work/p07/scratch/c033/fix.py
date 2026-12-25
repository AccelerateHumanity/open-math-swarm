# find what the misprinted identities (3.4) and (3.5) of arXiv 2603.29973 should be
from mpmath import *
mp.dps=80
b=binomial
def hs(N):
    h=[mpf(0)]
    for j in range(1,N+1): h.append(h[-1]+mpf(1)/j)
    return h
h=hs(1500)
A=lambda k:b(2*k,k)**2*b(3*k,k)
def S(m,f): return fsum(A(k)/mpf(m)**k*f(k) for k in range(0,400))
# pieces for base -1728
for m,lin,c in ((-1728,lambda k:51*k+7,12*sqrt(3)),(-8640,lambda k:9*k+1,4*sqrt(15)/5)):
    P=[S(m,lambda k:lin(k)*h[k]),S(m,lambda k:lin(k)*h[2*k]),S(m,lambda k:lin(k)*h[3*k]),S(m,lambda k:mpf(1)/(2*k+1)),S(m,lambda k:mpf(k)/(2*k+1)),S(m,lambda k:mpf(1)/(6*k+3)),S(m,lambda k:mpf(k)/(6*k+3))]
    print(m,[nstr(x,15) for x in P])
    r=c/pi
    if m==-1728:
        v=3*P[2]-7*P[0]-180*P[4]-93*P[3]
    else:
        v=P[1]-2*P[0]-27*P[6]-13*P[5]
    print('printed LHS',nstr(v,30))
    print(pslq([v,r*log(2),r*log(3),r*log(5),r],maxcoeff=10**6,maxsteps=10**6))
    # alternative: try other rational term
    for name,w in (('H3k-7Hk variants',None),):
        pass
    # general: which rational combos x*k+y over (2k+1) make it work
    for (a1,a2,a3) in ((0,3,-7),(1,-2,0),(0,-2,1),(0,0,0)):
        pass
print('--- relation search')
for m,lin,c in ((-1728,lambda k:51*k+7,12*sqrt(3)),(-8640,lambda k:9*k+1,4*sqrt(15)/5)):
    r=c/pi
    H1=S(m,lambda k:lin(k)*h[k]);H2=S(m,lambda k:lin(k)*h[2*k]);H3=S(m,lambda k:lin(k)*h[3*k])
    R0=S(m,lambda k:mpf(1)/(2*k+1));R1=S(m,lambda k:mpf(k)/(2*k+1))
    for nm,v in (('3H3k-7Hk' if m==-1728 else 'H2k-2Hk',3*H3-7*H1 if m==-1728 else H2-2*H1),('H2k-Hk',H2-H1),('H3k-Hk',H3-H1),('H2k+Hk',H2+H1),('3H3k-Hk',3*H3-H1)):
        print(m,nm,pslq([v,R0,R1,r*log(2),r*log(3),r*log(5),r],maxcoeff=10**5,maxsteps=10**6))
