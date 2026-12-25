"""Rigorous finite check for the proof in writeup.md (interval arithmetic, mpmath.iv).
 lo[k] <= beta(Alt_k) <= hi[k] is certified for k<=K, then the finite inequalities (F0)-(F4)."""
from mpmath import iv, mp, mpf
from rot import G            # floating point root finder: used only to GUESS the certificates
iv.prec=120; mp.prec=120
I=iv.mpf
def ivF(g,p,q):
    """enclosure of F(g;p,q)=int_0^1 (g-p/x-q/(1-x))_+ dx for point inputs p,q>=0,g>0"""
    g,p,q=I(g),I(p),I(q)
    B=g+p-q; D=B*B-4*g*p
    if D.b<=0: return I(0)
    assert D.a>0
    r=iv.sqrt(D); b=(B+r)/(2*g)
    # a = (B-r)/(2g) = 2p/(B+r) ; 1-a and 1-b likewise in stable form
    a=2*p/(B+r); B2=g+q-p
    Y=2*q/(B2+r); X=(B2+r)/(2*g)          # X=1-a, Y=1-b
    v=g*(b-a)
    if p.a>0: v-=p*iv.log(b/a)
    if q.a>0: v-=q*iv.log(X/Y)
    return v
eps=mpf(10)**-22
K=330
lo=[mpf(0),mpf(1)]; hi=[mpf(0),mpf(1)]
for k in range(2,K+1):
    l=G(mpf(1),lo[k-2])-eps; h=G(mpf(1),hi[k-2])+eps
    assert ivF(l,1,lo[k-2]).b<=1      # so G(1,lo)>=l
    assert ivF(h,1,hi[k-2]).a>=1      # so G(1,hi)<=h
    lo.append(l); hi.append(h)
print("max width",max(h-l for l,h in zip(lo,hi)))
Slo=[iv.sqrt(I(x)).a for x in lo]; Shi=[iv.sqrt(I(x)).b for x in hi]
sub=lambda x,y:(I(x)-I(y)).b          # upper bound of x-y
J=130; M=60; N=lambda j:max(j,M)
# (F1) direct: G(beta_j,beta_n) >= beta_{j+n+1} for j in {0,2,..,J-1}, j<=n<N_j
cnt=0; worst=9
for j in [0]+list(range(2,J)):
    for n in range(j,N(j)):
        if j==0 and n<=1: continue     # n=0,1: equality by definition (beta_1=G(0,0), beta_2=G(1,0))
        if n==1: continue
        f=ivF(hi[j+n+1],lo[j],lo[n]).b
        assert f<=1,(j,n,f); cnt+=1; worst=min(worst,1-f)
print("(F1)",cnt,"checks; smallest 1-F =",mp.nstr(worst,6))
# (F2) tails: S_{n+j+1}-S_n <= d(S_j) for n=N_j,N_j+1
slack=9
for j in [0]+list(range(2,J)):
    if j==0: dl=(1/iv.sqrt(I(2))).a
    else:
        s=I(Slo[j]); a,b=mpf(0),mpf(3)
        for _ in range(100):
            u=(a+b)/2
            if Slo[j]**2*(mp.sinh(2*u)-2*u)<1: a=u
            else: b=u
        u=I(a-mpf(10)**-20); sh=lambda z:(iv.exp(z)-iv.exp(-z))/2
        assert (s*s*(sh(2*u)-2*u)).b<=1
        dl=(s*(iv.exp(u)+iv.exp(-u))/2).a
    for n in (N(j),N(j)+1):
        t=dl-sub(Shi[n+j+1],Slo[n]); assert t>0,(j,n,t); slack=min(slack,t)
print("(F2) smallest slack",mp.nstr(slack,6))
# (F3) j=J,J+1: S_{2j+1}<=2S_j and S_{2j+2}<=S_j+S_{j+1}
for j in (J,J+1):
    x=(I(Shi[2*j+1])-2*I(Slo[j])).b; y=(I(Shi[2*j+2])-I(Slo[j])-I(Slo[j+1])).b
    assert x<0 and y<0; print("(F3)",j,mp.nstr(x,6),mp.nstr(y,6))
print("ALL CHECKS PASSED")
