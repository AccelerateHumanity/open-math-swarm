# Conj 10.6 of 2611.12829: overlap one; p below-first, g gap, q above-last. a_r=N(r+1). Check S-fraction positivity exactly.
import sys,time
from fractions import Fraction as F
from math import factorial as f
def seq(p,g,q,R):
    # f polys as dict arrays: F_0(x)=x^p/p!, step: F-> int (y-x)^(g-1)/(g-1)! F dx, then *y^p/p!(1-y)^q/q! (interior)
    from math import comb
    K=p+g+q+1; out=[]
    # integer scaled: coefficient of x^n/n! kept
    P={p:F(1)}   # x^p/p! in the x^n/n! basis
    for j in range(1,R+1):
        Q={n+g:c for n,c in P.items()}
        # finish: * (1-y)^q/q! integrate 0..1: y^n/n! (1-y)^q/q! -> 1/(n+q+1)!
        n_j=K+(j-1)*(K-1)
        out.append(int(sum(c*F(f(n_j),f(n+q+1)) for n,c in Q.items())))
        P={}
        for n,c in Q.items():
            for i in range(q+1):
                m=n+i+p; P[m]=P.get(m,0)+c*(-1)**i*comb(q,i)*F(f(m),f(n)*f(p)*f(q))
    return out
def sfrac(a):
    # Stieltjes: quotient-difference by orthogonal polys; returns index of first nonpositive S-fraction coefficient or None
    N=len(a); A=[F(x) for x in a]; # power series ratio algorithm: f0=1, f1=A/a0
    A=[x/A[0] for x in A]; prev=[F(1)]+[F(0)]*(N-1); cur=A; co=[]
    # S-fraction: g_{k}-g_{k-1}=alpha_{k+1} x g_{k+1}
    while len(cur)>1:
        d=[cur[i]-prev[i] for i in range(len(cur))]
        assert d[0]==0
        if d[1]==0: return (len(co)+1,0,all(x==0 for x in d))
        al=d[1]; co.append(al)
        if al<0: return (len(co),float(al))
        prev,cur=cur[:len(cur)-1],[x/al for x in d[1:]]
    return None
if __name__=="__main__":
    R=int(sys.argv[1]);t=time.time()
    print(seq(0,1,0,5),seq(0,2,0,6),seq(1,1,1,5))
    for tot in range(1,int(sys.argv[2])):
        for g in range(1,tot+1):
            for p in range(0,tot-g+1):
                q=tot-g-p
                if q<p: continue
                r=sfrac(seq(p,g,q,R))
                if r: print("FAIL p,g,q",p,g,q,r,flush=True)
        print("K",tot+1,"done",time.time()-t,flush=True)
