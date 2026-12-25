# Rigorous (ball arithmetic, python-flint) determination of Gr(l) for small l, and of
# the inequality Gr(l) < 0.47*3^l for l = 8..17.
# I_k(n) = int_k^{k+1} B_l(s) |binom(s,n)| ds, B_l = density of a sum of l uniforms.
# (-1)^(n-1) G_n = I_0 - I_1 + I_2 - ...  Lemma M: if I_0(n) > I_1(n)+I_3(n)+... at n=N, the same holds for all n>=N.
import sys
from flint import arb, acb, ctx, fmpq, arb_series
from math import comb, factorial
ctx.prec = 200
def I(l,n,k):
    def f(s, _):
        B = acb(0)
        for j in range(k+1):
            B += (-1)**j*comb(l,j)*(s-j)**(l-1)
        B /= factorial(l-1)
        # |binom(s,n)| on (k,k+1) = Gamma(s+1)Gamma(n-s)|sin(pi s)|/(pi n!)
        g = ((s+1).lgamma() + (acb(n)-s).lgamma() - acb(n+1).lgamma()).exp()
        return B*g*(s.sin_pi())*(-1)**k/acb.pi()
    r = acb.integral(f, acb(k), acb(k+1), rel_tol=arb(2)**-60, abs_tol=arb(2)**-190)
    return r.real
def dominated(l,n):
    a=I(l,n,0); b=arb(0)
    for k in range(1,l,2): b+=I(l,n,k)
    return a, b, bool(a>b)
def last_bad(l,M):
    """last n<=M with (-1)^(n-1)G_n <= 0, all signs certified"""
    N=M+1
    ctx.cap=N
    ctx.prec=400
    x=arb_series([0,1])
    ser=arb_series([arb(fmpq((-1)**n,n+1)) for n in range(N)])
    h=(ser**(-l)) if False else (1/ser)**l
    c=[h[n] for n in range(N)]
    ctx.prec=200
    bad=0; zeros=[]
    for n in range(1,N):
        v=c[n] if n%2 else -c[n]
        if v>0: continue
        bad=n
        if not v<0: zeros.append(n)
    return bad, zeros
if __name__=="__main__":
    for l in range(3,18):
        T=(47*3**l)//100
        # smallest M with domination (bisection; domination is monotone in n)
        lo,hi=l+1,2*T+20
        assert dominated(l,hi)[2]
        while hi-lo>1:
            m=(lo+hi)//2
            if dominated(l,m)[2]: hi=m
            else: lo=m
        msg=f"l={l} domination certified from n={hi}; floor(0.47*3^l)={T}"
        if hi<=40000:
            b,z=last_bad(l,hi)
            msg+=f"; exact Gr={b+1} (undecided signs/zeros at {z}); Gr/3^l={(b+1)/3**l:.4f}; 0.47<ratio: {100*(b+1)>47*3**l}, ratio<0.477: {1000*(b+1)<477*3**l}"
        else: msg+=f"; hence Gr<={hi}, below 0.47*3^l: {100*hi<47*3**l}"
        print(msg,flush=True)
