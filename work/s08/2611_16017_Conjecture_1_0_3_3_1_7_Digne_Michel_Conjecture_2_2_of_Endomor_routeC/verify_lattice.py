"""Checks Theorem 2 of writeup.md: for random conjugates x = b.delta in Br_W.delta of d-th roots
(not lifts of elements of W), the join of the phi-orbit of f0(t)=Delta^floor(t) yields h with
h^-1 x h = (lift of s).delta, s a good root."""
import random, sys, io, contextlib, os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'verify.py')).read().split("\nfor nm,n,e,p in T:")[0]
exec(src)
class Br:
    """elements (k,fs) = Delta^k fs, left normal form"""
    def __init__(s,W): s.W=W
    def tau(s,x,k): return x if k%2==0 else s.W.conj(s.W.w0,x)
    def mul(s,a,b): return s.W.nf(a[0]+b[0],[s.tau(x,b[0]) for x in a[1]]+list(b[1]))
    def inv(s,a):
        r=(0,())
        for w in a[1]: r=s.mul(s.W.word([(w,-1)]),r)
        return s.mul(r,(-a[0],()))
    def aut(s,p,a): return (a[0],tuple(s.W.conj(p,x) for x in a[1]))
    def meetsimple(s,a,b):   # left gcd in W
        W=s.W; g=W.e; go=True
        while go:
            go=False; ai=W.inv(a); bi=W.inv(b)
            for i in range(W.n):
                if W.rdesc(ai,i) and W.rdesc(bi,i):
                    t=W.gen[i]; g=W.mul(g,t); a=W.mul(t,a); b=W.mul(t,b); go=True; break
        return g
    def gcd(s,a,b):          # left gcd in Br
        m=min(a[0],b[0]); pre=(m,()); a=s.mul((-m,()),a); b=s.mul((-m,()),b); g=pre
        while True:
            fa=s.W.w0 if a[0]>0 else (a[1][0] if a[1] else s.W.e)
            fb=s.W.w0 if b[0]>0 else (b[1][0] if b[1] else s.W.e)
            t=s.meetsimple(fa,fb)
            if t==s.W.e: return g
            g=s.mul(g,(0,(t,))) if t!=W0(s) else s.mul(g,(1,()))
            ti=s.W.word([(t,-1)]); a=s.mul(ti,a); b=s.mul(ti,b)
def W0(s): return s.W.w0
def run(name,W,perm,trials=4):
    B=Br(W); dl=W.aut(perm); N=W.N; cnt=0
    for d in range(2,2*N+1):
        if 2*N%d: continue
        cand=[c for c in W.els if W.l(c)*d==2*N]
        random.shuffle(cand); roots=[]
        for c in cand[:400]:
            fs=[];y=c
            for i in range(d): fs.append((y,1)); y=W.conj(dl,y)
            if W.word(fs)==(2,()): roots.append(c)
            if len(roots)>=trials: break
        e=1
        while any(power(W,dl,d*e)[i]!=i for i in range(W.R)): e+=1
        for c in roots:
            # r must commute with delta^d, otherwise r(c delta)r^-1 is not a d-th root of FT
            r=W.word([(random.choice(orbits_wJ(W,W.gen,power(W,dl,d))),random.choice((1,-1))) for _ in range(6)])
            b=B.mul(B.mul(r,W.word([(c,1)])),B.inv(B.aut(dl,r)))
            # use meets instead of joins (same argument); f on (1/d)Z, f0(j)=Delta^floor(j/d)
            chk=(0,()); y=b
            for i in range(d): chk=B.mul(chk,y); y=B.aut(dl,y)
            assert chk==(2,())      # x^d = FT delta^d
            f0=lambda j:(j//d,())
            def orb(j):          # values at j of phi^i f0, i<d*e: phi f(j)=b.delta(f(j-2))
                out=[]
                for i in range(d*e):
                    v=f0(j-2*i)
                    for _ in range(i): v=B.mul(b,B.aut(dl,v))
                    out.append(v)
                return out
            def f(j):
                o=orb(j); g=o[0]
                for v in o[1:]: g=B.gcd(g,v)
                return g
            h=f(-2); g=f(0)
            assert g==B.mul(b,B.aut(dl,h))
            s=B.mul(B.inv(h),g)
            assert s==(1,()) or (s[0]==0 and len(s[1])==1), s
            assert B.aut(power(W,dl,d),h)==h
            w=W.w0 if s==(1,()) else s[1][0]
            p=W.e
            for i in range(1,d//2+1): p=W.mul(p,W.mul(w,dl)); assert W.l(p)==i*W.l(w)
            cnt+=1
    print(name,'random roots reduced to good roots:',cnt,flush=True)
random.seed(1)
for nm,n,e,p in T:
    if n<=4 and nm not in('F4','2F4'): run(nm,Cox(cox(n,e)),p)
