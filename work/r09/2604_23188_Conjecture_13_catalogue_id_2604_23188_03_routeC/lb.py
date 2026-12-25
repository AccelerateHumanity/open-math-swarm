"""Presburger lower bound LB for the number of distinct abelian squares of the word
a^{L0} b^{L1} a^{L2} ... (r runs), and brute-force comparison.
Generic in the arithmetic: works on python ints and on z3 terms through the ops object."""
import itertools,sys
class PyOps:
    @staticmethod
    def ite(c,a,b): return a if c else b
    @staticmethod
    def And(*c): return all(c)
    @staticmethod
    def Or(*c): return any(c)
    @staticmethod
    def half(x): return x//2
def types(L,O):
    """returns list of (type, s, count) with count = number of squares starting in run s, ending in run e"""
    r=len(L); mx=lambda a,b:O.ite(a>=b,a,b); mn=lambda a,b:O.ite(a<=b,a,b); pos=lambda a:mx(a,0)
    S=lambda I:sum((L[i] for i in I),0)
    res={}
    for s in range(r):
        for e in range(s+2,r):
            tot=0
            for c in range(s+1,e):
                # u = x of run s, runs s+1..c-1, y of run c ; v = L[c]-y of run c, runs c+1..e-1, z of run e
                # 1<=x<=Ls, 1<=z<=Le, 1<=y<=Lc
                same=S(i for i in range(s+1,c) if (i-c)%2==0); samr=S(i for i in range(c+1,e) if (i-c)%2==0)
                oth =S(i for i in range(s+1,c) if (i-c)%2==1); othr=S(i for i in range(c+1,e) if (i-c)%2==1)
                Ls,Lc,Le=L[s],L[c],L[e]
                sc=(s-c)%2==0; ec=(e-c)%2==0
                if not sc and not ec:
                    # 2y = Lc+samr-same, x+oth = othr+z
                    t=Lc+samr-same; d=othr-oth  # x=z+d
                    n=pos(mn(Le,Ls-d)-mx(1,1-d)+1)
                    k=O.ite(O.And(t-2*O.half(t)==0,t>=2,t<=2*Lc),n,0)
                elif not sc and ec:
                    # x = othr-oth ; 2y = Lc+samr-same+z
                    x=othr-oth; t=Lc+samr-same
                    lo=mx(1,2-t); hi=mn(Le,2*Lc-t)   # z in [lo,hi], z = t mod 2
                    n=pos(O.half(hi+t)-O.half(lo+t+1)+1)
                    k=O.ite(O.And(x>=1,x<=Ls),n,0)
                elif sc and not ec:
                    z=oth-othr; t=Lc+samr-same       # 2y = t - x
                    lo=mx(1,t-2*Lc); hi=mn(Ls,t-2)
                    n=pos(O.half(hi+t)-O.half(lo+t+1)+1)
                    k=O.ite(O.And(z>=1,z<=Le),n,0)
                else:
                    # oth==othr ; 2y = t + z - x : two parameters, keep only x=1 or only z=1
                    t=Lc+samr-same
                    lo=mx(1,2-(t-1)); hi=mn(Le,2*Lc-(t-1)); n1=pos(O.half(hi+t-1)-O.half(lo+t)+1)
                    lo=mx(1,t+1-2*Lc); hi=mn(Ls,t+1-2); n2=pos(O.half(hi+t+1)-O.half(lo+t+2)+1)
                    k=O.ite(oth==othr,mx(n1,n2),0)
                tot=tot+k
            res.setdefault((s%2,e-s+1),[]).append((s,tot))
    return res
def LB(L,O):
    r=len(L); mx=lambda a,b:O.ite(a>=b,a,b)
    tot=0
    for p in (0,1):
        m=0
        for i in range(p,r,2): m=mx(m,L[i])
        tot=tot+O.half(m)
    for (p,R),lst in types(L,O).items():
        val=0; best=0
        for j,(s,c) in enumerate(lst):
            # words of the same type from s and s' coincide only if the inner runs coincide
            eq=[O.And(*[L[s+i]==L[t+i] for i in range(1,R-1)]) for t,_ in lst[:j]]
            val=val+(O.ite(O.Or(*eq),0,c) if eq else c); best=mx(best,c)
        tot=tot+mx(val,best)
    return tot
def F(L,O=None): 
    A=sum(L[0::2]);B=sum(L[1::2]); return (A+2)/4+(B+2)/4 if O else (A+2)//4+(B+2)//4
def true(L):
    w=''.join('ab'[i%2]*x for i,x in enumerate(L)); f=[0]
    for ch in w:f.append(f[-1]+(ch=='b'))
    n=len(w); return len({w[s:s+2*m] for m in range(1,n//2+1) for s in range(n-2*m+1) if f[s]+f[s+2*m]==2*f[s+m]})
if __name__=='__main__':
    r=int(sys.argv[1]);mxl=int(sys.argv[2]); worst={};bad=0;fail=[];N=0;exact=0
    for L in itertools.product(range(1,mxl+1),repeat=r):
        if sum(L[0::2])<4 or sum(L[1::2])<4: continue
        l=LB(L,PyOps);t=true(L);N+=1; assert l<=t,(L,l,t); exact+=l==t
        d=l-F(L)
        if d<0: bad+=1; fail.append((L,l,t,F(L)))
        worst[d]=worst.get(d,0)+1
    print(r,mxl,N,'exact',exact,'LB<F:',bad,fail[:10],'excess histogram',sorted(worst.items())[:6])
