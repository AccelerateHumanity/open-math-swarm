# full A,C,q minimal numerators.  usage: full.py U amax  [C0]
# E-block: rows 2u, cols 0,2,..; O-block: rows 2u+1, cols 1,3,...
import sys, itertools
from flint import fmpz_mpoly_ctx, Ordering
U=int(sys.argv[1]); amax=int(sys.argv[2]); C0=len(sys.argv)>3
R=fmpz_mpoly_ctx.get(('A','C','q'),Ordering.lex); A,C,q=R.gens()
if C0: C=C*0
one=A*0+1
class F:
    __slots__=('n','d')
    def __init__(s,n,d=one,red=True):
        if red and not C0:
            g=n.gcd(d); n=n//g if g!=1 else n; d=d//g if g!=1 else d
        s.n=n;s.d=d
    def __add__(s,o):
        g=s.d.gcd(o.d); a=s.d//g; b=o.d//g
        return F(s.n*b+o.n*a, a*o.d)
    def __mul__(s,o): return F(s.n*o.n,s.d*o.d)
    def neg(s): return F(-s.n,s.d,False)
Z=F(one*0); I=F(one)
def lam(m):
    if m==1: return F((1+A)*(1+C),1-A*C*q)
    br=sum((q**i for i in range(m)),one*0)
    return F((1+A*q**(m-1))*(1+C*q**(m-1))*(1-A*C*q**(m-2))*br,(1-A*C*q**(2*m-3))*(1-A*C*q**(2*m-1)))
def table(N):
    p=[{0:I},{1:I}]
    for m in range(1,N):
        l=lam(m).neg(); r={}
        for k,v in p[m].items(): r[k+1]=v
        for k,v in p[m-1].items(): r[k]=r.get(k,Z)+l*v
        p.append(r)
    return p
def norm(f):
    n,d=f.n,f.d
    z=d.to_dict().get((0,0,0),0)
    assert abs(z)==1,z
    return (n,d) if z==1 else (-n,-d)
if __name__=='__main__':
    p=table(2*U+1)
    for par in (0,1):
        M=[[p[2*u+par].get(2*j+par,Z) for j in range(amax)] for u in range(U+1)]
        prev={(u,):M[u][0] for u in range(U+1)}
        for a in range(1,amax+1):
            if a>1:
                new={}
                for S in itertools.combinations(range(U+1),a):
                    t=Z
                    for i in range(a):
                        e=M[S[i]][a-1]
                        if not e.n: continue
                        x=e*prev[S[:i]+S[i+1:]]
                        t=t+(x if (a-1-i)%2==0 else x.neg())
                    new[S]=t
                prev=new
            bad=0
            for S,f in prev.items():
                n,d=norm(f); c=[int(x) for x in n.coeffs()]
                if c and min(c)<0<max(c):
                    bad+=1
                    if bad<6: print('MIXED par',par,'rows',S,'min',min(c),'max',max(c),'terms',len(c),flush=True)
            print('par',par,'a',a,'count',len(prev),'bad',bad,flush=True)
