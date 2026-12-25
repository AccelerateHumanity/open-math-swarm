# test Mickler congruence: g_{mu nu;lam}=<J_mu J_nu, J_lam>_alpha ; pivots
import sys, itertools
from sympy import QQ, Rational
from sympy.polys.fields import field
from sympy.utilities.iterables import partitions as sparts
from math import factorial
from collections import Counter
K,a = field("a", QQ)
def parts(n):
    return [tuple(sorted([k for k,v in p.items() for _ in range(v)],reverse=True)) for p in sparts(n)]
def z(r):
    c=Counter(r); out=1
    for k,v in c.items(): out*=k**v*factorial(v)
    return out
def conj(l):
    return tuple(sum(1 for x in l if x>j) for j in range(l[0])) if l else ()
def dominates(l,m):
    s1=s2=0
    for i in range(max(len(l),len(m))):
        s1+= l[i] if i<len(l) else 0; s2+= m[i] if i<len(m) else 0
        if s1<s2: return False
    return True
# p_rho in monomial basis: coefficient of x^lam in p_rho = number of ways to assign parts of rho to rows giving lam
def p_in_m(rho,lam):
    # count functions f: parts of rho -> indices 0..len(lam)-1 with sums = lam
    L=len(lam); cnt=0
    def rec(i,rem):
        nonlocal cnt
        if i==len(rho):
            if all(x==0 for x in rem): cnt+=1
            return
        for j in range(L):
            if rem[j]>=rho[i]:
                rem[j]-=rho[i]; rec(i+1,rem); rem[j]+=rho[i]
    rec(0,list(lam)); return cnt
import sympy
JC={}
def jacks(n):
    if n in JC: return JC[n]
    P=parts(n)  # sorted? order by reverse lex (refines dominance) increasing
    P=sorted(P)  # lex increasing: smallest = 1^n
    idx={r:i for i,r in enumerate(P)}
    M=sympy.Matrix(len(P),len(P),lambda i,j: p_in_m(P[i],P[j]))  # p_i = sum M[i,j] m_j
    Minv=M.inv()  # m_j = sum Minv[j,i] p_i
    mvec={lam:{P[i]:K(Minv[idx[lam],i]) for i in range(len(P)) if Minv[idx[lam],i]!=0} for lam in P}
    def ip(f,g):
        return sum((f[r]*g[r]*z(r)*a**len(r) for r in f if r in g), K(0))
    Pj={}
    for lam in P:  # increasing lex; P_lam = m_lam + lower (dominance-lower => lex-lower)
        v=dict(mvec[lam])
        for mu in P:
            if mu==lam: break
            if dominates(lam,mu):
                c=ip(v,Pj[mu])/ip(Pj[mu],Pj[mu])
                for r,x in Pj[mu].items(): v[r]=v.get(r,K(0))-c*x
        Pj[lam]={r:x for r,x in v.items() if x!=0}
    J={}
    for lam in P:
        lc=conj(lam); c=K(1)
        for i,row in enumerate(lam):
            for j in range(row):
                arm=row-j-1; leg=lc[j]-i-1
                c*=a*arm+leg+1
        J[lam]={r:c*x for r,x in Pj[lam].items()}
    JC[n]=(J,ip); return JC[n]
def mult(f,g):
    h={}
    for r,x in f.items():
        for s,y in g.items():
            t=tuple(sorted(r+s,reverse=True)); h[t]=h.get(t,K(0))+x*y
    return h
def G(mu,nu,lam):
    J1,_=jacks(sum(mu)); J2,_=jacks(sum(nu)); J3,ip=jacks(sum(lam))
    return ip(mult(J1[mu],J2[nu]),J3[lam])
def pivots(s):
    out=[]; sc=conj(s)
    for i,row in enumerate(s):
        for j in range(row):
            arm=row-j-1; leg=sc[j]-i-1
            if leg<1: continue
            if s[sc[j]-1]!=j+1: continue
            t=list(s); t[sc[j]-1]-=1; t[i]+=1
            t=tuple(x for x in t if x>0)
            if all(t[k]>=t[k+1] for k in range(len(t)-1)):
                out.append((t,arm,leg,(i,j)))
    return out
def ev(f,val):
    num=f.numer.as_expr() if hasattr(f,'numer') else f
    return sympy.nsimplify(sympy.Rational(0)+ (f.numer.as_expr().subs('a',val))/(f.denom.as_expr().subs('a',val)))
N=int(sys.argv[1])
assert G((2,1),(2,1),(3,2,1))==K(6)*a**4*(1+2*a)*(2+a)*(2+11*a+2*a**2), G((2,1),(2,1),(3,2,1))
print("example ok",flush=True)
bad=0;tot=0
for n in range(2,N+1):
  for m1 in range(1,n):
    for mu in parts(m1):
      for nu in parts(n-m1):
        if mu<nu: continue
        for lam in parts(n):
          g1=G(mu,nu,lam)
          for (lam2,arm,leg,b) in pivots(lam):
            g2=G(mu,nu,lam2); val=Rational(-leg,arm+1)
            d=(g1-g2); dv=d.numer.as_expr().subs('a',val)
            tot+=1
            if dv!=0:
              bad+=1; print("FAIL lam-pivot",mu,nu,lam,"->",lam2,b,val, g1.numer.as_expr().subs('a',val), g2.numer.as_expr().subs('a',val),flush=True)
          for (mu2,arm,leg,b) in pivots(mu):
            g2=G(mu2,nu,lam); val=Rational(-leg,arm+1)
            dv=(g1-g2).numer.as_expr().subs('a',val); tot+=1
            if dv!=0: bad+=1; print("FAIL mu-pivot",mu,"->",mu2,nu,lam,b,val,flush=True)
  print("n",n,"tested",tot,"fails",bad,flush=True)
