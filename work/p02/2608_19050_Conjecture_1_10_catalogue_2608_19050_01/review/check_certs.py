"""Independent recheck of the finite part of solution.lean.
Parses the tables of the Lean file as data, but does NOT reuse the prover's certificate tests:
F is evaluated from its closed form in interval arithmetic (mpmath.iv, 200 bits)."""
import re, os, ast
from mpmath import iv, mp, mpf
iv.prec=200; mp.prec=200
here=os.path.dirname(os.path.abspath(__file__))
src=open(os.path.join(here,'..','solution.lean'),encoding='utf8').read()
def table(name):
    m=re.search(r'def '+name+r' : [^\n]*?:= (\[)',src); i=m.start(1); d=0
    for k in range(i,len(src)):
        d+=(src[k]=='[')-(src[k]==']')
        if d==0: return ast.literal_eval(src[i:k+1])
tab,rows=table('tab'),table('rows'); N=2**44
I=iv.mpf
def F(M,S,T):
    """enclosure of int_0^1 (m^2-s^2/x-t^2/(1-x))_+ dx, m=M/N etc. (integers M>0,S,T>=0)"""
    if M<=S+T: return I(0)
    # exact integer discriminant of M^2 x^2-(M^2+S^2-T^2)x+S^2
    g,p,q=M*M,S*S,T*T; B=g+p-q; D=B*B-4*g*p; r=iv.sqrt(I(D)); g_=I(g)
    b=(I(B)+r)/(2*g_); a=2*I(p)/(I(B)+r)
    C=g+q-p; oma=(I(C)+r)/(2*g_); omb=2*I(q)/(I(C)+r)
    v=g_*(b-a)
    if p: v-=I(p)*iv.log(b/a)
    if q: v-=I(q)*iv.log(oma/omb)
    return v/I(N)**2
lo=[t[0] for t in tab]; hi=[t[1] for t in tab]
assert lo[0]==hi[0]==0 and lo[1]==hi[1]==N and len(tab)==177
for k in range(2,177):
    assert F(lo[k],N,lo[k-2]).b<=1 and F(hi[k],N,hi[k-2]).a>=1,k
print('table: S_k in [lo,hi] for k<=176; max width',max(h-l for l,h in zip(lo,hi))/N)
assert [r[0] for r in rows]==[0]+list(range(2,86))
cnt=0; w1=9; w2=9
for j,c,e,cs in rows:
    n0=2 if j==0 else j
    for i in range(len(cs)):
        n=n0+i; f=F(hi[j+n+1],lo[j],lo[n]).b; assert f<=1,(j,n); w1=min(w1,1-f); cnt+=1
    # tail: d(S_j) >= delta=(c+e)/2 because ce<=s^2 and int_c^e((c+e)-ce/y-y)dy<=1
    assert 0<=c<e and c*e<=lo[j]**2
    v=(I(e*e-c*c)/2-(I(c*e)*iv.log(I(e)/I(c)) if c else 0))/I(N)**2; assert v.b<=1,j
    n=n0+len(cs)
    for x in (n,n+1):
        assert x+j+1<=176; sl=c+e-2*(hi[x+j+1]-lo[x]); assert sl>=0; w2=min(w2,mpf(sl)/(2*N))
print('direct cases',cnt,'smallest 1-F',mp.nstr(w1,5),'; tail conditions',2*len(rows),'smallest slack',mp.nstr(w2,5))
for a,b,c in ((173,86,86),(175,87,87),(174,86,87),(176,87,88)):
    assert hi[a]<=lo[b]+lo[c]; print('S_%d <= S_%d+S_%d, margin %.6f'%(a,b,c,(lo[b]+lo[c]-hi[a])/N))
print('ALL OK')
