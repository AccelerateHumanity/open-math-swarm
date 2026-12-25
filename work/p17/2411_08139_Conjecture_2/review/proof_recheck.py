# Independent recheck of the disproof of arXiv:2411.08139 Conjecture 2.
import re, os
from math import isqrt
here=os.path.dirname(os.path.abspath(__file__))
src=open(os.path.join(here,'..','solution.lean')).read()
def lst(n): return [int(x) for x in re.search(r'def %s : List ℕ := \[([^\]]*)\]'%n,src).group(1).split(',')]
L,SL,PL=lst('L'),lst('SL'),lst('PL')
def smooth(p,N):
    out=[];k=0
    while len(out)<N:
        k+=1;m=k
        for q in (2,3,5,7,11,13):
            if q<=p:
                while m%q==0:m//=q
        if m==1:out.append(k)
    return out
assert L==smooth(7,60) and len(set(L))==60 and L==sorted(L)
S={a+b for a in L for b in L};P={a*b for a in L for b in L}
print('sizes',len(L),len(S),len(P)); assert sorted(S)==SL and sorted(P)==PL
print('missing sums in 2..324',[k for k in range(2,325) if k not in S])
assert 223**2<5*100**2 and (100+223)*200==323*200
print('60^323>740^200:',60**323>740**200, 'digits',len(str(60**323)),len(str(740**200)))
from decimal import Decimal as D, getcontext
getcontext().prec=60
phi=(1+D(5).sqrt())/2
f=lambda n:(phi*D(n).ln()).exp()
print('60^phi',f(60),'60^1.615',(D('1.615')*D(60).ln()).exp())
for p in (7,11,13):
    s=smooth(p,199);S=set();P=set();bad=[];A=[]
    for n,x in enumerate(s,1):
        A.append(x);S|={a+x for a in A};P|={a*x for a in A}
        if n>=2 and len(S)+len(P)<f(n):bad.append((n,len(S),len(P),str(f(n))[:8]))
    print(p,'smooth: first failures',bad[:6],'count n<200:',len(bad),'nonfailing after first:',[n for n in range(bad[0][0],200) if n not in {b[0] for b in bad}])
from math import log10
print('323 log10 60 =',323*log10(60),' 200 log10 740 =',200*log10(740))
from collections import Counter
def v(m,q):
    k=0
    while m%q==0:m//=q;k+=1
    return k
PP={a*b for a in L for b in L}
c=Counter((v(m,5),v(m,7)) for m in PP)
print('products by (v5,v7):',sorted(c.items()),sum(c.values()))
c=Counter((v(m,5),v(m,7)) for m in L); print('A by (v5,v7):',sorted(c.items()))
