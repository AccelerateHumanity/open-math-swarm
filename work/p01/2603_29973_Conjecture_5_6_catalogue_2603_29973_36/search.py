# Dougall 5H5 seed: F(n,k)=u prod G(u+x_i)/G(1+u-x_i) * prod_{i<j}G(1-x_i-x_j)/G(1-sum x)
# u=k+tu n+u0, x_i=t_i n+o_i. Find slopes/offsets whose n-dependence has the Gamma content of g6.
import itertools, math, numpy as np
from fractions import Fraction as Q
O=8; L=60; D=O*L
target=np.zeros(D,int); target[D//4]=2; target[3*D//4]=2; target[D//2]=-1; target[0]=-3
rng=[Q(i,2) for i in range(-5,6)]
forms=[]
def e(**k): return tuple(k.get(c,0) for c in ('u','a','b','c','d'))
for c in 'abcd':
    forms.append((e(u=1,**{c:1}),1)); forms.append((e(u=1,**{c:-1}),-1))
for c,d in itertools.combinations('abcd',2): forms.append((e(**{c:-1,d:-1}),1))
forms.append((e(a=-1,b=-1,c=-1,d=-1),-1))
g=np.indices((O,)*5).reshape(5,-1)
for t in itertools.product(rng,repeat=5):
    if t[0]<0 or list(t[1:])!=sorted(t[1:]) : continue
    sl=[];ok=True;lg=0
    for v,s in forms:
        m=sum(a*b for a,b in zip(v,t))
        if m.denominator!=1 or abs(m)>6: ok=False;break
        m=int(m); neg=m<0
        sl.append((abs(m),-s if neg else s,neg)); lg+=0 if m==0 else sl[-1][1]*abs(m)*math.log(abs(m))
    if not ok or abs(abs(lg)-math.log(4))>1e-9: continue
    dr=1 if lg<0 else -1
    P=g; cand=np.arange(P.shape[1])
    cnt=np.zeros((P.shape[1],D),np.int8); idx=np.arange(P.shape[1])
    for (v,s),(m,ss,neg) in zip(forms,sl):
        if m==0: continue
        off=sum(a*b for a,b in zip(v,g))
        if neg: off=-off
        off%=O
        for i in range(m): np.add.at(cnt,(idx,((off+i*O)*(L//m))%D),ss)
    tg=target if dr==1 else -target[(-np.arange(D))%D]
    good=np.nonzero((cnt==tg).all(1))[0]
    print([str(z) for z in t],dr,len(good),[tuple(int(z) for z in g[:,q]) for q in good[:6]],flush=True)
