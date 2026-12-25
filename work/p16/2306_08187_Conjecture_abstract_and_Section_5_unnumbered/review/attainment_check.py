# Independent check of the degenerate-support lemma: F<=148/45 for 4-cycle a-1-b-2 (edges maybe missing) + pendant v-a.
from sympy import *
import numpy as np
P,A,DD,x,y=symbols('P A D x y')
# averaged resistances, order v,a,1,2,b
r={(0,1):P,(0,2):P+x,(0,3):P+x,(0,4):P+A,(1,2):x,(1,3):x,(1,4):A,(2,3):DD,(2,4):y,(3,4):y}
def bd(u): return -sum(u[i]*u[j]*q for (i,j),q in r.items())/Integer(sum(t*t for t in u))
b1=bd((4,1,-4,0,-1));b2=bd((1,0,-1,3,-3));tr=sum(r.values())/5
print("b1",expand(b1*34),"b2",expand(b2*20))
print("identity residue",expand(Rational(17,37)*b1+Rational(20,37)*b2+(x-y-A)/148+3*(x+y-A-DD)/148-Rational(45,148)*tr))
rng=np.random.default_rng(1);best=0
for _ in range(100000):
    w=np.exp(rng.normal(0,1.5,5))
    if rng.random()<.3:w[rng.integers(1,5)]=0
    L=np.zeros((5,5))
    for (i,j),c in zip([(0,1),(1,2),(2,4),(4,3),(3,1)],w):
        L[i,i]+=c;L[j,j]+=c;L[i,j]-=c;L[j,i]-=c
    e=np.linalg.eigvalsh(L);best=max(best,(e[1]/e[1:]).sum())
print("numeric best",best,"bound",148/45)
