# explicit nonnegative remainder for the Lean lemma `key`
from fractions import Fraction as Fr
names=dict(zip("pqrstuvw",[(2,2),(2,3),(2,4),(3,4),(3,5),(4,4),(4,5),(5,5)]))
def psi(e,f):
    a=lambda x:Fr(1,x[0])+Fr(1,x[1]); p=lambda x:x[0]*x[1]
    return p(e)*a(f)+p(f)*a(e)-sum(e)-sum(f)
L=list(names); t=[]
for i,x in enumerate(L):
    for y in L[i:]:
        c=60*psi(names[x],names[y])*(Fr(1,2) if x==y else 1)
        assert c.denominator==1 and c>=0
        if c: t.append(f"{c}*({x}*{y})")
print(" + ".join(t))
