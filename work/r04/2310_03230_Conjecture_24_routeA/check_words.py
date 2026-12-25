# exact check over Z[zeta_12] (n=3, n=6): all tile words of Fig. 16, both direction conventions
import sympy as sp
def mats(w):
    I=sp.I; s=lambda M:M.applyfunc(lambda e:sp.nsimplify(sp.simplify(sp.expand_complex(e))))
    a=sp.Matrix([[I*w,0],[0,1/(I*w)]]); b=sp.Matrix([[I*w,-I*w-I/w],[0,1/(I*w)]]); g=sp.Matrix([[1/(I*w),0],[-I*w-I/w,I*w]])
    return [s(x) for x in (a,b,g)],s
W={'bone1':'(CB)3A(cb)3a','bone2':'C(BA)3c(ba)3','bone3':'B(Ac)3b(aC)3','stone1':'(CB)2(Ac)2(ba)2','stone2':'(BA)2(cb)2(aC)2',
'snake1':'(aCBC)2B(Acbc)2b','snake2':'(CBAB)2A(cbab)2a','snake3':'(CaCB)2A(cAcb)2a','snake4':'C(BCBA)2c(bcba)2','snake5':'B(ABAc)2b(abaC)2','snake6':'C(BAcA)2c(baCa)2','hexagon':'CBAcba'}
import re
for n in (3,6):
    w=sp.Rational(1,2)*(1 if n==6 else -1)+sp.sqrt(3)/2*sp.I
    for conj in (w,sp.conjugate(w)):
        (a,b,g),s=mats(conj); M={'a':a,'b':b,'c':g,'A':s(a.inv()),'B':s(b.inv()),'C':s(g.inv())}
        for k,v in W.items():
            v=re.sub(r'\((\w+)\)(\d)',lambda m:m[1]*int(m[2]),v)
            P=sp.eye(2)
            for ch in v: P=s(P*M[ch])
            print(n,k,v,P.tolist())
