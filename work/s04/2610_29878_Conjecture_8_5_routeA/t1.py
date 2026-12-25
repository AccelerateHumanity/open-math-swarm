from griess import *
import sys
for name,dat in (("G2(a1)",g2()),("C3(4,2)",classical('C',(4,2))),("D4(5,3)",classical('D',(5,3)))):
    w=W2(dat)
    for kap in (F(-1),F(-7,3)):
        S,B,el,L=w.run(kap)
        q=2*w.run(kap)[1][0][0]/kap**2
        print(name,"dim g0",w.d,"dim W2",len(B),"kappa",kap,"c from L-norm",q,"inv",invariant(S,B))
        print("  gram",[[str(t) for t in r] for r in B])
        print("  f o f",S[0][0])
