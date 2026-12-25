from griess import *
w=W2(g2())
for kap in (F(11,10),F(12,10),F(13,10),F(14,10),F(3,2),F(8,5),F(9,5),F(2),F(21,10)):
    S,B,el,L=w.run(kap)
    c=2*B[0][0]/kap**2
    print(kap,float(c),"N",float(B[1][2]),B[1][1],B[2][2],[float(z) for z in S[1][1]],[float(z) for z in S[2][2]],[float(z) for z in S[1][2]])
