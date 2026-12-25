from griess import *
w=W2(g2())
def w3(kap):
    S,B,el,L=w.run(kap)
    u,U=state(el[1]),state(el[2])
    a=modes(w,el[1],0,U,2); b=modes(w,el[1],1,U,2)
    db=modes(w,L,0,b,2)              # L_(0)=T
    h=lc((1,a),(F(-1,2),db))
    z=modes(w,el[1],2,h,3)
    n=-modes(w,el[2],3,z,2).get((),F(0))
    return B[1][2],n
for kap in (F(-3),F(-1),F(-1,10),F(12,10),F(13,10),F(14,10),F(3,2),F(8,5),F(9,5),F(19,10),F(3)):
    N,n=w3(kap);print(kap,"c",float(-4*(6*kap-7)*(kap-2)/kap),"N",float(N),"w3 norm",n,float(n))
