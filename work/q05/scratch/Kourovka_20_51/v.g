# Frobenius C_91 : C_3 with u=9 (9^3=729=1 mod 91, 9-1=8 coprime to 91) -> expect 33
G:=Group((1,2));
F:=FreeGroup("x","y");; x:=F.1;; y:=F.2;;
G:=F/[x^91, y^3, y^-1*x*y*x^-9];; G:=Image(IsomorphismPermGroup(G));;
Print(Size(G)," ",NrConjugacyClasses(G),"\n");
# C_3^2 acting on F_7^3 with kernels <b>,<a>,<ab>; expect 63
A:=[[2,0,0],[0,1,0],[0,0,2]]*One(GF(7));; B:=[[1,0,0],[0,2,0],[0,0,4]]*One(GF(7));;
H:=Group(A,B);; Print(Size(H),"\n");
V:=GF(7)^3;; 
G2:=SemidirectProduct(H, V);; Print(Size(G2)," ",NrConjugacyClasses(G2),"\n");
QUIT;
