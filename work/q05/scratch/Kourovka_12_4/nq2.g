LoadPackage("nq");
F:=FreeGroup("a","b","g","x","y");
x:=F.4;y:=F.5;
for cl in [4..12] do
 G:=F/[Comm(x,y)^3,F.1^3,F.2^3,F.3^3];
 t:=Runtime();
 N:=NqEpimorphismNilpotentQuotient(G,[x,y],cl);
 m:=MappingGeneratorsImages(N)[2];
 A:=m[1];B:=m[2];H:=m[3];
 C:=Comm(A,B);
 Print(cl," hirsch/len ",Length(Pcp(Image(N)))," order cc^g ",Order(C*C^H)," H order ",Size(Subgroup(Image(N),[C,C^H]))," exponents G':",Set(List(Pcp(DerivedSubgroup(Image(N))),Order)),"\n");
od;
