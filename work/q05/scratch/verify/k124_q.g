LoadPackage("nq");
F:=FreeGroup("a","b","g","x","y");a:=F.1;b:=F.2;g:=F.3;
base:=[Comm(F.4,F.5)^3,a^3,b^3,g^3];
c:=Comm(a,b);
ex:=[["none",[]],["heis",[Comm(c,a),Comm(c,b)]],["ag",[Comm(a,g)]],["agb",[Comm(a,g),Comm(c,b)]],["ca",[Comm(c,a)]],["cb",[Comm(c,b)]],["gg",[Comm(a^g,a),Comm(b^g,b)]]];
for e in ex do for cl in [7,8] do
N:=NqEpimorphismNilpotentQuotient(F/Concatenation(base,e[2]),[F.4,F.5],cl);
m:=MappingGeneratorsImages(N)[2];C:=Comm(m[1],m[2]);
Print(e[1]," cl",cl," size 3^",Length(Factors(Size(Image(N))))," ord ",Order(C*C^m[3]),"\n");
od;od;QUIT;
