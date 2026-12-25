SG:=function(G) local t,i; i:=Irr(G); return [Sum(i,x->Sum(ValuesOfClassFunction(x))),Sum(i,x->x[1])]; end;
E5:=ExtraspecialGroup(125,5);;A:=AutomorphismGroup(E5);;
Print("order Aut ",Size(A),"\n");
iso:=IsomorphismPermGroup(A);;P:=Image(iso);;
syl:=SylowSubgroup(P,2);;
# subgroups of order 24,12,8 of Aut centralising Z(E5), order prime to 5, up to conjugacy
zz:=Center(E5);;z:=GeneratorsOfGroup(zz)[1];;
C:=Stabilizer(A,z,function(x,a) return Image(a,x);end);;
CP:=Image(iso,C);; Print("C_Aut(Z) ",Size(CP),"\n");
for c in ConjugacyClassesSubgroups(CP) do H:=Representative(c);
 if Size(H) mod 5<>0 and Size(H)>1 then
  HA:=PreImage(iso,H); G:=SemidirectProduct(HA,E5);
  Print(Size(G)," H=",StructureDescription(H)," [s,Gamma]=",SG(G),"\n"); fi; od;
QUIT;
