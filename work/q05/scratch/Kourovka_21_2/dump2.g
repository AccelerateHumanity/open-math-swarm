LoadPackage("ctbllib");;
SizeScreen([100000,1000]);;
seen:=[];;
for n in ["M11","M12","J1","M22","J2","M23","HS","J3","M24","McL","He","Ru","Suz","ON","Co3","Co2","Fi22","HN","Ly","Th","Fi23","Co1","J4","F3+","B","M","2F4(2)'","L3(3)","U3(3)","L3(4)","U4(2)","U3(4)","U3(5)","S4(4)","S6(2)","L3(5)","G2(3)","G2(4)","U4(3)","U5(2)","L4(3)","L5(2)","L3(7)","U3(7)","L3(8)","U3(8)","U3(9)","L3(9)","U3(11)","S4(5)","S4(7)","O8+(2)","O8-(2)","3D4(2)","O7(3)","S6(3)","O8+(3)","O8-(3)","O10+(2)","O10-(2)","S8(2)","U6(2)","G2(5)","R(27)","L6(2)","L7(2)","F4(2)","2E6(2)","U4(4)","U4(5)","L4(4)","S6(4)"] do
 t:=CharacterTable(n); if t=fail then Print("#",n,"\n"); continue; fi; 
 o:=OrdersClassRepresentatives(t);; c:=SizesConjugacyClasses(t);;
 s:=Set(o);;
 cnt:=List(s,k->[k,Sum(Filtered([1..Length(o)],i->o[i]=k),i->c[i])]);
 info:=IsomorphismTypeInfoFiniteSimpleGroup(t);
 Print("[\"",n,"\",",Size(t),",",cnt,",\"",info.name,"\"]\n");
od;
QUIT;
