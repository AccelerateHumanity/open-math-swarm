LoadPackage("ctbllib");;
SizeScreen([100000,1000]);;
seen:=[];;
for n in AllCharacterTableNames(IsSimple,true,IsAbelian,false,IsDuplicateTable,false) do
 t:=CharacterTable(n); 
 o:=OrdersClassRepresentatives(t);; c:=SizesConjugacyClasses(t);;
 s:=Set(o);;
 cnt:=List(s,k->[k,Sum(Filtered([1..Length(o)],i->o[i]=k),i->c[i])]);
 info:=IsomorphismTypeInfoFiniteSimpleGroup(t);
 Print("[\"",n,"\",",Size(t),",",cnt,",\"",info.name,"\"]\n");
od;
QUIT;
