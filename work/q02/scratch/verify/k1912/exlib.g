Read("ex.g");
for nm in AllCharacterTableNames(IsSimple,true,IsDuplicateTable,false) do t:=CharacterTable(nm);
 if not IsAbelian(t) and NrConjugacyClasses(t)<=480 then Ex(t,Identifier(t));fi;od;
QUIT;
