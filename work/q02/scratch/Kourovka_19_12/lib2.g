Read("export.g");
names:=AllCharacterTableNames(IsSimple,true,IsDuplicateTable,false);
ts:=List(names,CharacterTable); SortParallel(List(ts,NrConjugacyClasses),ts);
for t in ts do if NrConjugacyClasses(t)>=184 then Exp1(t,Identifier(t));fi;od;
QUIT;
