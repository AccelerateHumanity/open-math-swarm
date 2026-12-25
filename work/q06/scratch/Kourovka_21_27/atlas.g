SizeScreen([4000,30]);;
LoadPackage("ctbllib");;
names:=Filtered(AllCharacterTableNames(IsSimple,true,IsAbelian,false,IsDuplicateTable,false),n->HasMaxes(CharacterTable(n)));; SortBy(names,n->NrConjugacyClasses(CharacterTable(n)));;
Print("simple tables: ",Length(names),"\n");
for nm in names do
  t:=CharacterTable(nm);
  if not HasMaxes(t) then Print("NOMAXES ",nm,"\n"); continue; fi;
  k:=NrConjugacyClasses(t); irr:=Irr(t); bad:=[]; seen:=[]; strong:=true;
  for m in Maxes(t) do
    s:=CharacterTable(m); f:=GetFusionMap(s,t);
    if f=fail then f:=Set(PossibleClassFusions(s,t),Set); else f:=[Set(f)]; fi;
    for x in f do
      D:=Difference([1..k],x);
      if D in seen then continue; fi; AddSet(seen,D);
      # class sums: total = sum over i,j in D of structure constants
      cov:=[1];
      szs:=SizesConjugacyClasses(t);
      w:=List(irr,c->Sum(D,i->szs[i]*c[i]));
      for g in [2..k] do
        v:=Sum([1..Length(irr)],i->w[i]^2*ComplexConjugate(irr[i][g])/irr[i][1]);
        if v<>0 then Add(cov,g); fi;
      od;
      if Length(cov)<k then Add(bad,[m,Difference([1..k],cov)]); fi;
    od;
  od;
  Print("OK? ",nm," order ",Size(t)," maxes ",Length(Maxes(t))," bad: ",bad,"\n");
od;
QUIT;
