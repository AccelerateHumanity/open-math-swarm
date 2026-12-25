LoadPackage("ctbllib");;
names:=AllCharacterTableNames(IsDuplicateTable,false);;
Print("version ",InstalledPackageVersion("ctbllib")," tables ",Length(names),"\n");
cnt:=0;; ch:=0;; bad:=0;; skipped:=[];; nonsol:=0;;
for nm in names do
 t:=CharacterTable(nm);
 if t=fail then Add(skipped,nm); continue; fi;
 if IsSolvable(t) then continue; fi; cnt:=cnt+1; nonsol:=nonsol+1;
 n:=Size(t);; o:=OrdersClassRepresentatives(t);;
 for x in Irr(t) do ch:=ch+1;
  q:=n/x[1]; z:=ClassPositionsOfCentre(x);; k:=ClassPositionsOfKernel(x);;
  # strong form: order of g modulo Z(chi) divides |G:Z(chi)|/chi(1)
  zs:=Sum(SizesConjugacyClasses(t){z});;
  for i in [1..Length(o)] do if x[i]<>0*x[i] then
    if q mod o[i]<>0 then bad:=bad+1; Print("COUNTEREXAMPLE ",nm," deg ",x[1]," class ",i," order ",o[i],"\n"); fi;
    m:=o[i]; if zs>1 then m:=First(DivisorsInt(o[i]),d->PowerMap(t,d,i) in z); fi;
    if (q/zs) mod m<>0 then Print("STRONGFAIL ",nm," deg ",x[1]," class ",i," modorder ",m,"\n"); fi;
  fi; od;
 od;
 if cnt mod 100=0 then Print(cnt,"\n"); fi;
 
od;
Print("DONE tables ",cnt," nonsolvable ",nonsol," chars ",ch," bad ",bad," skipped ",skipped,"\n");
QUIT;
