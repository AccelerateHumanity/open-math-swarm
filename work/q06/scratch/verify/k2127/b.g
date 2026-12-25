SizeScreen([4000,30]);; LoadPackage("ctbllib");;
nms:=Filtered(AllCharacterTableNames(IsSimple,true,IsAbelian,false,IsDuplicateTable,false),n->HasMaxes(CharacterTable(n)));;
Print(Length(nms),"\n");
chk:=function(t,perm) local k,z,ch,sz,irr,al; k:=NrConjugacyClasses(t); z:=Filtered([1..k],i->perm[i]=0); sz:=SizesConjugacyClasses(t); irr:=Irr(t);
 # class function f=indicator of derangements; f*f(g)=(1/|G|)... coefficients <f,chi>
 al:=List(irr,c->Sum(z,i->sz[i]*ComplexConjugate(c[i])));
 return Filtered([1..k],g->Sum([1..k],j->al[j]^2*irr[j][g]/irr[j][1])=0); end;;
tot:=0;; possible:=0;;
for nm in nms do t:=CharacterTable(nm); bad:=[];
 for m in Maxes(t) do s:=CharacterTable(m); f:=GetFusionMap(s,t);
  if f=fail then possible:=possible+1; fs:=PossibleClassFusions(s,t); if fs=[] then Print("NOFUS ",m,"\n"); fi; else fs:=[f]; fi;
  for p in Set(fs,x->ValuesOfClassFunction(InducedClassFunctionsByFusionMap(s,t,[TrivialCharacter(s)],x)[1])) do
   tot:=tot+1; if p[1]<>Size(t)/Size(s) then Print("DEG ",m,"\n"); fi;
   b:=chk(t,p); if b<>[] then Add(bad,[m,b]); fi; od; od;
 if bad<>[] then Print("BAD ",nm,bad,"\n"); fi; Print(nm," ",Length(Maxes(t)),"; "); od;
Print("\ntotal ",tot," without stored fusion ",possible,"\n"); QUIT;
