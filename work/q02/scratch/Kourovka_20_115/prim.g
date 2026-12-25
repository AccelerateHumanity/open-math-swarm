# non-solvable primitive groups of small order: tables computed from scratch
SetInfoLevel(InfoWarning,0);
cnt:=0;; bad:=0;;
for d in [5..200] do for i in [1..NrPrimitiveGroups(d)] do
 G:=PrimitiveGroup(d,i); n:=Size(G);
 if n<=200000 and not IsSolvableGroup(G) then
  t:=CharacterTable(G);; o:=OrdersClassRepresentatives(t);;
  for x in Irr(t) do for j in [1..Length(o)] do
   if x[j]<>0 and (n/x[1]) mod o[j]<>0 then bad:=bad+1; Print("COUNTEREXAMPLE ",[d,i,n,x[1],o[j]],"\n"); fi; od; od;
  cnt:=cnt+1; if cnt mod 25=0 then Print([cnt,d,i,n],"\n"); fi;
 fi; od; od;
Print("DONE groups ",cnt," bad ",bad,"\n"); QUIT;
