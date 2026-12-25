# all (H,a,m): H of order 97..127, a of order m>=7, H=<a,b> for some b, no subgroup of prime order of <a> normal in H
LoadPackage("smallgrp");;
for o in [97..127] do for i in [1..NumberSmallGroups(o)] do
 H:=SmallGroup(o,i); 
 for c in ConjugacyClasses(H) do a:=Representative(c); m:=Order(a);
  if m>=7 and ForAll(PrimeDivisors(m), p->not IsNormal(H,Subgroup(H,[a^(m/p)]))) then
   if ForAny(H,b->Size(Subgroup(H,[a,b]))=o) then
    Print([o,i]," m=",m," ",StructureDescription(H)," orders ",Set(List(H,Order)),"\n"); fi; fi;
 od; od; od;
Print("done\n"); QUIT;
