# all groups of the orders in range lo..hi (skipping orders with > maxn groups): print those with s <= Gamma, nonabelian
LoadPackage("smallgrp");;
for n in [lo..hi] do
 if (not IsPrimePowerInt(n)) and NumberSmallGroups(n)<=maxn then
 for i in [1..NumberSmallGroups(n)] do
  G:=SmallGroup(n,i); if not IsAbelian(G) and not IsNilpotentGroup(G) then
  t:=Irr(G); s:=Sum(t,x->Sum(ValuesOfClassFunction(x))); g:=Sum(t,x->x[1]);
  if s<=g then Print("HIT ",n," ",i," ",StructureDescription(G)," ",s," ",g,"\n"); fi; fi;
 od; fi;
 if n mod 20=0 then Print("done ",n,"\n"); fi;
od; QUIT;
