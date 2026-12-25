# Direct search: solvable G (SmallGroups), faithful nonlinear irreducible a,b with a*b irreducible.
fh:=function(G) local h,N; h:=0; while Size(G)>1 do N:=FittingSubgroup(G); G:=G/N; h:=h+1; od; return h; end;;
test:=function(G) local T,ir,f,i,j,p;
  T:=CharacterTable(G); ir:=Irr(T);
  f:=Filtered(ir,x->x[1]>1 and Length(ClassPositionsOfKernel(x))=1);
  for i in [1..Length(f)] do for j in [i..Length(f)] do
    p:=f[i]*f[j]; if ScalarProduct(T,p,p)=1 then return [i,j]; fi; od; od;
  return fail; end;;
checked:=0;; hits:=0;;
for n in [2..MAXN] do
  if not IsPrimePowerInt(n) or n<64 then   # p-groups: settled (Adan-Bante-Loukaki-Moreto)
  k:=NumberSmallGroups(n);
  if k<=MAXK then
   for i in [1..k] do
    G:=SmallGroup(n,i);
    if IsSolvableGroup(G) and not IsAbelian(G) and fh(G)>=MINH then
      checked:=checked+1; r:=test(G);
      if r<>fail then hits:=hits+1; Print("HIT ",[n,i],r,"\n"); fi;
    fi; od;
  else Print("skip order ",n," (",k," groups)\n"); fi; fi;
od;
Print("checked ",checked," hits ",hits,"\n"); QUIT;
