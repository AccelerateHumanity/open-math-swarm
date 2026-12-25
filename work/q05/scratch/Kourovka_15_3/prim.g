# solvable irreducible H<=GL(n,p), p^n<=729 or so: look for H=C(u)C(v), u,v<>0
LoadPackage("primgrp");;
cnt:=0;; bad:=[];;
for d in Filtered([4..729],IsPrimePowerInt) do
 for i in [1..NrPrimitiveGroups(d)] do
  G:=PrimitiveGroup(d,i);
  if IsSolvableGroup(G) then
   cnt:=cnt+1; H:=Stabilizer(G,1); o:=Orbits(H,[2..d]); s:=List(o,Length);
   if Size(H)>1 then
   for a in [1..Length(o)] do 
    A:=fail;
    for b in [a..Length(o)] do
     if (Size(H) mod (s[a]*s[b]))=0 then
      if A=fail then A:=Stabilizer(H,o[a][1]); fi;
      if Length(Orbit(A,o[b][1]))=s[b] then Add(bad,[d,i,s[a],s[b]]); Print("HIT ",d," ",i," ",s[a]," ",s[b],"\n"); fi;
     fi;
    od; od; fi;
  fi;
 od;
 Print(d," done, solvable so far ",cnt," hits ",Length(bad),"\n");
od;
QUIT;
