LoadPackage("smallgrp");;
isW:=function(G) local a,c,H; a:=Index(G,DerivedSubgroup(G));
 for H in MaximalSubgroupClassReps(G) do if Index(H,DerivedSubgroup(H))>a then return false;fi;od;
 for c in ConjugacyClassesSubgroups(G) do H:=Representative(c);
  if Size(H)>a and Index(H,DerivedSubgroup(H))>a then return false;fi;od; return true;end;
# order 256: derived subgroup nonabelian with abelianization order 16
ct:=0;; m:=0;;
for i in [1..NumberSmallGroups(256)] do G:=SmallGroup(256,i); d:=DerivedSubgroup(G); if Size(d)=16 then m:=m+1; if not IsAbelian(d) then ct:=ct+1; fi;fi;od;
Print("256: |G'|=16: ",m," nonabelian G': ",ct,"\n");
# exponent-5 class-3 example b=m=1, order 5^6
F:=FreeGroup("u","q","e","f","w","z");; u:=F.1;q:=F.2;e:=F.3;f:=F.4;w:=F.5;z:=F.6;
r:=List([u,q,e,f,w,z],x->x^5);;
cm:=[[q,u,w],[w,u,z],[e,f,z]];;
g:=[u,q,e,f,w,z];;
for i in [1..6] do for j in [i+1..6] do t:=First(cm,c->Set([c[1],c[2]])=Set([g[i],g[j]])); if t=fail then Add(r,Comm(g[i],g[j])); else Add(r,Comm(t[1],t[2])*t[3]^-1);fi;od;od;
G:=PcGroupFpGroup(F/r);
Print("example ",Size(G)," class ",NilpotencyClassOfGroup(G)," exp ",Exponent(G)," weakly max ",isW(G)," dl ",DerivedLength(G),"\n");
QUIT;
