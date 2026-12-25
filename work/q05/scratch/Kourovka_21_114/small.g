LoadPackage("smallgrp");;
isW:=function(G) local a,c,H; a:=Index(G,DerivedSubgroup(G));
 for H in MaximalSubgroupClassReps(G) do if Index(H,DerivedSubgroup(H))>a then return false;fi;od;
 for c in ConjugacyClassesSubgroups(G) do H:=Representative(c);
  if Size(H)>a and Index(H,DerivedSubgroup(H))>a then return false;fi;od; return true;end;
for q in [[2,3],[2,4],[2,5],[2,6],[3,3],[3,4],[3,5],[3,6],[5,3],[5,4],[5,5]] do
 n:=q[1]^q[2]; L:=Filtered([1..NumberSmallGroups(n)],i->not IsAbelian(SmallGroup(n,i)) and isW(SmallGroup(n,i)));
 # class-3 rigidity check: gamma_3 of order p => C' = G' cap Z, C=C_G(G')
 bad:=0; c3:=0; e3:=[];
 for i in L do G:=SmallGroup(n,i); l:=LowerCentralSeries(G);
  if Length(l)=4 then if Exponent(G)=q[1] then Add(e3,i);fi; if Size(l[3])=q[1] then c3:=c3+1; C:=Centralizer(G,l[2]);
   if DerivedSubgroup(C)<>Intersection(l[2],Centre(G)) then bad:=bad+1;fi;fi;fi; od;
 Print(q," nonab weakly max: ",Length(L)," classes ",Collected(List(L,i->NilpotencyClassOfGroup(SmallGroup(n,i))))," dl ",Collected(List(L,i->DerivedLength(SmallGroup(n,i))))," rigidity checked ",c3," bad ",bad," class3 exp p ",e3,"\n");
od;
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
Print("example ",Size(G)," class ",NilpotencyClassOfGroup(G)," exp ",Exponent(G)," weakly max ",isW(G)," id ",IdGroup(G),"\n");
QUIT;
