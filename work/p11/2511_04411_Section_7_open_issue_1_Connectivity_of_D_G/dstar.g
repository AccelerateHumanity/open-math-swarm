LoadPackage("smallgrp");LoadPackage("primgrp");LoadPackage("transgrp");
# Components of D*(G) on conjugacy classes of subgroups.  Each component of D*(G) is
# invariant under conjugation, so D*(G) and this quotient have the same number of components.
# Returns [number of components, edges with both ends bad for all non-normal maximals].
Analyse:=function(G)
 local cl,reps,maxs,nn,mask,inc,n,i,j,adj,H,K,k,ok,comp,c,st,x,y,bad,be,o,ms,nmask,g,common;
 o:=Size(G);
 cl:=Filtered(ConjugacyClassesSubgroups(G),c->Size(Representative(c))>1 and Size(Representative(c))<o);
 cl:=Filtered(cl,c->Size(c)>1);       # normal subgroups are isolated
 reps:=List(cl,Representative); n:=Length(cl);
 maxs:=Concatenation(List(ConjugacyClassesMaximalSubgroups(G),AsList));
 nn:=Filtered(maxs,M->not IsNormal(G,M));
 inc:=H->BlistList([1..Length(maxs)],Filtered([1..Length(maxs)],i->IsSubset(maxs[i],GeneratorsOfGroup(H))));
 ms:=List(reps,inc);
 nmask:=List(cl,c->Set(List(AsList(c),inc)));
 adj:=List([1..n],i->[]); 
 for i in [1..n] do for j in [i..n] do
   ok:=false;
   for k in nmask[j] do
     common:=IntersectionBlist(ms[i],k);
     if SizeBlist(common)=0 then ok:=true; break; fi;
   od;
   if ok and i<>j and Size(reps[i])*Size(reps[j])=o*Size(Intersection(reps[i],reps[j])) then ok:=false; fi;
   if ok then AddSet(adj[i],j); AddSet(adj[j],i); fi;
 od; od;
 comp:=List([1..n],i->0); c:=0;
 for i in [1..n] do if comp[i]=0 and Length(adj[i])>0 then
   c:=c+1; st:=[i]; comp[i]:=c;
   while Length(st)>0 do x:=Remove(st); for y in adj[x] do if comp[y]=0 then comp[y]:=c; Add(st,y); fi; od; od;
 fi; od;
 bad:=Filtered([1..n],i->ForAll(nn,M->IsSubset(Core(G,M),reps[i]) or Size(reps[i])*Size(M)=o*Size(Intersection(reps[i],M))));
 be:=0; for i in bad do be:=be+Number(adj[i],j->j>=i and j in bad); od;
 return [c,be,reps,adj,comp,bad];
end;
Run:=function(lo,hi)
 local n,i,G,r,cnt,bcnt;
 cnt:=0;bcnt:=0;
 for n in [lo..hi] do
  if IsPrimePowerInt(n) or n=192 then continue; fi;
  for i in [1..NrSmallGroups(n)] do
   G:=SmallGroup(n,i); if IsNilpotentGroup(G) then continue; fi;
   if IsSolvableGroup(G) then G:=Image(IsomorphismPcGroup(G)); fi;
   r:=Analyse(G); cnt:=cnt+1;
   if r[2]>0 then bcnt:=bcnt+1; if bcnt<=25 then Print("badedge ",[n,i]," ",StructureDescription(G)," ",r[2],"\n"); fi; fi;
   if r[1]<>1 then Print("DISCONNECTED ",[n,i]," ",StructureDescription(G)," comps ",r[1],"\n"); fi;
  od;
  if n mod 12=0 then Print("done ",n," groups ",cnt," withbad ",bcnt,"\n"); fi;
 od;
end;
