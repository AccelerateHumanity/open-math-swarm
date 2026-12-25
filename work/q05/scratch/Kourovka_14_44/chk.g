Read("gen2.g.lib");
Kdirect:=function(L,mlist)
  local reg,Ggens,g,i,j,vs,off,pts,perm,mk,act,V,v,N;
  reg:=IsomorphismPermGroup(L); N:=NrMovedPoints(Image(reg));
  Ggens:=[];
  act:=function(g,tr) local perms,off,i,V,lst,im; lst:=ShallowCopy(ListPerm(Image(reg,g),N)); off:=N;
    for i in [1..Length(mlist)] do V:=Elements(GF(mlist[i].p)^mlist[i].dim);
      im:=List(V,v->Position(V,v*Image(mlist[i].hom,g)+tr[i])+off); Append(lst,im); off:=off+Length(V); od;
    return PermList(lst); end;
  for g in GeneratorsOfGroup(L) do Add(Ggens,act(g,List(mlist,m->Zero(GF(m.p))*[1..m.dim]))); od;
  for i in [1..Length(mlist)] do for j in [1..mlist[i].dim] do
    Add(Ggens,act(One(L),List([1..Length(mlist)],k->IdentityMat(mlist[k].dim,GF(mlist[k].p))[Minimum(j,mlist[k].dim)]*(One(GF(mlist[k].p))*Number([k],x->x=i))))); od; od;
  return Group(Ggens); end;
L:=SmallGroup(24,12);; ps:=[2,3];
mats:=[];
for p in [2,3,5] do irr:=IrreducibleModules(L,GF(p),0);
  for m in irr[2] do if not ForAll(m.generators,IsOne) and m.dimension<=3 then
   Add(mats,rec(p:=p,dim:=m.dimension,id:=IdentityMat(m.dimension,GF(p)),hom:=GroupHomomorphismByImagesNC(L,Group(m.generators),irr[1],m.generators))); fi; od; od;
Print(List(mats,m->[m.p,m.dim]),"\n");
PL:=OnePairs(L,mats);
for sel in [[1],[2],[3],[1,3],[2,2]] do
  G:=Kdirect(L,mats{sel}); kd:=NrConjugacyClasses(G);
  kf:=Sum(PL,t->t[2]*Product(sel,i->mats[i].p^t[1][i]))/Size(L);
  Print(sel," ",Size(G)," ",kd," ",kf,"\n"); od;
QUIT;
