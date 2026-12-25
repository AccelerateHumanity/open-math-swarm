# for group L: export data for G=(prod of modules):L
# commuting pair classes with multiplicity and fixed-dim vectors
OnePairs:=function(H,mats)  # list of [count, dims] ; mats: list of [q, dim, hom matrices func]
  local res,c,x,C,d,y,D,cnt,v,m,key,pos,rec1,gens,A,dd;
  dd:=NewDictionary([1],true); res:=[];
  for c in ConjugacyClasses(H) do x:=Representative(c); C:=Centralizer(H,x);
    for d in ConjugacyClasses(C) do y:=Representative(d);
      cnt:=Size(c)*Size(d);
      v:=[];
      for m in mats do
        A:=TransposedMat(Concatenation(TransposedMat(Image(m.hom,x)-m.id),TransposedMat(Image(m.hom,y)-m.id)));
        Add(v,m.dim-RankMat(A)); od;
      pos:=LookupDictionary(dd,v);
      if pos=fail then Add(res,[v,cnt]); AddDictionary(dd,v,Length(res)); else res[pos][2]:=res[pos][2]+cnt; fi;
    od; od;
  return res; end;
DoGrp:=function(L,name,extra,maxd)
  local ps,mats,p,M,m,g,h,k,i,S,pi,P,Q,out,PL,PP,PQ,irr;
  ps:=Set(Factors(Size(L)));
  mats:=[]; g:=Pcgs(L);
  for p in Union(ps,extra) do
    irr:=IrreducibleModules(L,GF(p),0);
    for m in irr[2] do if m.dimension<=maxd and p^m.dimension>1 and not ForAll(m.generators,IsOne) then
      h:=GroupHomomorphismByImagesNC(L,Group(m.generators),irr[1],m.generators);
      Add(mats,rec(p:=p,dim:=m.dimension,id:=IdentityMat(m.dimension,GF(p)),hom:=h)); fi; od; od;
  PL:=OnePairs(L,mats);
  for S in Combinations(ps) do if Length(S)>0 and Length(S)<Length(ps) and ps[1] in S then
    P:=HallSubgroup(L,S); Q:=HallSubgroup(L,Difference(ps,S));
    PP:=OnePairs(P,mats); PQ:=OnePairs(Q,mats);
    Print("{\"name\":\"",name,"\",\"n\":",Size(L),",\"pi\":",S,",\"ps\":",ps,",\"mp\":",List(mats,m->m.p),",\"md\":",List(mats,m->m.dim),",\"L\":",PL,",\"P\":",PP,",\"Q\":",PQ,"}\n");
  fi; od; end;
SetPrintFormattingStatus("*stdout*",false);
for n in [lo..hi] do if Length(Set(Factors(n)))>1 and SMALL_AVAILABLE(n)<>fail and not n in [384,192,288,320] then
 for i in [1..NrSmallGroups(n)] do L:=SmallGroup(n,i);
  if IsSolvableGroup(L) and not IsNilpotentGroup(L) and ForAll(Set(Factors(n)),p->IsTrivial(HallSubgroup(L,[p])) or true) then
   DoGrp(L,Concatenation(String(n),"_",String(i)),[2,3,5,7],8); fi; od; fi; od;
QUIT;
