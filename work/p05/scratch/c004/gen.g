# p, k, r set outside. Writes p-groups of rank 2 with automorphisms s of order r such that s^(r/2) = -1 on P/Phi(P).
LoadPackage("autpgrp");;
RandAut:=function(gens,n) local a,i; a:=Random(gens); for i in [1..n] do a:=a*Random(gens); od; return a; end;;
run:=function(p,k,r,file,tries)
 local i,G,A,B,gens,t,s,o,m,els,mg,phi,ok,cnt,x,e;
 for i in [1..NumberSmallGroups(p^k)] do
  G:=SmallGroup(p^k,i);
  if RankPGroup(G)<>2 then continue; fi;
  if Length(Set(AbelianInvariants(G)))<>1 then continue; fi;
  A:=AutomorphismGroupPGroup(G); if A.size mod r<>0 then continue; fi;
  B:=ConvertHybridAutGroup(A); gens:=GeneratorsOfGroup(B); phi:=FrattiniSubgroup(G); mg:=MinimalGeneratingSet(G);
  cnt:=0; els:=fail;
  for t in [1..tries] do
   if cnt>=3 then break; fi;
   s:=RandAut(gens,12); 
   # order on G
   o:=1; x:=List(mg,g->Image(s,g)); while x<>mg do x:=List(x,g->Image(s,g)); o:=o+1; od;
   if o mod r<>0 then continue; fi;
   s:=s^(o/r); 
   e:=s^(r/2);
   if not ForAll(mg,g->Image(e,g)*g in phi) then continue; fi;
   cnt:=cnt+1;
   if els=fail then els:=AsSSortedList(G); fi;
   AppendTo(file,p," ",p^k," ",i," ",r,"\n");
   AppendTo(file,JoinStringsWithSeparator(List(els,x->String(Position(els,x*mg[1])-1))," "),"\n");
   AppendTo(file,JoinStringsWithSeparator(List(els,x->String(Position(els,x*mg[2])-1))," "),"\n");
   AppendTo(file,JoinStringsWithSeparator(List(els,x->String(Position(els,Image(s,x))-1))," "),"\n");
  od;
  Print(p,"^",k," #",i," ab",AbelianInvariants(G)," mult",AbelianInvariantsMultiplier(G)," found ",cnt,"\n");
 od;
end;;
