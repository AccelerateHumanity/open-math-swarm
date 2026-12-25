# from group elements only: D->E support by multiplying out; matching by simple augmentation
bf:=function(G,nm) local cl,k,c,d,A,x,e,mt,go,vis,bad,sz,r,cc;
 cl:=ConjugacyClasses(G);k:=Length(cl);bad:=0;
 for c in [1..k] do cc:=AsList(cl[c]);A:=[];
  for d in [1..k] do r:=Representative(cl[d]);
   A[d]:=Set(cc,x->PositionProperty(cl,y->r*x in y));od;
  mt:=List([1..k],x->0);
  go:=function(d) local e;for e in A[d] do if not vis[e] then vis[e]:=true;if mt[e]=0 or go(mt[e]) then mt[e]:=d;return true;fi;fi;od;return false;end;
  sz:=0;for d in [1..k] do vis:=List([1..k],x->false);if go(d) then sz:=sz+1;fi;od;
  if sz<k then bad:=bad+1;fi;od;
 Print(nm," k=",k," failing classes ",bad,"\n");end;
bf(SymmetricGroup(4),"S4");bf(AlternatingGroup(4),"A4");bf(SymmetricGroup(5),"S5");
for q in [5,7,8,9,11,13,16] do bf(PSL(2,q),Concatenation("L2(",String(q),")"));od;
bf(AlternatingGroup(7),"A7");bf(PSL(3,3),"L3(3)");bf(MathieuGroup(11),"M11");
QUIT;
