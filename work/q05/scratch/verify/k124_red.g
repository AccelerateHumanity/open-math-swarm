# shrink the class-8 quotient to a small 3-group still containing z=(c c^g)^3<>1; dump pc presentation
LoadPackage("nq");
F:=FreeGroup("a","b","g","x","y");a:=F.1;b:=F.2;g:=F.3;
N:=NqEpimorphismNilpotentQuotient(F/Concatenation([Comm(F.4,F.5)^3,a^3,b^3,g^3],extra(F)),[F.4,F.5],8);
Q:=Image(N);m:=MappingGeneratorsImages(N)[2]{[1..3]};
w:=function(m) local c; c:=Comm(m[1],m[2]); return (c*c^m[3])^3; end;
Print("start 3^",Length(Factors(Size(Q)))," z order ",Order(w(m)),"\n");
iso:=IsomorphismPcGroup(Q);m:=List(m,x->Image(iso,x));Q:=Image(iso);
repeat
 Z:=Centre(Q);O:=Omega(Z,3,1);z:=w(m);
 B:=Pcgs(O);n:=Length(B);
 done:=(n=1);
 if not done then
  e:=ExponentsOfPcElement(B,z);p:=PositionProperty(e,i->i<>0);
  gens:=List(Difference([1..n],[p]),i->B[i]);  # complement to <z>: p-th coordinate 0
  h:=NaturalHomomorphismByNormalSubgroup(Q,Subgroup(Q,gens));
  m:=List(m,x->Image(h,x));Q:=Image(h);
  Print("size 3^",Length(Pcgs(Q))," z ord ",Order(w(m)),"\n");
 fi;
until done;
L:=LowerCentralSeriesOfGroup(Q);bas:=[];wt:=[];
for i in [1..Length(L)-1] do for x in ModuloPcgs(L[i],L[i+1]) do Add(bas,x);Add(wt,i);od;od;
P:=PcgsByPcSequence(FamilyObj(One(Q)),bas);n:=Length(P);
E:=x->ExponentsOfPcElement(P,x);
PrintTo(outf,"{\"n\":",n,",\"wt\":",wt,",\"ro\":",RelativeOrders(P),",\"pow\":",List(P,x->E(x^3)),",\"conj\":",List([1..n],j->List([1..j-1],i->E(P[j]^P[i]))),",\"gens\":",List(m,E),"}\n");
Print("final 3^",n," weights ",Collected(wt)," derived length ",DerivedLength(Q),"\n");
QUIT;
