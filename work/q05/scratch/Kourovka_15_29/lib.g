# Search for p-groups G with |Aut G| = |G| (necessary for Aut G ~ G).
# Filter: every f in Hom(G, Z(G) meet Phi(G)) gives a central automorphism g -> g f(g);
# |Autcent| <= |Z_2(G)| is forced by |Inn.Autcent| <= |G|.
LoadPackage("smallgrp");;LoadPackage("autpgrp");;
# |Hom(A,B)| for abelian p-groups from their invariants
HomOrd:=function(a,b) local r,x,y; r:=1; for x in a do for y in b do r:=r*Gcd(x,y); od; od; return r; end;;
# returns true when the filter excludes G
Excluded:=function(G,n,p) local Z,F,C,H,s,d;
  Z:=Center(G); F:=FrattiniSubgroup(G); C:=Intersection(Z,F);
  d:=LogInt(n/Size(F),p);
  if IsTrivial(C) then return false; fi;
  s:=Length(AbelianInvariants(C));
  if p^(d*s)>n then return true; fi;
  H:=HomOrd(AbelianInvariants(G),AbelianInvariants(C));
  if H>n then return true; fi;
  return H>Size(Centre(G/Z))*Size(Z);
end;;
# invariants separating G from its automorphism group
Inv:=function(G) return [Size(Center(G)),AbelianInvariants(Center(G)),AbelianInvariants(G),
   List(LowerCentralSeries(G),Size),List(UpperCentralSeries(G),Size),Size(FrattiniSubgroup(G)),NrConjugacyClasses(G),
   Collected(List(ConjugacyClasses(G),c->[Order(Representative(c)),Size(c)]))]; end;;
Scan:=function(n,lo,hi) local p,i,G,A,B,surv,eq,t;
  p:=Factors(n)[1]; surv:=0; eq:=0; t:=Runtime();
  for i in [lo..hi] do G:=SmallGroup(n,i);
    if not Excluded(G,n,p) then surv:=surv+1;
      A:=AutomorphismGroupPGroup(G);
      if A.size=n then eq:=eq+1; B:=PcGroupAutPGroup(A);
        Print("EQ ",n," ",i," ",Inv(G)=Inv(B),"\n"); fi;
    fi; od;
  Print("DONE ",n," ",lo," ",hi," tested ",hi-lo+1," survivors ",surv," sizeeq ",eq," ms ",Runtime()-t,"\n"); end;;
