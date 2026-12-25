# transitive solvable P of degree n, prime p|n. P=AB, X orbit of A, Y orbit of B.
# obstruction present if some Hall p'-subgroup H with H∩A,H∩B Hall and an H-orbit O, |O|=n_{p'}, meeting X and Y.
LoadPackage("transgrp");;
pprime:=function(m,p) while m mod p=0 do m:=m/p; od; return m; end;;
np:=1;; H0:=1;; Hs:=1;;hh:=1;;
for n in [4..15] do for p in Set(Factors(n)) do
 tot:=0; esc:=0; skipped:=0;
 for k in [1..NrTransitiveGroups(n)] do
  P:=TransitiveGroup(n,k);
  if IsSolvableGroup(P) and Size(P)<=1300 then
   np:=pprime(n,p);
   H0:=HallSubgroup(P,Difference(Set(Factors(Size(P))),[p]));
   if H0=fail or IsList(H0) then H0:=TrivialSubgroup(P); fi;
   Hs:=AsList(ConjugacyClassSubgroups(P,H0));
   Hs:=List(Hs,h->[h,Filtered(Orbits(h,[1..n]),o->Length(o)=np)]);
   cl:=List(ConjugacyClassesSubgroups(P),Representative);
   for a in [1..Length(cl)] do for b in [a..Length(cl)] do
    A:=cl[a];B:=cl[b];
    if (Size(A)*Size(B)) mod Size(P)=0 and Size(A)<Size(P) and Size(B)<Size(P) then
    if Size(A)*Size(B)=Size(P)*Size(Intersection(A,B)) then
     hh:=Filtered(Hs,h->Size(Intersection(h[1],A))=pprime(Size(A),p) and Size(Intersection(h[1],B))=pprime(Size(B),p));
     for xx in Orbits(A,[1..n]) do for yy in Orbits(B,[1..n]) do
      tot:=tot+1;
      if not ForAny(hh,h->ForAny(h[2],o->Intersection(o,xx)<>[] and Intersection(o,yy)<>[])) then
       esc:=esc+1; if esc<=6 then Print("ESC n=",n," p=",p," T",k," |P|=",Size(P)," |A|=",Size(A)," |B|=",Size(B)," X=",xx," Y=",yy,"\n"); fi; fi;
     od; od;
    fi; fi;
   od; od;
  elif IsSolvableGroup(P) then skipped:=skipped+1; fi;
 od;
 Print("n=",n," p=",p," cases ",tot," escapes ",esc," skipped groups ",skipped,"\n");
od; od;
QUIT;
