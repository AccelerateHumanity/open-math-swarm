LL:=[5,6,7];;CL:=14;;
# Largest p-quotient of G_L = <x,y | w^5, |w|<=L>; test Engel words e_n = [x,y,...,y].
F:=FreeGroup("x","y");; x:=F.1;; y:=F.2;;
words:=function(L) local seen,out,t,l,w,rots,i,inv,ts,c;
 out:=[];seen:=Set([]);
 for l in [1..L] do for t in Tuples([1,2,-1,-2],l) do
  if ForAll([1..l],i->t[i]<>-t[i mod l+1]) or l=1 then
   inv:=-Reversed(t); c:=t;
   for i in [0..l-1] do
    ts:=Concatenation(t{[i+1..l]},t{[1..i]}); if ts<c then c:=ts;fi;
    ts:=Concatenation(inv{[i+1..l]},inv{[1..i]}); if ts<c then c:=ts;fi;
   od;
   if c=t then Add(out,Product(t,i->F.(AbsInt(i))^SignInt(i))); fi;
  fi; od; od; return out; end;;
for L in LL do
 W:=words(L);; G:=F/List(W,w->w^5);;
 Q:=PQuotient(G,5,CL,400);;
 Print("L=",L," roots ",Length(W)," factors ",Length(ExponentsOfPcElement(FamilyPcgs(Image(EpimorphismQuotientSystem(Q))),One(Image(EpimorphismQuotientSystem(Q))))),"\n");
 h:=EpimorphismQuotientSystem(Q);; a:=G.1^h;; b:=G.2^h;; c:=a;;
 for n in [1..8] do c:=c^-1*b^-1*c*b; Print(" e",n," trivial ",IsOne(c),"\n"); od;
od;
QUIT;
