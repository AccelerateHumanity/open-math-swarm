# iterate G -> Aut G inside 2-groups; report |Aut G| = |G| at orders above 512
Read("lib.g");
LIM:=2^13;; CNT:=NewDictionary([1,1],true);; best:=0;; big:=0;; seen:=[];;
Go:=function(n,i) local G,A,k,m; G:=SmallGroup(n,i);
  for k in [1..7] do A:=AutomorphismGroupPGroup(G); m:=A.size;
    if Length(Set(Factors(m)))>1 or m>LIM then return; fi;
    if Size(G)>512 then big:=big+1; if m=Size(G) then
       Print("EQ ",n," ",i," step ",k," size ",m," ",Inv(G)=Inv(PcGroupAutPGroup(A)),"\n"); fi; fi;
    G:=PcGroupAutPGroup(A); G:=Image(IsomorphismPcGroup(G)); od; end;;
for n in [8,16,32,64,128] do for i in [1..NumberSmallGroups(n)-1] do Go(n,i); od; Print("tower done ",n," big ",big,"\n"); od;
