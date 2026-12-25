# P = F/(cubes of words in M_i), via built-in p-quotient, several word samples
t:=function(p,d,cl,n)
 local F,x,rel,i,k,w,j,e,Q,h,y,g,a,G,X,s;
 F:=FreeGroup(d); x:=GeneratorsOfGroup(F); rel:=[];
 for k in [1..n] do i:=Random(1,d); w:=One(F);
  for j in [1..Random(1,7)] do w:=w*Random(x)^Random([1,-1]); od;
  a:=ExponentSumWord(w,x[i]) mod p;
  w:=w*x[i]^(-a);
  if w<>One(F) then Add(rel,w^p); fi; od;
 X:=F/rel;
 Q:=PQuotient(X,p,cl,600); h:=EpimorphismQuotientSystem(Q);
 G:=Image(h); y:=List(GeneratorsOfGroup(X),u->Image(h,u));
 Print([p,d,cl,n]," size ",p,"^",LogInt(Size(G),p)," order of x1..xd: ",Order(Product(y)),"\n");
 # test kernels
 s:=0; for k in [1..300] do g:=One(G); i:=Random(1,d); a:=0;
  for j in [1..12] do e:=Random(1,d); g:=g*y[e]; if e=i then a:=a+1; fi; od;
  g:=g*y[i]^(-a mod p); if g^p<>One(G) then s:=s+1; fi; od;
 Print("  kernel elements with p-th power <>1: ",s,"/300\n");
 return G; end;;
G:=t(2,2,4,60);;
G:=t(3,2,5,150);;
if Size(G)<=3^7 then Print("char subs exp 3, min index ",Minimum(List(Filtered(CharacteristicSubgroups(G),K->ForAll(K,z->z^3=One(G))),K->Index(G,K))),"\n");fi;
G:=t(3,3,6,300);; 
G:=t(3,4,4,400);; 
G:=t(3,4,6,800);;
QUIT;
