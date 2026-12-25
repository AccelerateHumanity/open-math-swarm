mk:=function(m)
 local T,F,g,idx,r,i,j,q,a,b,c,d;
 T:=Combinations([1..m],2); F:=FreeGroup(Length(T)); g:=GeneratorsOfGroup(F);
 idx:=function(a,b) return g[Position(T,Set([a,b]))]; end; r:=[];
 for i in g do Add(r,i^2); od;
 for i in [1..Length(T)] do for j in [i+1..Length(T)] do if Intersection(T[i],T[j])=[] then Add(r,Comm(g[i],g[j])); fi; od; od;
 for q in Combinations([1..m],4) do a:=q[1];b:=q[2];c:=q[3];d:=q[4];
  Add(r,idx(a,b)*idx(c,d)*idx(a,c)*idx(b,d)*idx(a,d)*idx(b,c)); od;
 return [F/r,T];
end;
for m in [5,6] do u:=mk(m); G:=u[1]; g:=GeneratorsOfGroup(G);
 H:=Subgroup(G,Filtered(g,x->u[2][Position(g,x)][1]>1));
 Print(m," abelian inv ",AbelianInvariants(G),"\n");
 x:=CosetTableFromGensAndRels(FreeGeneratorsOfFpGroup(G),RelatorsOfFpGroup(G),List(GeneratorsOfGroup(H),UnderlyingElement):max:=2000000,silent:=true);
 if x=fail then Print("fail\n"); else Print("index ",Length(x[1]),"\n"); fi;
od;
G:=mk(6)[1]; Print("order U6 ",Size(G:max:=4000000),"\n");
