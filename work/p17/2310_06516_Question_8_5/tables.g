# exact order statistics from the GAP character table library
LoadPackage("ctbllib");
stat:=function(s) local t,o,c; t:=CharacterTable(s); o:=OrdersClassRepresentatives(t); c:=SizesConjugacyClasses(t);
 return rec(size:=Size(t), l:=List(Set(o),m->[m,Sum(Filtered([1..Length(o)],i->o[i]=m),i->c[i])])); end;
for p in [["A8","L3(4)"],["S6(3)","O7(3)"],["S6(5)","O7(5)"],["S8(3)","O9(3)"]] do
 a:=stat(p[1]); b:=stat(p[2]);
 Print("\n",p," same size: ",a.size=b.size," size ",a.size,"\n");
 Print("max orders ",Maximum(List(a.l,x->x[1]))," ",Maximum(List(b.l,x->x[1])),"\n");
 cum:=function(r,m) return Sum(Filtered(r.l,x->x[1]<=m),x->x[2]); end;
 Print("  m: #{o<=m} first, second, sign of difference\n");
 for m in Set(Concatenation(List(a.l,x->x[1]),List(b.l,x->x[1]))) do
  Print("  ",m,": ",cum(a,m)," ",cum(b,m)," ",SignInt(cum(a,m)-cum(b,m)),"\n"); od;
od;
