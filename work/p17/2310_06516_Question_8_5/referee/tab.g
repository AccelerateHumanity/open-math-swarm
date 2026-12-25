LoadPackage("ctbllib");;
stat:=function(n) local t,o,c,s,m; t:=CharacterTable(n); if t=fail then return fail; fi;
 o:=OrdersClassRepresentatives(t); c:=SizesConjugacyClasses(t); s:=Set(o);
 return [Size(t),List(s,m->[m,Sum(Filtered([1..Length(o)],i->o[i]<=m),i->c[i])])]; end;;
N:=function(L,m) local r,x; r:=0; for x in L do if x[1]<=m then r:=x[2]; fi; od; return r; end;;
for p in [["S6(3)","O7(3)"],["S6(5)","O7(5)"],["S8(3)","O9(3)"]] do
 a:=stat(p[1]);; b:=stat(p[2]);; Print(p," sizes equal ",a[1]=b[1]," max ",a[2][Length(a[2])][1]," ",b[2][Length(b[2])][1],"\n");
 for m in Union(List(a[2],x->x[1]),List(b[2],x->x[1])) do if N(a[2],m)>N(b[2],m) then Print(m,"+ "); elif N(a[2],m)<N(b[2],m) then Print(m,"- "); else Print(m,"= "); fi; od;
 Print("\nN(2): ",N(a[2],2)," ",N(b[2],2),"\n"); od;
QUIT;
