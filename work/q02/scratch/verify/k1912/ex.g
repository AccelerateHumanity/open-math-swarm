SetPrintFormattingStatus("*stdout*",false);
LoadPackage("ctbllib",false);
InverseClasses:=t->PowerMap(t,-1);
Ex:=function(t,name) local irr,N,row,i;
 irr:=List(Irr(t),ValuesOfClassFunction);N:=1;
 for row in irr do for i in row do N:=Lcm(N,Conductor(i));od;od;
 Print("T ",ReplacedString(name," ","_")," ",Length(irr)," ",N," ",Size(t),"\n");
 for i in InverseClasses(t) do Print(i-1," ");od;Print("\n");
 for row in irr do for i in row do if IsInt(i) then Print(i," ");else Print(Conductor(i),":",JoinStringsWithSeparator(List(CoeffsCyc(i,Conductor(i)),String),",")," ");fi;od;Print("\n");od;end;
