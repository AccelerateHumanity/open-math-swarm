Read("export.g");
for x in ["S4","2.A5","A4","L2(7).2","A6.2_3","M12.2","2.M12","3.A6","6.A7","2^3:7:3"] do t:=CharacterTable(x); if t<>fail then Exp1(t,x);fi;od;
Exp1(CharacterTable(SL(2,3)),"SL23");Exp1(CharacterTable(ExtraspecialGroup(27,3)),"3^3");QUIT;
