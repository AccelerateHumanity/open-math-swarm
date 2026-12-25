Read("ex.g");
for x in ["S4","2.A5","A4","L2(7).2","A6.2_3","M12.2","2.M12","3.A6","6.A7","S5","S6"] do t:=CharacterTable(x);if t<>fail then Ex(t,x);else Print("none ",x,"\n");fi;od;
QUIT;
