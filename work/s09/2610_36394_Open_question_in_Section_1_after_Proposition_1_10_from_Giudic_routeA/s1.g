Read("core.g");
for n in [6..700] do if not n in [512,256,384,576,640] and not IsPrimePowerInt(n) then
 for i in [1..NumberSmallGroups(n)] do G:=SmallGroup(n,i);
  if Size(Center(G))=1 then
   search(Image(IsomorphismPermGroup(G)),[n,i]); fi; od; fi; od;
