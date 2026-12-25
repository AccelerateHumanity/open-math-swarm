Read("dstar.g");
# bad edges H~K with HKV=G for every minimal normal V
PS:=function(G,H,K,V) local L; L:=ClosureGroup(K,V); return Size(H)*Size(L)=Size(G)*Size(Intersection(H,L)); end;
Red:=function(lo,hi) local n,i,G,r,cnt,b,j,k,l,mn,o,t,cc;
 cnt:=0;
 for n in [lo..hi] do if IsPrimePowerInt(n) or n=192 then continue; fi;
  for i in [1..NrSmallGroups(n)] do G:=SmallGroup(n,i); if IsNilpotentGroup(G) then continue; fi;
   r:=Analyse(G); cnt:=cnt+1; if r[1]<>1 then Print("DISCONNECTED ",[n,i],"\n"); fi;
   if r[2]=0 then continue; fi; mn:=MinimalNormalSubgroups(G); t:=0;
   for j in r[6] do for k in r[4][j] do if k in r[6] and k>=j and ForAll(mn,V->PS(G,r[3][j],r[3][k],V)) then 
     t:=t+1; if t=1 then Print("RED ",[n,i]," ",StructureDescription(G)," ",List([r[3][j],r[3][k]],StructureDescription)," mn ",List(mn,Size),"\n"); fi; fi; od; od;
  od; if n mod 24=0 then Print("done ",n," ",cnt,"\n"); fi; od; end;
