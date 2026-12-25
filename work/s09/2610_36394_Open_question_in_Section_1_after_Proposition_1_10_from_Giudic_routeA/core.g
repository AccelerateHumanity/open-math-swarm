LoadPackage("grape");
# Aut of bipartite reduced graph on G/H, G/K ; G perm group
val:=function(n,p) local v; v:=0; while n mod p=0 do n:=n/p; v:=v+1; od; return v; end;
# G transitive on parts; stabilisers H,K : does every prime-order element meet the condition?
okcond:=function(G,cls,H,K)
  local c,p,a,b,inH,inK;
  for c in cls do
    p:=c[2]; a:=val(Size(H),p); b:=val(Size(K),p);
    if a=0 or b=0 then return false; fi;
  od;
  for c in cls do
    p:=c[2]; a:=val(Size(H),p); b:=val(Size(K),p);
    if a<b then if not c[1] in H.f then return false; fi;
    elif b<a then if not c[1] in K.f then return false; fi;
    else if not (c[1] in H.f or c[1] in K.f) then return false; fi; fi;
  od;
  return true;
end;
primecls:=function(G) return Filtered(ConjugacyClasses(G),c->IsPrimeInt(Order(Representative(c)))); end;
# fusion: set of indices of prime classes meeting H
fus:=function(cls,H)
  local s,x,i,c;
  s:=[];
  for c in ConjugacyClasses(H) do x:=Representative(c);
    if IsPrimeInt(Order(x)) then
      for i in [1..Length(cls)] do if not i in s and Order(x)=Order(Representative(cls[i])) and x in cls[i] then AddSet(s,i); fi; od;
    fi; od;
  return s;
end;
pairok:=function(ords,h,fh,k,fk)
  local i,p,a,b;
  for i in [1..Length(ords)] do p:=ords[i]; a:=val(h,p); b:=val(k,p);
    if a<b then if not i in fh then return false; fi;
    elif b<a then if not i in fk then return false; fi;
    elif not (i in fh or i in fk) then return false; fi;
  od; return true;
end;
# full check of a graph: Aut group A of reduced bipartite graph acts on parts U,W
testaut:=function(A,nU,nW)
  local AU,u,w,H,K,cls,ords,U,W,sw;
  U:=[1..nU]; W:=[nU+1..nU+nW];
  AU:=Stabilizer(A,U,OnSets);
  H:=Stabilizer(AU,1); K:=Stabilizer(AU,nU+1);
  cls:=primecls(AU); ords:=List(cls,c->Order(Representative(c)));
  return pairok(ords,Size(H),fus(cls,H),Size(K),fus(cls,K));
end;
search:=function(G,name)
  local cls,ords,subs,S,i,j,H,K,dc,g,act,A,B,gens,perms,Gp,gam,aut,x,nU,nW,sw,tw,found,p,cnt;
  if Size(Center(G))>1 then return; fi;
  cls:=primecls(G); ords:=List(cls,c->Order(Representative(c)));
  subs:=[];
  for x in ConjugacyClassesSubgroups(G) do
    H:=Representative(x);
    if Size(H)<Size(G) and ForAll(Set(ords),p->Size(H) mod p=0) and Size(Core(G,H))=1 then Add(subs,[H,fus(cls,H)]); fi;
  od;
  cnt:=0;
  for i in [1..Length(subs)] do for j in [i..Length(subs)] do
    H:=subs[i][1]; K:=subs[j][1];
    if pairok(ords,Size(H),subs[i][2],Size(K),subs[j][2]) then
      for dc in DoubleCosetRepsAndSizes(G,H,K) do
        g:=dc[1];
        if Size(ClosureGroup(H,K^(g^-1)))=Size(G) then
          cnt:=cnt+1;
          nU:=Index(G,H); nW:=Index(G,K);
          A:=RightTransversal(G,H); B:=RightTransversal(G,K);
          Gp:=Group(List(GeneratorsOfGroup(G),x->PermList(Concatenation(List([1..nU],t->PositionCanonical(A,A[t]*x)),List([1..nW],t->nU+PositionCanonical(B,B[t]*x))))));
          # H g K : U-point H ~ W-point K g^-1 ... (H x ~ K g^-1 x)
          gam:=EdgeOrbitsGraph(Gp,[[PositionCanonical(A,One(G)),nU+PositionCanonical(B,g^-1)],[nU+PositionCanonical(B,g^-1),PositionCanonical(A,One(G))]],nU+nW);
          aut:=AutomorphismGroup(gam);
          # twin-free?
          tw:=Length(Set(List([1..nU+nW],v->Adjacency(gam,v))))<nU+nW;
          sw:=IsTransitive(aut,[1..nU+nW]);
          if not tw and testaut(aut,nU,nW) then
             if not (sw) then
               Print("FOUND ",name," |G|=",Size(G)," |H|,|K|=",Size(H)," ",Size(K)," parts ",nU," ",nW," deg ",Length(Adjacency(gam,1))," ",Length(Adjacency(gam,nU+1))," |Aut|=",Size(aut)," G=",StructureDescription(G)," H=",StructureDescription(H)," K=",StructureDescription(K)," edge ",g,"\n");
             else Print("VT-bip ",name," ",nU," aut ",Size(aut),"\n"); fi;
          fi;
        fi;
      od;
    fi;
  od; od;
  if cnt>0 then Print("done ",name," ",Size(G)," graphs ",cnt,"\n"); fi;
end;
