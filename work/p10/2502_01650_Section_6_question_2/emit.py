from search import *
ax="xyz"
def L(l): return ".center" if l==0 else (".face "+("true" if l>0 else "false") if abs(l)==9 else f".slice {'true' if l>0 else 'false'} {abs(l)-1}")
lt=lambda k:f"(.{ax[k[0]]}, {L(k[1])})"
pt=lambda c:"⟨"+", ".join(L(v) for v in c)+"⟩"
def wl(ws): return "["+",\n  ".join("["+", ".join(map(lt,w))+"]" for w in ws)+"]"
cells,ix,T=mk(1,[1]); lets=list(T)
W=lambda c:T[c]
b1=comm(T[(0,1)],mul(mul(T[(1,9)],T[(0,-1)]),inv(T[(1,9)])))
h=mul(T[(1,9)],T[(2,0)])
b2=comm(mul(mul(T[(0,0)],T[(1,1)]),inv(T[(0,0)])),mul(mul(h,T[(1,1)]),inv(h)))
for name,b in(("diag",b1),("cross",b2)):
    t=cyc(b); k=kind(cells[t[0]]); print("--",name,[pt(cells[a]) for a in t], len(sup(b)))
    seen,path=words(T,lets,t,2)
    print(f"def {name}Words : List (List (Axis × Layer (Fin 1))) := "+wl([path((t[0],t[1],x)) for x in range(len(cells)) if kind(cells[x])==k and x not in t[:2]]))
    if name=="diag":
        noz=[l for l in lets if l[1]!=0]; seen,_=words(T,noz,t,2); print("-- EVEN CUBE diag triples without centre slices",len(seen))
cells,ix,T=mk(2,[1,2]); S=[k for k in T if abs(k[1]) in(1,2)]
D0=comm(T[(0,1)],T[(1,2)])
f=(0,9)
def cf(u,v): return comm(T[u],T[v])
b1=comm(cf((1,1),(0,-2)),mul(mul(T[f],D0),inv(T[f])))
b2=comm(cf((2,-1),(0,2)),mul(mul(T[f],D0),inv(T[f])))
for name,b in(("pos",b1),("neg",b2)):
    t=cyc(b); print("--",name,[pt(cells[a]) for a in t],len(sup(b)))
    orb={t[0]};st=[t[0]]
    while st:
        c=st.pop()
        for p in T.values():
            if p[c] not in orb: orb.add(p[c]);st.append(p[c])
    need=orb-set(t); cls={D0:[]};q=deque([D0]);got={}
    while need-set(got):
        r=q.popleft()
        if r[t[0]]==t[0] and r[t[1]]==t[1] and r[t[2]]!=t[2] and r[t[2]] not in got: got[r[t[2]]]=cls[r]
        for l in S:
            n=mul(mul(T[l],r),inv(T[l]))
            if n not in cls: cls[n]=cls[r]+[l];q.append(n)
    print(f"def {name}Words : List (List (Axis × Layer (Fin 2))) := "+wl(list(got.values())))
# transitivity words
reps=[(1,0,9),(2,0,9),(1,1,9),(2,2,9),(1,2,9),(2,1,9)]
ws=[]
for r in reps:
    d={ix[r]:()};q=deque([ix[r]])
    while q:
        c=q.popleft()
        for l,p in T.items():
            if p[c] not in d: d[p[c]]=d[c]+(l,);q.append(p[c])
    for w in d.values():
        if w not in ws: ws.append(w)
print(f"def reachWords : List (List (Axis × Layer (Fin 2))) := "+wl(ws))
