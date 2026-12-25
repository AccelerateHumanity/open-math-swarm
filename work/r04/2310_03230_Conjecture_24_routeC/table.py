import io,contextlib
import gauge as g
F={g.v0:g.E};st=[g.v0]
while st:
    v=st.pop()
    for d in g.nb(v):
        w=(v[0]+d[0],v[1]+d[1])
        if max(map(abs,w))>9: continue
        if w not in F:
            F[w]=g.mm(g.mm(g.D[d],F[v]),g.inv(g.U[g.c(v,d)])); st.append(w)
T={}
for v,f in F.items():
    k=((v[0]-v[1])%6,v[0]%3)
    assert k not in T or g.same(T[k],f); T.setdefault(k,f)
z=lambda a:"⟨%d, %d, %d, %d⟩"%a
m=lambda A:"⟨"+", ".join(map(z,A))+"⟩"
print("  ![" + ",\n    ".join("!["+",\n      ".join(m(T.get((k,a),g.E)) for a in range(3))+"]" for k in range(6))+"]")
print({k:m(v) for k,v in g.U.items()})
