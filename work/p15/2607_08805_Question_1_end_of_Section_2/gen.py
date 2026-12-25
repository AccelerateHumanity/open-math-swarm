import json
C=json.load(open('cert.json'));S=json.load(open('small.json'))
pt=lambda v:f"({v[0]}, {v[1]})"
pl=lambda L:"["+", ".join(map(pt,L))+"]"
p0=lambda L:"["+", ".join(f"({k}, 0)" for k in L)+"]"
out=[]
ent=[f"  ({pt(v)}, {pl(g[0])}, {pl(g[1])}, {pl(g[2])})" for v,g in C['cert']]
g=C['g0']; ent.append(f"  ((0, 0), {pl(g[0])}, {pl(g[1])}, {pl(g[2])})")
out.append("/-- The certificate for `n > 28`: a list of relations `v` with an exchange `(S, R, T)` that works\nin the quotient of the lattice by `v`. The last entry (relation `0`) is the generic exchange. -/\ndef cert : List (Pt × List Pt × List Pt × List Pt) := [\n"+",\n".join(ent)+"]")
out.append("/-- For small `n`: entries `(p, q, X, Y)` with `X` a dominating independent set and `Y` a larger\nindependent set, for the set `{0, p, q}` in `ZMod n`. -/\ndef small : ℕ → List (ℤ × ℤ × List Pt × List Pt)")
for n in S:
    out.append(f"  | {n} => [\n"+",\n".join(f"    ({p}, {q}, {p0(X)}, {p0(Y)})" for p,q,X,Y in S[n])+"]")
out.append("  | _ => []")
s=open('template.lean').read().replace("--DATA--","\n".join(out))
open('solution.lean','w').write(s)
