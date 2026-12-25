from gen import *
import sys
best={8:['o8.txt'],9:['o9.txt'],10:['p10.txt'],11:['p11.txt']}
L=lambda x:'['+', '.join(map(str,x))+']'
out=""; tail=""
for n in [8,9,10,11]:
    if len(sys.argv)>1 and str(n) not in sys.argv[1:]: continue
    fn=min(best[n],key=lambda f:load(f)['cost'])
    _,offs,blk,cost=data(fn); print(n,fn,cost,file=sys.stderr)
    b=load(fn)
    out+=f"\n/-! #### `n = {n}`: `G` has the edges {', '.join(f'{u}-{v}' for u,v in b['E'])} -/\n\n"
    out+=f"/-- backward offsets of the edges of `G` for `n = {n}` -/\ndef E{n} : List (List ℕ) := [{', '.join(L(o) for o in offs)}]\n"
    for k in range(1,n+1):
        ps,rows,de,A=blk[k]
        out+=f"\n/-- certificate for `n = {n}`, partitions of length `{k}` -/\ndef B{n}_{k} : List Row :=\n  ["
        out+=",\n   ".join(f"⟨{L(ps[i])}, {rows[i][0]},\n    {L(rows[i][1])}, {L([A[j][i] for j in range(len(ps))])}⟩" for i in range(len(ps)))+"]\n"
    out+=f"\n/-- the table of the graphs `H_λ` for `n = {n}` -/\ndef T{n} : List Row := "+" ++ ".join(f"B{n}_{k}" for k in range(1,n+1))+"\n"
    out+=f"\ntheorem good{n} : Good {n} E{n} where\n"+"".join(f"  {f} := by decide +kernel\n" for f in "len le wf nodup part".split())
    for k in range(1,n+1):
        ps,rows,de,A=blk[k]; cs=[sum(16**x for x in p) for p in ps]
        out+=f"\ntheorem block{n}_{k} : Block {n} E{n} T{n} {k} {L(range(k))}\n    {L(cs)} B{n}_{k} {de} where\n"+"".join(f"  {f} := by decide +kernel\n" for f in "kn hws hcs list tab sym cnt dlen inv del".split())
    out+=f"\ntheorem span{n} : Submodule.span ℚ (Set.range fun lam : Nat.Partition {n} =>\n    hcsf (gr {n} E{n}) (fam T{n} lam)) = Lam {n} := by\n  refine span_of_cert good{n} ?_ (by norm_num)\n  intro k h1 h2\n  interval_cases k\n"+"".join(f"  · exact ⟨_, _, _, _, block{n}_{k}⟩\n" for k in range(1,n+1))
out+="""
/-- The answer to Question 4.3.6 is yes. In the families used here `H_λ` has `ℓ(λ)` vertices. -/
theorem solution : Statement := by
  intro n h1 h2
  interval_cases n
"""+"".join(f"  · exact ⟨gr {n} E{n}, fun lam => lam.parts.card, fam T{n}, span{n}⟩\n" for n in [8,9,10,11])
s=open('a2.lean').read()
i=s.rindex('\nend Swarm'); s=s[:i]
if len(sys.argv)>1: out=out[:out.index("\n/-- The answer to")]
open('full.lean','w').write(s+out+'\nend Swarm\n')
