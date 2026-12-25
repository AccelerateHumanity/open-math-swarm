import itertools as I,pickle
c=pickle.load(open('/root/lab/tmp/cert.pkl','rb'));W,g,w,C=c['W'],c['g'],c['w'],c['C'];K=len(g)
T=list(I.combinations(range(5),3));ix={t:a for a,t in enumerate(T)}
bs=' '.join(f'b{a}' for a in range(10)); b=lambda *t:f"b{ix[tuple(sorted(t))]}"
taus=[t+tuple(x for x in range(5) if x not in t) for t in T]
o=[]
o.append(f"""/-- A Boolean as an integer. -/
def bi (b : Bool) : ℤ := cond b 1 0
/-- A function of the number of true values among three Booleans. -/
def tv (a b c d : ℤ) (p q r : Bool) : ℤ :=
  cond p (cond q (cond r d c) (cond r c b)) (cond q (cond r c b) (cond r b a))
/-- `(p - q) (a + b r)`. -/
def sd (a b : ℤ) (p q r : Bool) : ℤ := (bi p - bi q) * (a + b * bi r)
/-- The functions whose squares enter the certificate. -/
def gs : Fin {K} → Bool → Bool → Bool → Bool → ℤ := ![
  {(','+chr(10)+'  ').join(g)}]
/-- The weights of the squares. -/
def ws : Fin {K} → ℕ := ![{', '.join(map(str,w))}]
/-- The weighted sum of products. -/
def th (s p q r p' q' r' : Bool) : ℤ := {' + '.join(f"{w[k]} * (({g[k]}) s p q r * ({g[k]}) s p' q' r')" for k in range(K))}
lemma th_eq (s p q r p' q' r' : Bool) :
    th s p q r p' q' r' = ∑ k, (ws k : ℤ) * (gs k s p q r * gs k s p' q' r') := by
  revert s p q r p' q' r'; decide +kernel
""")
def th(t):
    x,y,z,u,v=t; return f"th {b(x,y,z)} {b(x,y,u)} {b(x,z,u)} {b(y,z,u)} {b(x,y,v)} {b(x,z,v)} {b(y,z,v)}"
k4=' → '.join(f"({' && '.join(b(*t) for t in I.combinations(q,3))}) = false" for q in I.combinations(range(5),4))
D=int(10*C*W)
o.append(f"""/-- The finite check: the certificate inequality for all 3-graphs on five vertices without `K₄`. -/
lemma cert : ∀ {bs} : Bool, {k4} →
    {(' + ').join(th(t) for t in taus)}
      ≤ {W} * ({' + '.join(f'bi (!b{a})' for a in range(10))}) - {D} := by
  decide +kernel
""")
open('cert.lean','w').write('\n'.join(o)); 
