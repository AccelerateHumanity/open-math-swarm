import subprocess,re
exec(open('verify62.py').read())
par=dep=0
for s in range(63):
    H=G.copy()
    if s<62:H.remove_node(s)
    r=1 if s==0 else 0
    d={r:0};q=[r]
    for v in q:
        for w in H[v]:
            if w not in d: d[w]=d[v]+1;q.append(w);par|=v<<(6*(62*s+w))
    assert len(d)==H.order() and max(d.values())<64
    for v in d: dep|=d[v]<<(6*(62*s+v))
T=open('tmpl.lean').read()
a=T.index('/-- one sweep adding'); b=T.index('theorem conn (S')
T=T[:a]+'''/-- parent of `v` in a breadth-first tree of the graph with vertex `s` deleted
(`s = 62` stands for "no vertex deleted"), six bits per entry -/
def parT : ℕ := @P@

/-- depth of `v` in that tree -/
def depT : ℕ := @Q@

def par (s v : ℕ) : ℕ := (parT >>> (6 * (62 * s + v))) % 64
def dep (s v : ℕ) : ℕ := (depT >>> (6 * (62 * s + v))) % 64

theorem conn_check : ∀ s : Fin 63, ∀ v : Fin 62, (v : ℕ) = s ∨
    (v : ℕ) = (bif (s : ℕ) == 0 then 1 else 0) ∨
    (Nat.blt (par s v) 62 && (par s v != s) && adjB v (par s v) &&
      Nat.blt (dep s (par s v)) (dep s v)) = true := by
  decide +kernel

'''+T[b:]
a=T.index('  have g0 : Good'); b=T.index('  haveI : Nonempty ↥')
T=T[:a]+'''  have key : ∀ n : ℕ, ∀ a : ↥(Sᶜ), dep s a.1.down < n →
      (G.induce Sᶜ).Reachable ⟨_, hrS⟩ a := by
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a hn
      rcases conn_check s a.1.down with h | h | h
      · exact absurd ((hs _).2 h) a.2
      · rw [← hr] at h
        have : a = ⟨_, hrS⟩ := Subtype.ext (ULift.down_injective (Fin.val_injective h))
        rw [this]
      · simp only [Bool.and_eq_true, bne_iff_ne, Nat.blt_eq] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        have hbS : (⟨⟨par s a.1.down, h1⟩⟩ : W.{u}) ∈ Sᶜ := fun hm => h2 ((hs _).1 hm)
        have hr5 := ih ⟨_, hbS⟩ (by show dep s (par s a.1.down) < n; omega)
        refine hr5.trans (Adj.reachable ?_)
        have h6 : G.Adj a.1 (⟨⟨par s a.1.down, h1⟩⟩ : W.{u}) := h3
        exact h6.symm
'''+T[b:].replace('(key a).symm.trans (key b)','(key _ a (Nat.lt_succ_self _)).symm.trans (key _ b (Nat.lt_succ_self _))')
T=T.replace('open SimpleGraph\n','open SimpleGraph\n\nuniverse u\n',1).replace('/-! ### 2-connectedness -/','/- 2-connectedness -/').replace('/-! ### the path -/','/- the path -/')
T=T.replace('@N@',hex(N)).replace('@D@',hex(D)).replace('@P@',hex(par)).replace('@Q@',hex(dep))
open('/home/user/open-math-swarm/work/q01/lean/Arxiv_2402_04572_ThomassenChord/Zhan.lean','w').write(T)
