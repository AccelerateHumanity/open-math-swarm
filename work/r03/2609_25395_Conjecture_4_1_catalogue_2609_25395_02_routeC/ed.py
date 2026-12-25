p='template.lean'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)>=1,a; s=s.replace(a,b)
r("theorem m_cases' : ∀ i j : Fin 8, i = j ∨ CoxeterMatrix.E₈ i j = 2 ∨ CoxeterMatrix.E₈ i j = 3 := by","/-- Entries of the Coxeter matrix, as natural numbers. -/\ndef mE (i j : Fin 8) : ℕ := CoxeterMatrix.E₈ i j\n\ntheorem m_cases' : ∀ i j : Fin 8, i = j ∨ mE i j = 2 ∨ mE i j = 3 := by")
r("¬ CoxeterMatrix.E₈ i j = 2 ∨","¬ mE i j = 2 ∨"); r("¬ CoxeterMatrix.E₈ i j = 3 ∨","¬ mE i j = 3 ∨")
r("← mul_assoc, ← mul_assoc, ← mul_assoc, mul_ss]","← mul_assoc, ← mul_assoc, ← mul_assoc, mul_ss cs w2 j]")
r("    ext i : 1\n    simp [Matrix.map_one]","    refine LinearMap.ext fun x => ?_\n    simp [Matrix.map_one]")
r("    revert i j; decide +kernel\n","    have : ∀ i j : Fin 8, mE i j = 1 ∨ mE i j = 2 ∨ mE i j = 3 := by decide +kernel\n    exact this i j\n")
r("simp [hc, Finsupp.single_apply, Ne.symm hc]","simp [hc]")
open(p,'w').write(s)
