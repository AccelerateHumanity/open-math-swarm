p='template.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)>=1,a; s=s.replace(a,b)
r('''theorem m_cases : ∀ i j : Fin 8, i ≠ j → CoxeterMatrix.E₈ i j = 2 ∨ CoxeterMatrix.E₈ i j = 3 := by
  decide +kernel
theorem m_two : ∀ i j : Fin 8, CoxeterMatrix.E₈ i j = 2 → σ j (ι i) = ι i := by decide +kernel
theorem m_three : ∀ i j : Fin 8, CoxeterMatrix.E₈ i j = 3 →
    σ i (σ j (ι i)) = ι j ∧ ∀ c, v (σ j (ι i)) c = v (ι i) c + v (ι j) c := by decide +kernel
''','''theorem m_cases' : ∀ i j : Fin 8, i = j ∨ CoxeterMatrix.E₈ i j = 2 ∨ CoxeterMatrix.E₈ i j = 3 := by
  decide +kernel
theorem m_cases (i j : Fin 8) (h : i ≠ j) :
    CoxeterMatrix.E₈ i j = 2 ∨ CoxeterMatrix.E₈ i j = 3 := (m_cases' i j).resolve_left h
theorem m_two' : ∀ i j : Fin 8, ¬ CoxeterMatrix.E₈ i j = 2 ∨ σ j (ι i) = ι i := by decide +kernel
theorem m_two (i j : Fin 8) (h : CoxeterMatrix.E₈ i j = 2) : σ j (ι i) = ι i :=
  (m_two' i j).resolve_left (not_not.2 h)
theorem m_three' : ∀ i j : Fin 8, ¬ CoxeterMatrix.E₈ i j = 3 ∨
    (σ i (σ j (ι i)) = ι j ∧ ∀ c, v (σ j (ι i)) c = v (ι i) c + v (ι j) c) := by decide +kernel
theorem m_three (i j : Fin 8) (h : CoxeterMatrix.E₈ i j = 3) :
    σ i (σ j (ι i)) = ι j ∧ ∀ c, v (σ j (ι i)) c = v (ι i) c + v (ι j) c :=
  (m_three' i j).resolve_left (not_not.2 h)

section Relations

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (c : CoxeterSystem M W)

theorem mul_ss (w : W) (i : B) : w * c.simple i * c.simple i = w := by simp

theorem comm_of_two {i j : B} (h2 : M i j = 2) :
    c.simple i * c.simple j = c.simple j * c.simple i := by
  have h := c.simple_mul_simple_pow i j
  rw [h2, pow_two] at h
  have h' := eq_inv_of_mul_eq_one_left h
  rwa [mul_inv_rev, c.inv_simple, c.inv_simple] at h'

theorem braid_of_three {i j : B} (h3 : M i j = 3) :
    c.simple j * c.simple i * c.simple j * c.simple i = c.simple i * c.simple j := by
  have h := c.simple_mul_simple_pow i j
  rw [h3, pow_succ, pow_two, mul_assoc] at h
  have h' := eq_inv_of_mul_eq_one_left h
  rw [mul_inv_rev, mul_inv_rev, c.inv_simple, c.inv_simple] at h'
  rw [h']; simp only [mul_assoc]

end Relations
''')
r('have hw : w = w1 * cs.simple j := by simp [hw1]','have hw : w = w1 * cs.simple j := (mul_ss cs w j).symm')
r('have hw1\' : w1 = w2 * cs.simple i := by simp [hw2]','have hw1\' : w1 = w2 * cs.simple i := (mul_ss cs w1 i).symm')
a=s.index("    have hcomm : cs.simple i"); b=s.index("    have e : w * cs.simple i = w1 * cs.simple i * cs.simple j")
s=s[:a]+"    have hcomm := comm_of_two cs h2\n"+s[b:]
r("      rw [hw, mul_assoc, mul_assoc, hcomm]","      rw [mul_assoc w1, hcomm, ← mul_assoc, ← hw]")
a=s.index("      have braid : cs.simple j"); b=s.index("      have a1 := cs.length_mul_le (w2")
s=s[:a]+'''      have braid := braid_of_three cs h3
      have e : w * cs.simple i = w2 * cs.simple j * (cs.simple i * cs.simple j) := by
        rw [hw, hw1', ← braid, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_ss]
'''+s[b:]
r("i rfl (by simp; omega))","i rfl (by rw [mul_ss]; omega))")
r("      simp only [CoxeterSystem.simple_mul_simple_cancel_right] at h'","      rw [mul_ss] at h'")
r('''  simp [refl, pal, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, mul_assoc]''','''  rw [refl, pal, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_reverse, mul_assoc]''')
open(p,'w').write(s)
