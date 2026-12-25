import Mathlib
open scoped InnerProductSpace

-- the definitions under review, copied from solution.lean
def ellOneSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : HilbertBasis ℕ ℂ H) : Set H :=
  {x | Summable fun n => ‖⟪x, E n⟫_ℂ‖}
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∃ E R : HilbertBasis ℕ ℂ H, ellOneSpace E ∩ ellOneSpace R = {0}

section
variable {H : Type*} [NormedAddCommGroup H] [I : InnerProductSpace ℂ H]

-- the instance found is definitionally the inner product of H
example (x y : H) : ⟪x, y⟫_ℂ = I.toInner.inner x y := rfl

theorem mem_iff (E : HilbertBasis ℕ ℂ H) (x : H) :
    x ∈ ellOneSpace E ↔ Summable fun n => ‖I.toInner.inner x (E n)‖ := Iff.rfl

-- same set as in Definition 2.1(c): the extended-real l1-norm is finite
theorem mem_iff_tsum (E : HilbertBasis ℕ ℂ H) (x : H) :
    x ∈ ellOneSpace E ↔ ∑' n, ENNReal.ofReal ‖I.toInner.inner x (E n)‖ < ⊤ := by
  rw [mem_iff]
  constructor
  · intro h; exact h.tsum_ofReal_lt_top
  · intro h
    have := ENNReal.summable_toReal h.ne
    exact this.congr fun n => by rw [ENNReal.toReal_ofReal (norm_nonneg _)]

-- HilbertBasis = orthonormal sequence with dense span
example (E : HilbertBasis ℕ ℂ H) : Orthonormal ℂ E ∧
    (Submodule.span ℂ (Set.range E)).topologicalClosure = ⊤ := ⟨E.orthonormal, E.dense_span⟩
end

-- "no subset of H other than {0} is l1-bounded for both" (nonempty subsets)
theorem remark_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E R : HilbertBasis ℕ ℂ H) : ellOneSpace E ∩ ellOneSpace R = {0} ↔
    ∀ M : Set H, M.Nonempty →
      (⨆ x ∈ M, ∑' n, ENNReal.ofReal ‖(inner ℂ x (E n) : ℂ)‖) < ⊤ →
      (⨆ x ∈ M, ∑' n, ENNReal.ofReal ‖(inner ℂ x (R n) : ℂ)‖) < ⊤ → M = {0} := by
  constructor
  · intro h M hM h1 h2
    refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hM, fun x hx => ?_⟩
    have : x ∈ ellOneSpace E ∩ ellOneSpace R :=
      ⟨(mem_iff_tsum E x).mpr ((le_iSup₂ (f := fun x (_ : x ∈ M) =>
          ∑' n, ENNReal.ofReal ‖(inner ℂ x (E n) : ℂ)‖) x hx).trans_lt h1),
       (mem_iff_tsum R x).mpr ((le_iSup₂ (f := fun x (_ : x ∈ M) =>
          ∑' n, ENNReal.ofReal ‖(inner ℂ x (R n) : ℂ)‖) x hx).trans_lt h2)⟩
    rw [h] at this; exact this
  · intro h
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨by constructor <;> simp [ellOneSpace, summable_zero], ?_⟩
    rintro x ⟨h1, h2⟩
    have := h {x} ⟨x, rfl⟩ (by rw [iSup_singleton]; exact (mem_iff_tsum E x).mp h1)
      (by rw [iSup_singleton]; exact (mem_iff_tsum R x).mp h2)
    exact Set.singleton_injective this

-- non-vacuous: l2(N) satisfies the hypotheses
example : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro h
  have b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) := default
  exact absurd (b.orthonormal.linearIndependent.finite) (not_finite_iff_infinite.mpr inferInstance)
example : CompleteSpace (lp (fun _ : ℕ => ℂ) 2) := inferInstance
#print axioms remark_form
