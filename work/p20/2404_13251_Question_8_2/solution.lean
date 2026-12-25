import Mathlib

namespace Swarm

/-- An element `a` of a ring `R` has (right) stable range one, `sr_R(a) = 1`: for every `t ∈ R`
with `aR + tR = R` there is `b ∈ R` such that `a + t b` is a unit of `R`. Here `aR + tR = R`
is expressed by `1 ∈ aR + tR`, i.e. `a x + t y = 1` for some `x, y ∈ R`. -/
def HasStableRangeOne {R : Type*} [Ring R] (a : R) : Prop :=
  ∀ t : R, (∃ x y : R, a * x + t * y = 1) → ∃ b : R, IsUnit (a + t * b)

/-- A two-sided ideal `P` of a (not necessarily commutative) ring `R` is prime if `P ≠ R` and,
for all `a, b ∈ R`, `aRb ⊆ P` implies `a ∈ P` or `b ∈ P`. -/
def IsPrimeIdeal {R : Type*} [Ring R] (P : TwoSidedIdeal R) : Prop :=
  P ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P

/-- Khurana and Lam, "Ring Elements of Stable Range One" (arXiv:2404.13251), Question 8.2,
stated as an assertion: if `R` is a ring (associative, with `1`) and `a ∈ R` is such that the image
`a + P` has stable range one in `R/P` for every prime ideal `P` of `R`, then `a` has stable range
one in `R`. (`P.ringCon.Quotient` is the factor ring `R/P`.) -/
def Statement : Prop :=
  ∀ (R : Type) [Ring R] (a : R),
    (∀ P : TwoSidedIdeal R, IsPrimeIdeal P →
      HasStableRangeOne (R := P.ringCon.Quotient) (a : P.ringCon.Quotient)) →
    HasStableRangeOne a

/-- In a commutative ring where for every `f` one of `f`, `1 - f` is a unit (as in a local ring),
every element has stable range one. -/
lemma stableRangeOne_of_local {S : Type*} [Ring S] (hc : ∀ x y : S, x * y = y * x)
    (h : ∀ f : S, IsUnit f ∨ IsUnit (1 - f)) (a : S) : HasStableRangeOne a := by
  rintro t ⟨x, y, hxy⟩
  rcases h (a * x) with hu | hu
  · refine ⟨0, ?_⟩
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 : a * (x * v) = 1 := by rw [← mul_assoc]; exact hv
    rw [mul_zero, add_zero]
    exact ⟨⟨a, x * v, h1, by rw [hc]; exact h1⟩, rfl⟩
  · have e : 1 - a * x = t * y := by rw [← hxy]; abel
    rw [e] at hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine ⟨y * v * (1 - a), ?_⟩
    have : a + t * (y * v * (1 - a)) = 1 := by
      rw [← mul_assoc, ← mul_assoc, hv, one_mul]; abel
    rw [this]; exact isUnit_one

/-- The function `max f (1/3)`, a unit of `C(X, ℝ)`. -/
noncomputable def bump {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => max (f x) (1 / 3), by fun_prop⟩

lemma isUnit_bump {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : IsUnit (bump f) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro x
  have : (1 / 3 : ℝ) ≤ max (f x) (1 / 3) := le_max_right _ _
  change max (f x) (1 / 3) ≠ 0
  intro h0
  linarith

lemma bump_mul {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) :
    (bump f - f) * (bump (1 - f) - (1 - f)) = 0 := by
  ext x
  change (max (f x) (1 / 3) - f x) * (max (1 - f x) (1 / 3) - (1 - f x)) = 0
  rcases le_total (1 / 3) (f x) with h | h
  · rw [max_eq_left h]; ring
  · rw [max_eq_left (show (1 / 3 : ℝ) ≤ 1 - f x by linarith)]; ring

/-- Modulo a prime ideal of `C(X, ℝ)`, one of `f`, `1 - f` is a unit. -/
lemma quotient_local {X : Type*} [TopologicalSpace X] (P : TwoSidedIdeal C(X, ℝ))
    (hP : IsPrimeIdeal P) (f : P.ringCon.Quotient) : IsUnit f ∨ IsUnit (1 - f) := by
  obtain ⟨f, rfl⟩ := P.ringCon.mk'_surjective f
  have key : ∀ g : C(X, ℝ), bump g - g ∈ P → IsUnit (P.ringCon.mk' g) := by
    intro g hg
    have e : P.ringCon.mk' (bump g) = P.ringCon.mk' g :=
      (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 hg)
    rw [← e]
    exact (isUnit_bump g).map _
  have h := hP.2 (bump f - f) (bump (1 - f) - (1 - f)) (fun r => by
    rw [mul_right_comm, bump_mul, zero_mul]; exact P.zero_mem)
  rcases h with h | h
  · exact Or.inl (key f h)
  · right
    have := key _ h
    rwa [map_sub, map_one] at this

/-- `cos (π x)` on `[0,1]`. -/
noncomputable def c : C(unitInterval, ℝ) := ⟨fun x => Real.cos (Real.pi * x), by fun_prop⟩

/-- `sin (π x)` on `[0,1]`. -/
noncomputable def s : C(unitInterval, ℝ) := ⟨fun x => Real.sin (Real.pi * x), by fun_prop⟩

lemma not_stableRangeOne_c : ¬ HasStableRangeOne c := by
  intro h
  obtain ⟨b, hb⟩ := h s ⟨c, s, by
    ext x
    change Real.cos (Real.pi * x) * Real.cos (Real.pi * x)
      + Real.sin (Real.pi * x) * Real.sin (Real.pi * x) = 1
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]⟩
  rw [ContinuousMap.isUnit_iff_forall_ne_zero] at hb
  have h0 : (c + s * b) 0 = 1 := by
    change Real.cos (Real.pi * ((0 : unitInterval) : ℝ))
      + Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) * b 0 = 1
    simp
  have h1 : (c + s * b) 1 = -1 := by
    change Real.cos (Real.pi * ((1 : unitInterval) : ℝ))
      + Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) * b 1 = -1
    simp
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (c + s * b).continuous
    (c := (0 : ℝ)) ⟨1, by rw [h1]; norm_num⟩ ⟨0, by rw [h0]; norm_num⟩
  exact hb x hx

/-- The answer to Question 8.2 is negative, already for the commutative ring `C([0,1], ℝ)`. -/
theorem solution : ¬ Statement := by
  intro H
  refine not_stableRangeOne_c (H C(unitInterval, ℝ) c fun P hP => ?_)
  refine stableRangeOne_of_local ?_ (quotient_local P hP) _
  intro x y
  obtain ⟨x, rfl⟩ := P.ringCon.mk'_surjective x
  obtain ⟨y, rfl⟩ := P.ringCon.mk'_surjective y
  rw [← map_mul, ← map_mul, mul_comm]

end Swarm
