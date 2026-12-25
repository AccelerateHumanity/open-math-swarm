import Mathlib

/-! DRAFT, not a submission: `core` contains `sorry`. The pen-and-paper proof is in writeup.md.
Proved here: the linear algebra of the write-up (Lemma 2: the exact identity for the change of the normals, the
symmetry of the operator `K`, the existence of `δ` with positive second-order term). -/

namespace Swarm

open scoped RealInnerProductSpace
open Finset

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The ratios `lam > 0` for which there are an affine map `a` and a homothety `h` with ratio `lam` such that
`D ⊆ a(C) ⊆ h(D)`. -/
def ratios {n : ℕ} (C D : Set (E n)) : Set ℝ :=
  {lam | 0 < lam ∧ ∃ (a : E n →ᵃ[ℝ] E n) (c : E n),
    D ⊆ a '' C ∧ a '' C ⊆ (AffineMap.homothety c lam) '' D}

/-- The Banach-Mazur distance of Definition 1 of arXiv:2611.21947. -/
noncomputable def dBM {n : ℕ} (C D : Set (E n)) : ℝ := sInf (ratios C D)

/-- Problem 8(i) of arXiv:2611.21947, answered positively: for every `n ≥ 3` there are convex bodies `K, L` in `ℝⁿ`
(compact, convex, with non-empty interior) with Banach-Mazur distance larger than `n`. -/
def Statement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ K L : ConvexBody (E n),
    (interior (K : Set (E n))).Nonempty ∧ (interior (L : Set (E n))).Nonempty ∧
      (n : ℝ) < dBM (K : Set (E n)) (L : Set (E n))

section Algebra

variable {n : ℕ}

/-- `(u, v)` is a simplex with vertices `v i` and gradients `u i` of the barycentric coordinates. -/
structure IsPair (u v : Fin (n + 1) → E n) : Prop where
  sum_u : ∑ i, u i = 0
  repr : ∀ x : E n, ∑ i, ⟪v i, x⟫ • u i = x

/-- The derivative of the normals `u` in the direction `w` of the vertices. -/
noncomputable def Kop (u w : Fin (n + 1) → E n) (i : Fin (n + 1)) : E n := -∑ j, ⟪u i, w j⟫ • u j

/-- `K` is symmetric. -/
lemma Kop_symm (u x w : Fin (n + 1) → E n) : ∑ i, ⟪x i, Kop u w i⟫ = ∑ i, ⟪Kop u x i, w i⟫ := by
  simp only [Kop, inner_neg_right, inner_neg_left, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    RCLike.conj_to_real, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (u j) (x i)]
  ring

/-- The only linear relation between the `u i` is `∑ u i = 0`. -/
lemma IsPair.relation {u v : Fin (n + 1) → E n} (h : IsPair u v) (r : Fin (n + 1) → ℝ)
    (hr : ∑ i, r i • u i = 0) : ∃ c : ℝ, ∀ i, r i = c := by
  let T : (Fin (n + 1) → ℝ) →ₗ[ℝ] E n := Fintype.linearCombination ℝ u
  have hT : ∀ q, T q = ∑ i, q i • u i := fun q => Fintype.linearCombination_apply ℝ u q
  have hs : LinearMap.range T = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨fun i => ⟪v i, x⟫, by rw [hT]; exact h.repr x⟩
  have hf : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    have := T.finrank_range_add_finrank_ker
    rw [hs, finrank_top] at this
    simp at this
    omega
  let o : LinearMap.ker T := ⟨fun _ => 1, by rw [LinearMap.mem_ker, hT]; simpa using h.sum_u⟩
  have ho : o ≠ 0 := by
    intro h0
    have := congrFun (congrArg Subtype.val h0) 0
    simp [o] at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' o ho).1 hf ⟨r, by rw [LinearMap.mem_ker, hT]; exact hr⟩
  refine ⟨c, fun i => ?_⟩
  have := congrFun (congrArg Subtype.val hc) i
  simpa [o] using this.symm

/-- `⟨u i, v j⟩ = δ_ij - c i`. -/
lemma IsPair.dual {u v : Fin (n + 1) → E n} (h : IsPair u v) (i : Fin (n + 1)) :
    ∃ c : ℝ, ∀ j, ⟪u i, v j⟫ = (if i = j then 1 else 0) - c := by
  obtain ⟨c, hc⟩ := h.relation (fun j => (if i = j then 1 else 0) - ⟪v j, u i⟫) (by
    simp only [sub_smul, Finset.sum_sub_distrib, h.repr]
    simp)
  refine ⟨c, fun j => ?_⟩
  have := hc j
  rw [real_inner_comm]
  linarith

/-- Identity (2): `∑ ⟨u i, v i⟩ = n`. -/
lemma IsPair.trace {u v : Fin (n + 1) → E n} (h : IsPair u v) : ∑ i, ⟪u i, v i⟫ = n := by
  choose c hc using h.dual
  have h1 : ∑ i, ⟪u i, v 0⟫ = 0 := by rw [← sum_inner, h.sum_u, inner_zero_left]
  simp only [hc, Finset.sum_sub_distrib] at h1 ⊢
  simp at h1 ⊢
  linarith

/-- Exact identity for a finite change of the simplex: `η = K ω - ∑ ⟨η i, ω j⟩ u j`. -/
lemma exact_change (u v η ω : Fin (n + 1) → E n) (h : IsPair u v)
    (h' : IsPair (fun i => u i + η i) (fun i => v i + ω i))
    (i : Fin (n + 1)) : η i = Kop u ω i - ∑ j, ⟪η i, ω j⟫ • u j := by
  obtain ⟨c, hc⟩ := h.dual i
  obtain ⟨c', hc'⟩ := h'.dual i
  have key : ∀ j, ⟪v j, η i⟫ = (c - c') - (⟪u i, ω j⟫ + ⟪η i, ω j⟫) := by
    intro j
    have h1 := hc j
    have h2 : ⟪u i + η i, v j + ω j⟫ = (if i = j then 1 else 0) - c' := hc' j
    rw [inner_add_left, inner_add_right, inner_add_right] at h2
    rw [real_inner_comm]
    linarith
  have e := h.repr (η i)
  have e2 : ∑ j, ⟪v j, η i⟫ • u j
      = (c - c') • ∑ j, u j - (∑ j, ⟪u i, ω j⟫ • u j + ∑ j, ⟪η i, ω j⟫ • u j) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [key j, sub_smul, add_smul]
  rw [e2, h.sum_u, smul_zero] at e
  have e3 : Kop u ω i = -∑ j, ⟪u i, ω j⟫ • u j := rfl
  rw [e3]
  refine e.symm.trans ?_
  abel

/-- A matrix with zero column sums is `⟨u i, δ j⟩` for some `δ`. -/
lemma IsPair.exists_delta {u v : Fin (n + 1) → E n} (h : IsPair u v) (a : Fin (n + 1) → Fin (n + 1) → ℝ)
    (ha : ∀ j, ∑ i, a i j = 0) : ∃ δ : Fin (n + 1) → E n, ∀ i j, ⟪u i, δ j⟫ = a i j := by
  refine ⟨fun j => ∑ k, a k j • v k, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := h.dual i
  simp only [inner_sum, inner_smul_right, hc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha j]
  simp

/-- The second-order term: `∑ ⟨K δ i, δ i⟩ = - ∑ a_ij a_ji`. -/
lemma Kop_quadratic (u δ : Fin (n + 1) → E n) :
    ∑ i, ⟪Kop u δ i, δ i⟫ = -∑ i, ∑ j, ⟪u i, δ j⟫ * ⟪u j, δ i⟫ := by
  simp only [Kop, inner_neg_left, sum_inner, inner_smul_left, RCLike.conj_to_real, Finset.sum_neg_distrib]

end Algebra

/-- The analytic core (write-up, Lemma 1 and Sections 3 to 5). NOT PROVED IN LEAN. -/
theorem core (n : ℕ) (hn : 3 ≤ n) : ∃ K L : ConvexBody (E n),
    (interior (K : Set (E n))).Nonempty ∧ (interior (L : Set (E n))).Nonempty ∧
      (n : ℝ) < dBM (K : Set (E n)) (L : Set (E n)) := by
  sorry

theorem solution : Statement := core

end Swarm
