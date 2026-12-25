import Mathlib
set_option linter.deprecated false
namespace Swarm
open Finset

lemma spec {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (b : n → ℝ)
    (h : ∀ (μ : ℝ) (u : n → ℝ), A.mulVec u = μ • u → u ≠ 0 → μ ≤ 0 ∨ u ⬝ᵥ b = 0) :
    b ⬝ᵥ (A.mulVec b) ≤ 0 := by
  classical
  set U := hA.eigenvectorBasis with hU
  have key : ∀ y z : n → ℝ, y ⬝ᵥ z = ∑ i, ((U i : n → ℝ) ⬝ᵥ y) * ((U i : n → ℝ) ⬝ᵥ z) := by
    intro y z
    have := U.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    rw [dotProduct_comm, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm z]
  rw [key]
  refine Finset.sum_nonpos fun i _ => ?_
  have hi := hA.mulVec_eigenvectorBasis i
  have h1 : (U i : n → ℝ) ⬝ᵥ (A.mulVec b) = hA.eigenvalues i * ((U i : n → ℝ) ⬝ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have : A.transpose = A := by
      have h2 := hA
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h2
      exact h2
    rw [this, hi, smul_dotProduct, smul_eq_mul]
  rw [h1]
  have hne : (U i : n → ℝ) ≠ 0 := by
    intro h0
    have := U.orthonormal.ne_zero i
    apply this
    ext a
    exact congrFun h0 a
  rcases h _ _ hi hne with h2 | h2
  · nlinarith [mul_self_nonneg ((U i : n → ℝ) ⬝ᵥ b)]
  · rw [h2]; simp

/-- local-to-global lemma -/
lemma trickle {n : Type*} [Fintype n] [DecidableEq n] (M : n → n → ℝ) (hM : ∀ a b, M a b = M b a)
    (lam w : n → ℝ) (hl : ∀ a, 0 < lam a) (hw : ∀ a, w a = ∑ b, M a b * lam b)
    (hw0 : ∀ a, 0 ≤ w a)
    (hoff : ∀ a b, a ≠ b → 0 ≤ M a b)
    (hloc : ∀ c : n → ℝ, ∑ a, c a * ∑ b, M a b * c b ≤ ∑ a, lam a * (∑ b, M a b * c b) ^ 2 / w a)
    (hconn : ∀ c : n → ℝ, (∀ a b, a ≠ b → M a b ≠ 0 → c a = c b) →
      ∀ a b, w a ≠ 0 → w b ≠ 0 → c a = c b)
    (c' : n → ℝ) (hc' : ∑ a, w a * c' a = 0) :
    ∑ a, c' a * ∑ b, M a b * c' b ≤ 0 := by
  classical
  set s2 : n → ℝ := fun a => if w a = 0 then 1 else w a / lam a with hs2
  have s2pos : ∀ a, 0 < s2 a := by
    intro a
    simp only [hs2]
    split_ifs with h
    · exact one_pos
    · exact div_pos (lt_of_le_of_ne (hw0 a) (Ne.symm h)) (hl a)
  set s : n → ℝ := fun a => Real.sqrt (s2 a) with hs
  have spos : ∀ a, 0 < s a := fun a => Real.sqrt_pos.2 (s2pos a)
  have ssq : ∀ a, s a * s a = s2 a := fun a => Real.mul_self_sqrt (s2pos a).le
  let A : Matrix n n ℝ := Matrix.of fun a b => M a b / (s a * s b)
  have hA : A.IsHermitian := by
    ext a b
    simp [A, hM a b, mul_comm]
  have main := spec A hA (fun a => s a * c' a) ?_
  · convert main using 1
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (spos a).ne'; have := (spos b).ne'
    simp only [A, Matrix.of_apply]
    field_simp
  intro μ u hu hu0
  by_contra hcon
  push Not at hcon
  obtain ⟨hμ, hdot⟩ := hcon
  apply hdot
  set c : n → ℝ := fun a => u a / s a with hcdef
  have uc : ∀ a, u a = s a * c a := by
    intro a; have := (spos a).ne'; simp only [hcdef]; field_simp
  have hc : ∀ a, ∑ b, M a b * c b = μ * (s2 a * c a) := by
    intro a
    have h1 := congrFun hu a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply] at h1
    have h2 : ∑ b, M a b * c b = s a * ∑ b, M a b / (s a * s b) * u b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := (spos a).ne'; have := (spos b).ne'
      simp only [hcdef]; field_simp
    rw [h2, h1, uc a, ← ssq]; ring
  set T := ∑ a, s2 a * c a ^ 2 with hT
  have Tpos : 0 < T := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hu0
    refine Finset.sum_pos' (fun a _ => by have := s2pos a; positivity) ⟨a, Finset.mem_univ _, ?_⟩
    have : c a ≠ 0 := div_ne_zero ha (spos a).ne'
    have := s2pos a; positivity
  have h1 : ∑ a, c a * ∑ b, M a b * c b = μ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc]; ring
  have h2 : ∑ a, lam a * (∑ b, M a b * c b) ^ 2 / w a ≤ μ ^ 2 * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hc]
    by_cases h : w a = 0
    · rw [h, div_zero]; have := s2pos a; positivity
    · have h3 : s2 a = w a / lam a := by simp [hs2, h]
      have := (hl a).ne'
      rw [h3]; apply le_of_eq; field_simp
  have hμ1 : 1 ≤ μ := by
    have := hloc c
    rw [h1] at this
    have h3 : μ * T ≤ μ ^ 2 * T := this.trans h2
    have h4 : μ * 1 ≤ μ * μ := by
      have := le_of_mul_le_mul_right h3 Tpos
      nlinarith
    exact le_of_mul_le_mul_left h4 hμ
  -- Laplacian
  have lap : ∑ a, ∑ b, M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2
      = 2 * ∑ a, w a / lam a * c a ^ 2 - 2 * (μ * T) := by
    have e1 : ∀ a b, M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2
        = M a b * lam b * (c a ^ 2 / lam a) + M b a * lam a * (c b ^ 2 / lam b)
          - 2 * (c a * (M a b * c b)) := by
      intro a b
      have := (hl a).ne'; have := (hl b).ne'
      rw [hM b a]; field_simp; ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => M b a * lam a * (c b ^ 2 / lam b))]
    have e2 : ∑ a, ∑ b, M a b * lam b * (c a ^ 2 / lam a) = ∑ a, w a / lam a * c a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, ← hw]; ring
    have e3 : ∑ a, ∑ b, 2 * (c a * (M a b * c b)) = 2 * ∑ a, c a * ∑ b, M a b * c b := by
      simp only [Finset.mul_sum]
    rw [e2, e3, h1]
    ring
  have hle : ∀ a, w a / lam a * c a ^ 2 ≤ s2 a * c a ^ 2 := by
    intro a
    simp only [hs2]
    split_ifs with h
    · rw [h]; simp; positivity
    · exact le_rfl
  have hsum : ∑ a, w a / lam a * c a ^ 2 ≤ T := Finset.sum_le_sum fun a _ => hle a
  have hterm : ∀ a b, 0 ≤ M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2 := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · have := hoff a b h; have := hl a; have := hl b; positivity
  have hlap0 : 0 ≤ ∑ a, ∑ b, M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hterm a b
  have hμT : T ≤ μ * T := by nlinarith
  have hlapz : ∑ a, ∑ b, M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2 = 0 := by
    linarith
  have hsume : ∑ a, w a / lam a * c a ^ 2 = T := by linarith
  have hz : ∀ a, w a = 0 → c a = 0 := by
    intro a ha
    have := (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 hsume a (Finset.mem_univ _)
    have h3 : s2 a = 1 := by simp [hs2, ha]
    rw [h3, ha, zero_div, zero_mul, one_mul] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this.symm
  have hz2 : ∀ a b, a ≠ b → M a b ≠ 0 → c a / lam a = c b / lam b := by
    intro a b _ hm
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)).1 hlapz a (Finset.mem_univ _)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm a b)).1 h3 b (Finset.mem_univ _)
    have := (hl a).ne'; have := (hl b).ne'
    have h5 : (c a / lam a - c b / lam b) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h (mul_ne_zero (mul_ne_zero hm ‹_›) ‹_›)
      · exact h
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h5
    linarith
  have hconst := hconn (fun a => c a / lam a) hz2
  have hgoal : u ⬝ᵥ (fun a => s a * c' a) = ∑ a, s2 a * c a * c' a := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [uc a, ← ssq]; ring
  rw [hgoal]
  by_cases hex : ∃ a0, w a0 ≠ 0
  · obtain ⟨a0, ha0⟩ := hex
    have : ∑ a, s2 a * c a * c' a = (c a0 / lam a0) * ∑ a, w a * c' a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : w a = 0
      · rw [hz a h, h]; ring
      · have h3 : s2 a = w a / lam a := by simp [hs2, h]
        have h4 := hconst a a0 h ha0
        have := (hl a).ne'
        have h5 : c a / lam a = c a0 / lam a0 := h4
        rw [← h5, h3]; field_simp
    rw [this, hc', mul_zero]
  · push Not at hex
    exact Finset.sum_eq_zero fun a _ => by rw [hz a (hex a)]; ring

end Swarm
