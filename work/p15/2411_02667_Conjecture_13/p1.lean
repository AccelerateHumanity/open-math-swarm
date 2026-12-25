import Mathlib

namespace Swarm
open Finset

/-! ### Linear algebra -/

lemma quad_energy {R : Type*} [Fintype R] (w : R → R → ℝ) (hs : ∀ a b, w a b = w b a)
    (y : R → ℝ) :
    ∑ a, ∑ b, w a b * (y a - y b) ^ 2
      = 2 * (∑ a, (∑ b, w a b) * y a ^ 2) - 2 * ∑ a, ∑ b, w a b * y a * y b := by
  have h1 : ∑ a, ∑ b, w a b * y b ^ 2 = ∑ a, (∑ b, w a b) * y a ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by rw [hs]
  have h2 : ∑ a, ∑ b, w a b * y a ^ 2 = ∑ a, (∑ b, w a b) * y a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
  have h3 : ∑ a, ∑ b, w a b * (y a - y b) ^ 2
      = ∑ a, ∑ b, w a b * y a ^ 2 + ∑ a, ∑ b, w a b * y b ^ 2
        - 2 * ∑ a, ∑ b, w a b * y a * y b := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h3, h1, h2]; ring

/-- A weighted graph with a hub whose normalized adjacency operator `T` satisfies `T ≤ T ^ 2`
is negative semidefinite on the orthogonal complement of the constants. -/
lemma spectral {R : Type*} [Fintype R] [DecidableEq R] (o : R) (w : R → R → ℝ)
    (hs : ∀ a b, w a b = w b a) (hoff : ∀ a b, a ≠ b → 0 ≤ w a b)
    (p : R → ℝ) (hp : ∀ a, p a = ∑ b, w a b) (hp0 : ∀ a, 0 ≤ p a)
    (hz : ∀ a, p a = 0 → ∀ b, w a b = 0)
    (hub : ∀ a, 0 < p a → a ≠ o → 0 < w a o)
    (hB : ∀ y : R → ℝ, ∑ a, ∑ b, w a b * y a * y b ≤ ∑ a, (∑ b, w a b * y b) ^ 2 / p a)
    (y : R → ℝ) (hy : ∑ a, p a * y a = 0) :
    ∑ a, ∑ b, w a b * y a * y b ≤ 0 := by
  classical
  set s : R → ℝ := fun a => Real.sqrt (p a) with hsdef
  have hss : ∀ a, s a * s a = p a := fun a => Real.mul_self_sqrt (hp0 a)
  have hs0 : ∀ a, s a = 0 → p a = 0 := fun a h => by rw [← hss, h, zero_mul]
  let T : Matrix R R ℝ := fun a b => w a b / (s a * s b)
  have hT : T.IsHermitian := by
    ext a b
    change w b a / (s b * s a) = w a b / (s a * s b)
    rw [hs, mul_comm]
  have hw : ∀ a b, w a b = s a * T a b * s b := by
    intro a b
    by_cases ha : s a = 0
    · rw [hz a (hs0 a ha) b, ha]; ring
    by_cases hb : s b = 0
    · rw [hs, hz b (hs0 b hb) a, hb]; ring
    simp only [T]; field_simp
  let v := hT.eigenvectorBasis
  let l := hT.eigenvalues
  have hv : ∀ k a, ∑ b, T a b * v k b = l k * v k a := by
    intro k a
    have := congrFun (hT.mulVec_eigenvectorBasis k) a
    simpa [Matrix.mulVec, dotProduct] using this
  set u : EuclideanSpace ℝ R := WithLp.toLp 2 (fun a => s a * y a) with hu
  -- key fact on the eigenvectors
  have key : ∀ k, 0 < l k → ∑ a, v k a * (s a * y a) = 0 := by
    intro k hk
    let z : R → ℝ := fun a => v k a / s a
    have hvz : ∀ a, v k a = s a * z a := by
      intro a
      by_cases ha : s a = 0
      · have h1 := hv k a
        have h2 : ∑ b, T a b * v k b = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [T, ha]
        rw [h2] at h1
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact absurd h hk.ne'
        · rw [h, ha, zero_mul]
      · simp only [z]; field_simp
    have hrow : ∀ a, ∑ b, w a b * z b = s a * (l k * v k a) := by
      intro a
      rw [← hv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hw a b, hvz b]; ring
    have hq : ∑ a, ∑ b, w a b * z a * z b = l k * ∑ a, v k a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc ∑ b, w a b * z a * z b = z a * ∑ b, w a b * z b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by rw [hrow, pow_two]; nth_rw 3 [hvz a]; ring
    have hr : ∑ a, (∑ b, w a b * z b) ^ 2 / p a = l k ^ 2 * ∑ a, v k a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hrow]
      by_cases ha : s a = 0
      · rw [hvz a, ha]; simp
      · rw [← hss a]; field_simp
    have hn : 0 < ∑ a, v k a ^ 2 := by
      have h1 : ‖v k‖ = 1 := hT.eigenvectorBasis.orthonormal.1 k
      have h2 := EuclideanSpace.norm_sq_eq (v k)
      rw [h1] at h2
      simp only [Real.norm_eq_abs, sq_abs] at h2
      rw [← h2]; norm_num
    have hl1 : 1 ≤ l k := by
      have h := hB z
      rw [hq, hr, pow_two, mul_assoc] at h
      have h' := le_of_mul_le_mul_left h hk
      nlinarith
    have hE := quad_energy w hs z
    have hpz : ∑ a, (∑ b, w a b) * z a ^ 2 = ∑ a, v k a ^ 2 :=
      Finset.sum_congr rfl fun a _ => by rw [← hp, ← hss, hvz a]; ring
    rw [hpz, hq] at hE
    have hnn : ∀ a b, 0 ≤ w a b * (z a - z b) ^ 2 := by
      intro a b
      by_cases hab : a = b
      · simp [hab]
      · exact mul_nonneg (hoff a b hab) (sq_nonneg _)
    have hle : ∑ a, ∑ b, w a b * (z a - z b) ^ 2 ≤ 0 := by rw [hE]; nlinarith
    have hzc : ∀ a, 0 < p a → z a = z o := by
      intro a ha
      by_cases hao : a = o
      · rw [hao]
      have h1 : w a o * (z a - z o) ^ 2 ≤ 0 := by
        refine le_trans ?_ hle
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun a => ∑ b, w a b * (z a - z b) ^ 2)
          (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ a))
        exact Finset.single_le_sum (f := fun b => w a b * (z a - z b) ^ 2)
          (fun b _ => hnn a b) (Finset.mem_univ o)
      have h2 := hub a ha hao
      have h3 : (z a - z o) ^ 2 ≤ 0 := by
        by_contra hc
        push Not at hc
        nlinarith [mul_pos h2 hc]
      have h4 : z a - z o = 0 := by
        have := le_antisymm h3 (sq_nonneg _)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    calc ∑ a, v k a * (s a * y a) = ∑ a, z o * (p a * y a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rcases (hp0 a).eq_or_lt with ha | ha
          · have : s a = 0 := by simp [hsdef, ← ha]
            rw [← ha, this]; ring
          · rw [hvz a, hzc a ha, ← hss a]; ring
      _ = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
  -- expansion in the eigenbasis
  have hcoef : ∀ k, inner ℝ (v k) u = ∑ a, v k a * (s a * y a) := by
    intro k
    simp [PiLp.inner_apply, hu, mul_comm]
  have hTu : ∀ k, inner ℝ (v k) (WithLp.toLp 2 (T.mulVec (fun a => s a * y a)) : EuclideanSpace ℝ R)
      = l k * inner ℝ (v k) u := by
    intro k
    rw [hcoef]
    have h1 : inner ℝ (v k) (WithLp.toLp 2 (T.mulVec (fun a => s a * y a)) : EuclideanSpace ℝ R)
        = ∑ a, v k a * ∑ b, T a b * (s b * y b) := by
      simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [h1, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 := hv k b
    have hTs : ∀ a, T a b = T b a := fun a => by simp only [T]; rw [hs, mul_comm]
    calc ∑ a, v k a * (T a b * (s b * y b)) = (∑ a, T b a * v k a) * (s b * y b) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [hTs]; ring
      _ = _ := by rw [h2]; ring
  have hfin : ∑ a, ∑ b, w a b * y a * y b
      = inner ℝ u (WithLp.toLp 2 (T.mulVec (fun a => s a * y a)) : EuclideanSpace ℝ R) := by
    simp only [PiLp.inner_apply, hu, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hw a b]; ring
  rw [hfin]
  generalize (WithLp.toLp 2 (T.mulVec (fun a => s a * y a)) : EuclideanSpace ℝ R) = q at hTu
  have hpars : ∑ k, inner ℝ u (v k) * inner ℝ (v k) q = inner ℝ u q :=
    OrthonormalBasis.sum_inner_mul_inner v u q
  rw [← hpars]
  apply Finset.sum_nonpos
  intro k _
  have h2 : inner ℝ u (v k) = inner ℝ (v k) u := real_inner_comm _ _
  rw [hTu k, h2]
  rcases le_or_gt (l k) 0 with hk | hk
  · nlinarith [mul_self_nonneg (inner ℝ (v k) u)]
  · rw [hcoef, key k hk]; simp

/-- From a negative semidefinite hyperplane to the reversed Cauchy-Schwarz inequality. -/
lemma rev_cs {A : Type*} [CommRing A] [Algebra ℝ A] (F φ : A →ₗ[ℝ] ℝ) (P : Submodule ℝ A)
    (h : ∀ x ∈ P, φ x = 0 → F (x * x) ≤ 0) (x y : A) (hx : x ∈ P) (hy : y ∈ P)
    (hyy : 0 ≤ F (y * y)) : F (x * x) * F (y * y) ≤ F (x * y) ^ 2 := by
  have hu := h (φ y • x - φ x • y) (P.sub_mem (P.smul_mem _ hx) (P.smul_mem _ hy))
    (by simp; ring)
  have he : F ((φ y • x - φ x • y) * (φ y • x - φ x • y))
      = φ y ^ 2 * F (x * x) - 2 * φ x * φ y * F (x * y) + φ x ^ 2 * F (y * y) := by
    have : (φ y • x - φ x • y) * (φ y • x - φ x • y)
        = (φ y ^ 2) • (x * x) - (2 * φ x * φ y) • (x * y) + (φ x ^ 2) • (y * y) := by
      simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]; ring
    rw [this]; simp
  rw [he] at hu
  by_contra hc
  push Not at hc
  have hY : 0 < F (y * y) := by
    rcases hyy.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hc; nlinarith [sq_nonneg (F (x * y))]
    · exact h0
  by_cases h0 : φ y = 0
  · have := h y hy h0; linarith
  · have h1 : 0 < φ y ^ 2 := by positivity
    nlinarith [sq_nonneg (φ x * F (y * y) - φ y * F (x * y)), mul_pos h1 (sub_pos.2 hc),
      mul_nonneg hyy (sub_nonneg.2 hu)]

/-- The Bochner step: if the forms cut out by the generators `G r` satisfy the reversed
Cauchy-Schwarz inequality against `h = ∑ G r`, the form cut out by `h` is negative semidefinite
on a hyperplane. -/
lemma bochner {A : Type*} [CommRing A] [Algebra ℝ A] (F : A →ₗ[ℝ] ℝ) {R : Type*} [Fintype R]
    [DecidableEq R] (o : R) (G : R → A) (h : A) (hh : h = ∑ r, G r)
    (hoff : ∀ a b, a ≠ b → 0 ≤ F (h * (G a * G b)))
    (hp0 : ∀ a, 0 ≤ F (G a * (h * h)))
    (hz : ∀ a, F (G a * (h * h)) = 0 → ∀ x ∈ Submodule.span ℝ (Set.range G),
      ∀ y ∈ Submodule.span ℝ (Set.range G), F (G a * (x * y)) = 0)
    (hub : ∀ a, 0 < F (G a * (h * h)) → a ≠ o → 0 < F (h * (G a * G o)))
    (hB : ∀ a, ∀ x ∈ Submodule.span ℝ (Set.range G),
      F (G a * (x * x)) * F (G a * (h * h)) ≤ F (G a * (x * h)) ^ 2)
    (x : A) (hx : x ∈ Submodule.span ℝ (Set.range G)) (h0 : F (h * h * x) = 0) :
    F (h * (x * x)) ≤ 0 := by
  have hhm : h ∈ Submodule.span ℝ (Set.range G) := by
    rw [hh]; exact Submodule.sum_mem _ fun r _ => Submodule.subset_span ⟨r, rfl⟩
  have quad : ∀ y : R → ℝ, ∑ a, ∑ b, F (h * (G a * G b)) * y a * y b
      = F (h * ((∑ a, y a • G a) * (∑ a, y a • G a))) := by
    intro y
    rw [Finset.sum_mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul]; ring
  have row : ∀ (y : R → ℝ) a, ∑ b, F (h * (G a * G b)) * y b
      = F (G a * ((∑ a, y a • G a) * h)) := by
    intro y a
    rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    congr 2; ring
  obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  rw [← quad]
  refine spectral o (fun a b => F (h * (G a * G b))) (fun a b => by simp only [mul_comm (G a)])
    hoff (fun a => F (G a * (h * h))) ?_ hp0 ?_ hub ?_ y ?_
  · intro a
    have := row (fun _ => 1) a
    simp only [mul_one, one_smul, ← hh] at this
    exact this.symm
  · intro a ha b
    have := hz a ha h hhm (G b) (Submodule.subset_span ⟨b, rfl⟩)
    rw [← this]; congr 1; ring
  · intro y
    have hxm : (∑ a, y a • G a) ∈ Submodule.span ℝ (Set.range G) :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [quad]
    have : F (h * ((∑ a, y a • G a) * (∑ a, y a • G a)))
        = ∑ a, F (G a * ((∑ a, y a • G a) * (∑ a, y a • G a))) := by
      rw [← map_sum, ← Finset.sum_mul, ← hh]
    rw [this]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [row]
    rcases (hp0 a).eq_or_lt with ha | ha
    · rw [hz a ha.symm _ hxm _ hxm, ← ha, div_zero]
    · rw [le_div_iff₀ ha]; exact hB a _ hxm
  · rw [← h0, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    congr 2; ring

end Swarm
