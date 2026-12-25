import Mathlib

namespace Swarm

open MeasureTheory Matrix
open scoped ENNReal

/-- The unit cube `[0,1]^n` in `ℝ^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

/-- An `n`-dimensional parallelotope: a nondegenerate affine image of the unit cube. -/
def IsParallelotope {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∃ a : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ), P = a '' unitCube n

/-- An `n`-dimensional simplex: the convex hull of `n + 1` affinely independent points. -/
def IsSimplex {n : ℕ} (T : Set (Fin n → ℝ)) : Prop :=
  ∃ v : Fin (n + 1) → (Fin n → ℝ), AffineIndependent ℝ v ∧ T = convexHull ℝ (Set.range v)

/-- The class `C^n` of convex bodies: compact convex sets with nonempty interior. -/
def IsConvexBody {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  Convex ℝ C ∧ IsCompact C ∧ (interior C).Nonempty

/-- The volume ratio `vr(K, L) = inf (vol K / vol (a L))^(1/n)`, the infimum being over all
affine transformations `a` with `a L ⊆ K` (with values in `[0, ∞]`). -/
noncomputable def vr {n : ℕ} (K L : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨅ (a : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (_ : a '' L ⊆ K),
    (volume K / volume (a '' L)) ^ (1 / (n : ℝ))

/-- `vr(P, T) = max_{C ∈ C^n} vr(P, C)` in dimension `n`, for `P` a parallelotope and `T` a
simplex. -/
def SimplexIsExtremal (n : ℕ) : Prop :=
  ∀ P T : Set (Fin n → ℝ), IsParallelotope P → IsSimplex T →
    IsGreatest {r | ∃ C : Set (Fin n → ℝ), IsConvexBody C ∧ r = vr P C} (vr P T)

/-- Problem 37 of "Banach-Mazur distance and related methods of comparing convex bodies"
(arXiv:2611.21947), read as an assertion: in every dimension `n ≥ 1`,
`vr(P, T) = max_{C ∈ C^n} vr(P, C)`, where `P` is an `n`-dimensional parallelotope, `T` an
`n`-dimensional simplex and `C^n` the class of convex bodies in `ℝ^n`. -/
def Statement : Prop := ∀ n : ℕ, 1 ≤ n → SimplexIsExtremal n

/-! ### Determinants of 0/1 matrices -/

/-- All entries are 0 or 1. -/
def ZO {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

lemma det_updateRow_eq {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (k : Fin n) (u : Fin n → R) :
    (M.updateRow k u).det = ∑ j, u j * M.adjugate j k := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.adjugate_apply,
    Matrix.updateRow_idem]

lemma ZO.updateRow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : ZO A) (k : Fin n)
    {u : Fin n → ℤ} (hu : ∀ j, u j = 0 ∨ u j = 1) : ZO (A.updateRow k u) := by
  intro i j
  by_cases h : i = k
  · subst h; simpa using hu j
  · simpa [Matrix.updateRow_ne h] using hA i j

/-- If a 0/1 matrix with an all-ones row `i` has the largest determinant among all 0/1
matrices, one of its columns vanishes outside row `i`. -/
lemma exists_col {n : ℕ} {F : ℤ} (hF : 0 < F)
    (hmax : ∀ A : Matrix (Fin n) (Fin n) ℤ, ZO A → |A.det| ≤ F)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ZO A) (i : Fin n) (hi : ∀ j, A i j = 1)
    (hdet : |A.det| = F) : ∃ j, ∀ k, k ≠ i → A k j = 0 := by
  obtain ⟨e, he, heF⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e * A.det = F := by
    rcases abs_choice A.det with h | h
    · exact ⟨1, Or.inl rfl, by rw [← hdet, h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [← hdet, h]; ring⟩
  set g : Fin n → ℤ := fun j => e * A.adjugate j i with hg
  have hsum : ∑ j, g j = F := by
    rw [← heF, Matrix.det_eq_sum_mul_adjugate_row A i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hi j, hg]; ring
  have hS : ∑ j, (if 0 < g j then g j else 0) ≤ F := by
    have h1 := hmax _ (hA.updateRow i (u := fun j => if 0 < g j then 1 else 0)
      (fun j => by split_ifs <;> simp))
    rw [det_updateRow_eq] at h1
    have h2 : ∑ j, (if 0 < g j then g j else 0)
        = e * ∑ j, (if 0 < g j then 1 else 0) * A.adjugate j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hg]
    rw [h2]
    rcases he with rfl | rfl
    · linarith [le_abs_self (∑ j, (if 0 < g j then 1 else 0) * A.adjugate j i)]
    · linarith [neg_abs_le (∑ j, (if 0 < g j then 1 else 0) * A.adjugate j i)]
  have hnn : ∀ j, 0 ≤ g j := by
    have h0 : ∑ j, ((if 0 < g j then g j else 0) - g j) = 0 := by
      apply le_antisymm
      · rw [Finset.sum_sub_distrib]; linarith
      · refine Finset.sum_nonneg fun j _ => ?_
        split_ifs with h <;> linarith
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
      split_ifs with h <;> linarith)).1 h0 j (Finset.mem_univ j)
    split_ifs at this with h <;> linarith
  obtain ⟨j, hj⟩ : ∃ j, 0 < g j := by
    by_contra hcon
    push Not at hcon
    have : ∑ j, g j ≤ 0 := Finset.sum_nonpos fun j _ => hcon j
    linarith
  refine ⟨j, fun k hk => ?_⟩
  have h0 : ∑ l, A k l * g l = 0 := by
    have := congrFun (congrFun (Matrix.mul_adjugate A) k) i
    rw [Matrix.mul_apply] at this
    have h3 : ∑ l, A k l * g l = e * ∑ l, A k l * A.adjugate l i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hg]; ring
    rw [h3, this]
    simp [hk]
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
    mul_nonneg (by rcases hA k l with h | h <;> simp [h]) (hnn l))).1 h0 j (Finset.mem_univ j)
  rcases mul_eq_zero.1 h4 with h | h
  · exact h
  · omega

/-- In dimension `n ≥ 3` a 0/1 matrix with an all-ones row never has the largest determinant. -/
lemma ones_row_lt {n : ℕ} (hn : 3 ≤ n) {F : ℤ} (hF : 0 < F)
    (hmax : ∀ A : Matrix (Fin n) (Fin n) ℤ, ZO A → |A.det| ≤ F)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ZO A) (i : Fin n) (hi : ∀ j, A i j = 1) :
    |A.det| < F := by
  -- structure of a maximiser
  have key : ∀ B : Matrix (Fin n) (Fin n) ℤ, ZO B → ∀ i, (∀ j, B i j = 1) → |B.det| = F →
      ∀ k, k ≠ i → ∃ j, B k j = 1 ∧ ∀ l, l ≠ i → l ≠ k → B l j = 0 := by
    intro B hB i hi hd k hk
    have hdet : (B.updateRow k (fun j => 1 - B k j)).det = - B.det := by
      have h1 : (B.updateRow k (B i)).det = 0 :=
        Matrix.det_updateRow_eq_zero hk.symm
      have h2 : (B.updateRow k (B k)).det = B.det := by rw [Matrix.updateRow_eq_self]
      rw [det_updateRow_eq] at h1 h2 ⊢
      have : ∑ j, (1 - B k j) * B.adjugate j k
          = ∑ j, B i j * B.adjugate j k - ∑ j, B k j * B.adjugate j k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hi j]; ring
      rw [this, h1, h2]; ring
    obtain ⟨j, hj⟩ := exists_col hF hmax (B.updateRow k (fun j => 1 - B k j))
      (hB.updateRow k (fun j => by rcases hB k j with h | h <;> simp [h])) i
      (fun j => by rw [Matrix.updateRow_ne (Ne.symm hk)]; exact hi j)
      (by rw [hdet, abs_neg]; exact hd)
    refine ⟨j, ?_, fun l hl hlk => ?_⟩
    · have := hj k hk
      rw [Matrix.updateRow_self] at this
      linarith
    · have := hj l hl
      rwa [Matrix.updateRow_ne hlk] at this
  refine lt_of_le_of_ne (hmax A hA) fun hd => ?_
  -- the maximiser has determinant ±1
  have hF1 : F = 1 := by
    obtain ⟨j0, hj0⟩ := exists_col hF hmax A hA i hi hd
    choose! t ht1 ht2 using key A hA i hi hd
    let τ : Fin n → Fin n := fun k => if k = i then j0 else t k
    have hU : A * (Matrix.of fun j k => if j = τ k then (1 : ℤ) else 0)
        = (1 : Matrix (Fin n) (Fin n) ℤ).updateRow i (fun _ => 1) := by
      ext l k
      rw [Matrix.mul_apply]
      have : ∑ j, A l j * (Matrix.of fun j k => if j = τ k then (1 : ℤ) else 0) j k
          = A l (τ k) := by simp
      rw [this]
      by_cases hl : l = i
      · subst hl; simp [hi]
      · rw [Matrix.updateRow_ne hl]
        by_cases hk : k = i
        · have : τ k = j0 := by simp [τ, hk]
          rw [this, hj0 l hl, Matrix.one_apply_ne (by rw [hk]; exact hl)]
        · have : τ k = t k := by simp [τ, hk]
          rw [this]
          by_cases hlk : l = k
          · subst hlk; rw [ht1 l hl]; simp
          · rw [ht2 k hk l hl hlk, Matrix.one_apply_ne hlk]
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℤ).updateRow i (fun _ => 1)).det = 1 := by
      rw [det_updateRow_eq]; simp [Matrix.one_apply]
    have h2 := congrArg Matrix.det hU
    rw [Matrix.det_mul, h1] at h2
    have h3 : IsUnit A.det := IsUnit.of_mul_eq_one _ h2
    rw [← hd]
    exact Int.isUnit_iff_abs_eq.1 h3
  -- but the all-ones triangular matrix violates the structure
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if i ≤ j then 1 else 0
  have hUd : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U]
    · intro a b hab
      have : ¬ a ≤ b := not_le.2 hab
      simp [U, this]
  have hUz : ZO U := by
    intro a b
    by_cases h : a ≤ b <;> simp [U, h]
  obtain ⟨j, hj1, hj2⟩ := key U hUz ⟨0, by omega⟩ (fun j => by
      have h : (⟨0, by omega⟩ : Fin n) ≤ j := Nat.zero_le _
      simp [U, h])
    (by rw [hUd, hF1]; rfl) ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  have h5 := hj2 ⟨1, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  simp only [U, Matrix.of_apply, Fin.le_def] at hj1 h5
  split_ifs at hj1 h5 <;> omega

/-! ### The determinant bound for functionals of width at most one on the truncated simplex -/

/-- The conditions on the coefficient vector of a functional of width `≤ 1` on
`conv {e_j, l e_j}`. -/
def W {n : ℕ} (l : ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ j k, u j - u k ≤ 1 ∧ u j - l * u k ≤ 1 ∧ l * u j - u k ≤ 1

lemma cube_bound {n : ℕ} {F t : ℝ} (ht : 0 ≤ t) (g y : Fin n → ℝ)
    (hg : ∀ S : Finset (Fin n), |∑ j ∈ S, g j| ≤ F) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ t) :
    |∑ j, y j * g j| ≤ t * F := by
  have one : ∀ g : Fin n → ℝ, (∀ S : Finset (Fin n), |∑ j ∈ S, g j| ≤ F) →
      ∑ j, y j * g j ≤ t * F := by
    intro g hg
    calc ∑ j, y j * g j ≤ ∑ j, t * (if 0 < g j then g j else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact mul_le_mul_of_nonneg_right (hy j).2 h.le
          · nlinarith [(hy j).1]
      _ = t * ∑ j ∈ Finset.univ.filter (fun j => 0 < g j), g j := by
          rw [← Finset.mul_sum, Finset.sum_filter]
      _ ≤ t * F := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hg _)) ht
  rw [abs_le]
  constructor
  · have := one (fun j => - g j) (fun S => by rw [Finset.sum_neg_distrib, abs_neg]; exact hg S)
    simp only [mul_neg, Finset.sum_neg_distrib] at this
    linarith
  · exact one g hg

lemma width_bound {n : ℕ} (hn : 0 < n) {F l : ℝ} (hF : 0 ≤ F) (g u : Fin n → ℝ)
    (hg : ∀ S : Finset (Fin n), |∑ j ∈ S, g j| ≤ F) (hg1 : |∑ j, g j| ≤ (1 - l) * F)
    (hu : W l u) : |∑ j, u j * g j| ≤ F := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_max u
  obtain ⟨q, hq⟩ := Finite.exists_min u
  obtain ⟨h1, h2, h3⟩ := hu p q
  by_cases hc : 0 ≤ u q
  · have e : ∑ j, u j * g j = u q * ∑ j, g j + ∑ j, (u j - u q) * g j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have b := cube_bound (t := u p - u q) (by linarith [hp q]) g (fun j => u j - u q) hg
      (fun j => ⟨by linarith [hq j], by linarith [hp j]⟩)
    rw [e]
    calc _ ≤ |u q * ∑ j, g j| + |∑ j, (u j - u q) * g j| := abs_add_le _ _
      _ ≤ u q * ((1 - l) * F) + (u p - u q) * F := by
          refine add_le_add ?_ b
          rw [abs_mul, abs_of_nonneg hc]
          exact mul_le_mul_of_nonneg_left hg1 hc
      _ = (u p - l * u q) * F := by ring
      _ ≤ F := by nlinarith
  · push Not at hc
    by_cases ha : u p ≤ 0
    · have e : ∑ j, u j * g j = u p * ∑ j, g j - ∑ j, (u p - u j) * g j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have b := cube_bound (t := u p - u q) (by linarith [hp q]) g (fun j => u p - u j) hg
        (fun j => ⟨by linarith [hp j], by linarith [hq j]⟩)
      rw [e]
      calc _ ≤ |u p * ∑ j, g j| + |∑ j, (u p - u j) * g j| := abs_sub _ _
        _ ≤ (-u p) * ((1 - l) * F) + (u p - u q) * F := by
            refine add_le_add ?_ b
            rw [abs_mul, abs_of_nonpos ha]
            exact mul_le_mul_of_nonneg_left hg1 (by linarith)
        _ = (l * u p - u q) * F := by ring
        _ ≤ F := by nlinarith
    · push Not at ha
      have e : ∑ j, u j * g j = ∑ j, max (u j) 0 * g j - ∑ j, max (-u j) 0 * g j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases le_total 0 (u j) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have b1 := cube_bound (t := u p) ha.le g (fun j => max (u j) 0) hg
        (fun j => ⟨le_max_right _ _, max_le (hp j) ha.le⟩)
      have b2 := cube_bound (t := -u q) (by linarith) g (fun j => max (-u j) 0) hg
        (fun j => ⟨le_max_right _ _, max_le (by linarith [hq j]) (by linarith)⟩)
      rw [e]
      calc _ ≤ |∑ j, max (u j) 0 * g j| + |∑ j, max (-u j) 0 * g j| := abs_sub _ _
        _ ≤ u p * F + (-u q) * F := add_le_add b1 b2
        _ = (u p - u q) * F := by ring
        _ ≤ F := by nlinarith

/-- Real 0/1 vectors. -/
def ZOv {n : ℕ} (u : Fin n → ℝ) : Prop := ∀ j, u j = 0 ∨ u j = 1

lemma det_ind {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (S : Finset (Fin n)) :
    ∑ j ∈ S, M.adjugate j k = (M.updateRow k (fun j => if j ∈ S then 1 else 0)).det := by
  rw [det_updateRow_eq]; simp

/-- Replacing rows one at a time; the general step. -/
lemma rows_bound {n : ℕ} (hn : 0 < n) {l F h : ℝ} (hh : 0 ≤ h) (hhF : h ≤ (1 - l) * F)
    (hl : l ≤ 1)
    (HF : ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i, ZOv (M i)) → |M.det| ≤ F)
    (Hh : ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i, ZOv (M i)) → (∃ i, ∀ j, M i j = 1) →
      |M.det| ≤ h)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i, W l (M i)) : |M.det| ≤ F := by
  have hF : 0 ≤ F := le_trans (abs_nonneg _) (HF 0 (fun i j => Or.inl rfl))
  have upd : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n), M.det = ∑ j, M k j * M.adjugate j k :=
    fun M k => Matrix.det_eq_sum_mul_adjugate_row M k
  have B : ∀ (i0 : Fin n) (s : Finset (Fin n)), i0 ∉ s → ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (∀ j, M i0 j = 1) → (∀ i ∈ s, W l (M i)) → (∀ i, i ∉ s → ZOv (M i)) → |M.det| ≤ h := by
    intro i0 s
    induction s using Finset.induction_on with
    | empty => intro _ M h1 _ h3; exact Hh M (fun i => h3 i (by simp)) ⟨i0, h1⟩
    | insert k s hk ih =>
      intro hi0 M h1 h2 h3
      have hki : i0 ≠ k := fun e => hi0 (by simp [e])
      rw [upd M k]
      refine width_bound hn (l := l) hh _ _ (fun S => ?_) ?_ (h2 k (by simp))
      · rw [det_ind]
        refine ih (fun e => hi0 (by simp [e])) _ (fun j => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rw [Matrix.updateRow_ne hki]; exact h1 j
        · rw [Matrix.updateRow_ne (fun e => hk (by rw [← e]; exact hi))]; exact h2 i (by simp [hi])
        · by_cases hik : i = k
          · subst hik; rw [Matrix.updateRow_self]; intro j; dsimp only; split_ifs <;> simp
          · rw [Matrix.updateRow_ne hik]; exact h3 i (by simp [hik, hi])
      · have h0 : (M.updateRow k (M i0)).det = 0 := Matrix.det_updateRow_eq_zero hki
        rw [det_updateRow_eq] at h0
        simp only [h1, one_mul] at h0
        rw [h0, abs_zero]
        exact mul_nonneg (by linarith) hh
  have A : ∀ (s : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ),
      (∀ i ∈ s, W l (M i)) → (∀ i, i ∉ s → ZOv (M i)) → |M.det| ≤ F := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro M _ h3; exact HF M (fun i => h3 i (by simp))
    | insert k s hk ih =>
      intro M h2 h3
      rw [upd M k]
      refine width_bound hn (l := l) hF _ _ (fun S => ?_) ?_ (h2 k (by simp))
      · rw [det_ind]
        refine ih _ (fun i hi => ?_) (fun i hi => ?_)
        · rw [Matrix.updateRow_ne (fun e => hk (by rw [← e]; exact hi))]; exact h2 i (by simp [hi])
        · by_cases hik : i = k
          · subst hik; rw [Matrix.updateRow_self]; intro j; dsimp only; split_ifs <;> simp
          · rw [Matrix.updateRow_ne hik]; exact h3 i (by simp [hik, hi])
      · rw [det_ind M k Finset.univ]
        refine le_trans (B k s hk _ (fun j => ?_) (fun i hi => ?_) (fun i hi => ?_)) hhF
        · rw [Matrix.updateRow_self]; simp
        · rw [Matrix.updateRow_ne (fun e => hk (by rw [← e]; exact hi))]; exact h2 i (by simp [hi])
        · by_cases hik : i = k
          · subst hik; rw [Matrix.updateRow_self]; intro j; simp
          · rw [Matrix.updateRow_ne hik]; exact h3 i (by simp [hik, hi])
  exact A Finset.univ M (fun i _ => hM i) (fun i hi => absurd (Finset.mem_univ i) hi)

/-- Real 0/1 matrices are casts of integer ones. -/
lemma exists_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i, ZOv (M i)) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, ZO A ∧ (∀ i j, (A i j : ℝ) = M i j) ∧
      ((A.det : ℤ) : ℝ) = M.det := by
  classical
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if M i j = 0 then 0 else 1
  have hA : ∀ i j, (A i j : ℝ) = M i j := by
    intro i j
    rcases hM i j with h | h <;> simp [A, h]
  refine ⟨A, fun i j => ?_, hA, ?_⟩
  · by_cases h : M i j = 0 <;> simp [A, h]
  · have : M = A.map (Int.cast : ℤ → ℝ) := by ext i j; exact (hA i j).symm
    rw [this]
    exact (Int.cast_det A)

/-! ### Volumes -/

/-- The closed standard simplex, by inequalities. -/
def S (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The truncated simplex: the standard simplex with the corner at the origin cut off. -/
def C (n : ℕ) (l : ℝ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ l ≤ ∑ i, x i ∧ ∑ i, x i ≤ 1}

lemma volume_affine_image {n : ℕ} (a : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (L : Set (Fin n → ℝ)) :
    volume (a '' L) = ENNReal.ofReal |LinearMap.det (a.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|
      * volume L := by
  have : a '' L = (fun y => a 0 + y) '' ((a.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) '' L) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    have := a.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at this
    rw [this, add_comm]; rfl
  rw [this, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]

lemma volume_cube (n : ℕ) : volume (unitCube n) = 1 := by
  rw [unitCube, Real.volume_Icc_pi]; simp

lemma open_simplex {n : ℕ} {a b : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hab : a < b) :
    (interior {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ a ≤ ∑ i, x i ∧ ∑ i, x i < b}).Nonempty := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun _ => (a + b) / 2 / n, ?_⟩
  rw [mem_interior]
  refine ⟨{x | (∀ i, 0 < x i) ∧ a < ∑ i, x i ∧ ∑ i, x i < b}, ?_, ?_, ?_⟩
  · rintro x ⟨h1, h2, h3⟩; exact ⟨fun i => (h1 i).le, h2.le, h3⟩
  · have e : {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ a < ∑ i, x i ∧ ∑ i, x i < b}
        = (⋂ i, {x | 0 < x i}) ∩ ({x | a < ∑ i, x i} ∩ {x | ∑ i, x i < b}) := by
      ext x; simp
    rw [e]
    refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))
  · have : ∑ _i : Fin n, (a + b) / 2 / n = (a + b) / 2 := by
      simp; field_simp
    refine ⟨fun i => div_pos (by linarith) hn', ?_, ?_⟩ <;> rw [this] <;> linarith

lemma C_body {n : ℕ} (hn : 0 < n) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) : IsConvexBody (C n l) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨h1, h2, h3⟩ y ⟨k1, k2, k3⟩ s t hs ht hst
    have e : ∑ i, (s • x + t • y) i = s * ∑ i, x i + t * ∑ i, y i := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simpa using add_nonneg (mul_nonneg hs (h1 i)) (mul_nonneg ht (k1 i))
    · rw [e]; nlinarith
    · rw [e]; nlinarith
  · refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have e : C n l = (⋂ i, {x | 0 ≤ x i}) ∩ ({x | l ≤ ∑ i, x i} ∩ {x | ∑ i, x i ≤ 1}) := by
        ext x; simp [C]
      rw [e]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) continuous_const))
    · rintro x ⟨h1, _, h3⟩
      exact ⟨h1, fun i => (Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)).trans h3⟩
  · refine (open_simplex hn hl0 hl1).mono (interior_mono ?_)
    rintro x ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3.le⟩

lemma S_finite (n : ℕ) : volume (S n) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (t := unitCube n) ?_) (by rw [volume_cube]; simp)
  rintro x ⟨h1, h3⟩
  exact ⟨h1, fun i => (Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)).trans h3⟩

lemma C_lt_S {n : ℕ} (hn : 0 < n) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    volume (C n l) < volume (S n) := by
  set D : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ 0 ≤ ∑ i, x i ∧ ∑ i, x i < l} with hD
  have hDpos : 0 < volume D := Measure.measure_pos_of_nonempty_interior _
    (open_simplex hn le_rfl hl0)
  have hdis : Disjoint D (C n l) := by
    rw [Set.disjoint_left]; rintro x ⟨_, _, h⟩ ⟨_, h', _⟩; linarith
  have hsub : D ∪ C n l ⊆ S n := by
    rintro x (⟨h1, _, h⟩ | ⟨h1, _, h⟩)
    · exact ⟨h1, by linarith⟩
    · exact ⟨h1, h⟩
  have hm : MeasurableSet (C n l) := (C_body hn hl0.le hl1).2.1.isClosed.measurableSet
  have h1 := measure_mono (μ := volume) hsub
  rw [measure_union hdis hm] at h1
  have hCfin : volume (C n l) ≠ ⊤ := (C_body hn hl0.le hl1).2.1.measure_lt_top.ne
  calc volume (C n l) < volume D + volume (C n l) := by
        rw [add_comm]; exact ENNReal.lt_add_right hCfin hDpos.ne'
    _ ≤ _ := h1

/-- The vertices of the standard simplex. -/
def sv (n : ℕ) : Fin (n + 1) → (Fin n → ℝ) := Fin.cons 0 (fun i => Pi.single i 1)

lemma sv_indep (n : ℕ) : AffineIndependent ℝ (sv n) := by
  rw [affineIndependent_iff]
  intro s w hw hs i hi
  classical
  -- extend the weights by zero
  let w' : Fin (n + 1) → ℝ := fun i => if i ∈ s then w i else 0
  have e1 : ∑ i, w' i = 0 := by simpa [w', Finset.sum_ite_mem] using hw
  have e2 : ∑ i, w' i • sv n i = 0 := by
    simpa [w', Finset.sum_ite_mem, ite_smul] using hs
  have h1 : ∀ j : Fin n, w' j.succ = 0 := by
    intro j
    have := congrFun e2 j
    rw [Fin.sum_univ_succ] at this
    simpa [sv, Finset.sum_apply, Pi.single_apply] using this
  have h0 : w' 0 = 0 := by
    rw [Fin.sum_univ_succ] at e1; simpa [h1] using e1
  have h : w' i = 0 := by
    refine Fin.cases h0 h1 i
  simpa [w', hi] using h

lemma S_sub_hull (n : ℕ) : S n ⊆ convexHull ℝ (Set.range (sv n)) := by
  rintro x ⟨h1, h2⟩
  have hx : x = ∑ i, (Fin.cons (1 - ∑ i, x i) x : Fin (n + 1) → ℝ) i • sv n i := by
    rw [Fin.sum_univ_succ]
    ext j
    simp [sv, Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h2
    · simpa using h1 j
  · rw [Fin.sum_univ_succ]; simp

/-! ### The two estimates -/

lemma single_mem_C {n : ℕ} {l t : ℝ} (hl0 : 0 ≤ l) (hlt : l ≤ t) (ht : t ≤ 1) (j : Fin n) :
    (Pi.single j t : Fin n → ℝ) ∈ C n l := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · by_cases h : i = j
    · subst h; simpa using hl0.trans hlt
    · simp [h]
  · simpa using hlt
  · simpa using ht

/-- An affine map sending the truncated simplex into the unit cube has determinant `≤ F`. -/
lemma det_le {n : ℕ} (hn : 0 < n) {l F h : ℝ} (hh : 0 ≤ h) (hhF : h ≤ (1 - l) * F)
    (hl0 : 0 ≤ l) (hl : l ≤ 1)
    (HF : ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i, ZOv (M i)) → |M.det| ≤ F)
    (Hh : ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i, ZOv (M i)) → (∃ i, ∀ j, M i j = 1) →
      |M.det| ≤ h)
    (a : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (ha : a '' C n l ⊆ unitCube n) :
    |LinearMap.det (a.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| ≤ F := by
  rw [← LinearMap.det_toMatrix']
  refine rows_bound hn hh hhF hl HF Hh _ (fun i => ?_)
  set f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (a.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hf
  have hM : ∀ j, LinearMap.toMatrix' f i j = f (Pi.single j 1) i := fun j => by
    rw [LinearMap.toMatrix'_apply]
  have hs : ∀ (j : Fin n) (t : ℝ), f (Pi.single j t) i = t * f (Pi.single j 1) i := by
    intro j t
    have : (Pi.single j t : Fin n → ℝ) = t • Pi.single j 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul]; rfl
  have hw : ∀ p ∈ C n l, ∀ q ∈ C n l, f p i - f q i ≤ 1 := by
    intro p hp q hq
    have hp' := (ha ⟨p, hp, rfl⟩).2 i
    have hq' := (ha ⟨q, hq, rfl⟩).1 i
    have e : ∀ x, a x = f x + a 0 := fun x => by
      have := a.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at this
      exact this
    rw [e] at hp' hq'
    simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply] at hp' hq'
    linarith
  intro j k
  have m1 := fun j : Fin n => single_mem_C (t := 1) hl0 hl le_rfl j
  have m2 := fun j : Fin n => single_mem_C (t := l) hl0 le_rfl hl j
  rw [hM, hM]
  refine ⟨hw _ (m1 j) _ (m1 k), ?_, ?_⟩
  · have := hw _ (m1 j) _ (m2 k); rwa [hs k l] at this
  · have := hw _ (m2 j) _ (m1 k); rwa [hs j l] at this

/-- Failure in every dimension `n ≥ 3`: some convex body `C` has `vr(P, C) > vr(P, T)`. -/
theorem exists_worse {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : Set (Fin n → ℝ), IsConvexBody C ∧
      vr (unitCube n) (convexHull ℝ (Set.range (sv n))) < vr (unitCube n) C := by
  classical
  have hn0 : 0 < n := by omega
  -- a 0/1 matrix of largest determinant
  obtain ⟨A, hA, hAmax⟩ : ∃ A : Matrix (Fin n) (Fin n) ℤ, ZO A ∧
      ∀ B : Matrix (Fin n) (Fin n) ℤ, ZO B → |B.det| ≤ |A.det| := by
    have hfin : {A : Matrix (Fin n) (Fin n) ℤ | ZO A}.Finite := by
      refine (Set.Finite.pi' (fun _ : Fin n => Set.Finite.pi' (fun _ : Fin n =>
        Set.toFinite ({0, 1} : Set ℤ)))).subset ?_
      intro A hA i j
      simpa using hA i j
    obtain ⟨A, hA, h⟩ := hfin.exists_maximalFor (fun A => |A.det|) _
      ⟨0, fun i j => Or.inl rfl⟩
    exact ⟨A, hA, fun B hB => (le_total _ _).elim id (fun h' => h hB h')⟩
  have hF : 0 < |A.det| := by
    refine lt_of_lt_of_le (by simp) (hAmax 1 (fun i j => ?_))
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  set F : ℤ := |A.det| with hFdef
  have hones := ones_row_lt hn hF hAmax
  have hF1 : 1 < F := by
    refine lt_of_le_of_lt ?_ (hones ((1 : Matrix (Fin n) (Fin n) ℤ).updateRow ⟨0, hn0⟩ (fun _ => 1))
      (ZO.updateRow (fun i j => by by_cases h : i = j <;> simp [h, Matrix.one_apply]) _
        (fun _ => Or.inr rfl)) ⟨0, hn0⟩ (fun j => by simp))
    rw [det_updateRow_eq]; simp [Matrix.one_apply]
  have hFR : (1 : ℝ) < F := by exact_mod_cast hF1
  have hFR0 : (0 : ℝ) < F := by linarith
  let l : ℝ := 1 / F
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [div_lt_one hFR0]; exact hFR
  have hhF : (F : ℝ) - 1 ≤ (1 - l) * F := by
    have : l * F = 1 := by simp only [l]; field_simp
    linarith [this, sub_mul 1 l (F : ℝ)]
  have HF : ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i, ZOv (M i)) → |M.det| ≤ F := by
    intro M hM
    obtain ⟨B, hB, _, hd⟩ := exists_int M hM
    rw [← hd]; exact_mod_cast hAmax B hB
  have Hh : ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i, ZOv (M i)) → (∃ i, ∀ j, M i j = 1) →
      |M.det| ≤ (F : ℝ) - 1 := by
    rintro M hM ⟨i, hi⟩
    obtain ⟨B, hB, he, hd⟩ := exists_int M hM
    have := hones B hB i (fun j => by have := he i j; rw [hi j] at this; exact_mod_cast this)
    rw [← hd]
    have h2 : |B.det| ≤ F - 1 := by omega
    exact_mod_cast h2
  refine ⟨C n l, C_body hn0 hl0.le hl1, ?_⟩
  -- upper bound for the simplex
  let AR : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hARd : AR.det = (A.det : ℝ) := (Int.cast_det A).symm
  have hAdet : A.det ≠ 0 := by intro h; rw [hFdef, h] at hF; simp at hF
  have hunit : IsUnit AR.det := by
    rw [hARd]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hAdet)
  let f : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofIsUnitDet (f := Matrix.toLin' AR) (v := Pi.basisFun ℝ (Fin n))
      (v' := Pi.basisFun ℝ (Fin n)) (by
        rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']; exact hunit)
  have hfa : ∀ x, f x = AR.mulVec x := fun x => rfl
  have hfl : (f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = Matrix.toLin' AR := by
    ext x; rfl
  let a : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) := f.toAffineEquiv
  have hdeta : |LinearMap.det (a.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = F := by
    have : (a.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = Matrix.toLin' AR := hfl
    rw [this, LinearMap.det_toLin', hARd, hFdef]; push_cast; rfl
  have hent : ∀ i j, 0 ≤ AR i j ∧ AR i j ≤ 1 := by
    intro i j
    rcases hA i j with h | h <;> simp [AR, h]
  have hsub : a '' (convexHull ℝ (Set.range (sv n))) ⊆ unitCube n := by
    rw [Set.image_subset_iff]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      change f (sv n i) ∈ unitCube n
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [sv, unitCube]
      · rw [hfa]
        have : AR.mulVec (sv n j.succ) = fun i => AR i j := by
          ext i; simp [sv]
        rw [this]
        exact ⟨fun i => (hent i j).1, fun i => (hent i j).2⟩
    · exact (convex_Icc (0 : Fin n → ℝ) 1).affine_preimage (a : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
  have hup : vr (unitCube n) (convexHull ℝ (Set.range (sv n)))
      ≤ (1 / (ENNReal.ofReal F * volume (S n))) ^ (1 / (n : ℝ)) := by
    refine (iInf₂_le a hsub).trans ?_
    rw [volume_affine_image, volume_cube, hdeta]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    exact ENNReal.div_le_div_left (mul_le_mul_right (measure_mono (S_sub_hull n)) _) _
  have hlow : (1 / (ENNReal.ofReal F * volume (C n l))) ^ (1 / (n : ℝ)) ≤ vr (unitCube n) (C n l) := by
    refine le_iInf₂ fun b hb => ?_
    rw [volume_affine_image, volume_cube]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine ENNReal.div_le_div_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
    exact det_le hn0 (by linarith) hhF hl0.le hl1.le HF Hh b hb
  refine lt_of_le_of_lt hup (lt_of_lt_of_le ?_ hlow)
  refine ENNReal.rpow_lt_rpow ?_ (by positivity)
  have hO : ENNReal.ofReal (F : ℝ) ≠ 0 := by simpa using hF
  rw [one_div, one_div, ENNReal.inv_lt_inv]
  exact ENNReal.mul_lt_mul_right hO ENNReal.ofReal_ne_top (C_lt_S hn0 hl0 hl1)

/-- The answer to Problem 37 is negative in every dimension `n ≥ 3`. -/
theorem not_extremal_of_three_le {n : ℕ} (hn : 3 ≤ n) : ¬ SimplexIsExtremal n := by
  intro H
  obtain ⟨C, hC, hlt⟩ := exists_worse hn
  have hP : IsParallelotope (unitCube n) := ⟨AffineEquiv.refl ℝ _, by simp⟩
  have := (H (unitCube n) _ hP ⟨sv n, sv_indep n, rfl⟩).2 ⟨C, hC, rfl⟩
  exact absurd this (not_le.2 hlt)

theorem solution : ¬ Statement := fun H =>
  not_extremal_of_three_le (le_refl 3) (H 3 (by norm_num))

end Swarm
