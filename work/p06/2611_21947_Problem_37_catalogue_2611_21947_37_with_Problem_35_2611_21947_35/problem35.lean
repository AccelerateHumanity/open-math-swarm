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

/-- Problem 35 of "Banach-Mazur distance and related methods of comparing convex bodies"
(arXiv:2611.21947), "Is it equal to 3?", read as an assertion: every convex body `C ⊂ ℝ^3` is
contained in a parallelepiped `P'` with `vol P' ≤ 3 vol C`.  (The constant cannot be smaller than
`3`, as is shown by the tetrahedron; that part is not in question.) -/
def Statement : Prop :=
  ∀ C : Set (Fin 3 → ℝ), IsConvexBody C →
    ∃ P : Set (Fin 3 → ℝ), IsParallelotope P ∧ C ⊆ P ∧ volume P ≤ 3 * volume C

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

/-- The simplex `{x ≥ 0, ∑ x ≤ t}`. -/
def St (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t}

lemma St_closed (n : ℕ) (t : ℝ) : IsClosed (St n t) := by
  have e : St n t = (⋂ i, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ t} := by ext x; simp [St]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma volume_St (n : ℕ) : ∀ t : ℝ, 0 ≤ t →
    volume (St n t) = ENNReal.ofReal (t ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro t ht
    have : St 0 t = Set.univ := by ext x; simp [St, ht]
    rw [this, volume_pi, Measure.pi_univ]; simp
  | succ n ih =>
    intro t ht
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← hmp.measure_preimage_equiv, Measure.volume_eq_prod,
      Measure.prod_apply ((MeasurableEquiv.measurable _) (St_closed (n + 1) t).measurableSet)]
    have hsl : ∀ s : ℝ, volume (Prod.mk s ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' St (n + 1) t))
        = (Set.Icc 0 t).indicator (fun s => ENNReal.ofReal ((t - s) ^ n / n.factorial)) s := by
      intro s
      have e : (Prod.mk s ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' St (n + 1) t))
          = {y : Fin n → ℝ | 0 ≤ s ∧ y ∈ St n (t - s)} := by
        ext y
        simp only [St, Set.mem_preimage, Set.mem_ofPred_eq,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv_apply,
          Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by linarith⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by linarith⟩
      rw [e]
      by_cases h : s ∈ Set.Icc 0 t
      · rw [Set.indicator_of_mem h, ← ih (t - s) (by linarith [h.2])]
        congr 1; ext y; simp [h.1]
      · rw [Set.indicator_of_notMem h]
        have : {y : Fin n → ℝ | 0 ≤ s ∧ y ∈ St n (t - s)} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, h3⟩
          have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => h2 i)
          exact h ⟨h1, by linarith⟩
        rw [this, measure_empty]
    simp_rw [hsl]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_comp_sub_left (fun s => s ^ n / (n.factorial : ℝ)) t]
      simp only [sub_self, sub_zero, intervalIntegral.integral_div, integral_pow]
      rw [Nat.factorial_succ]; push_cast
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp; simp
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have : 0 ≤ t - s := by linarith [hs.2]
      simp only [Pi.zero_apply]; positivity

/-- The counterexample has volume at most `7/48` (in fact equal). -/
lemma volume_C : volume (C 3 (1 / 2)) ≤ ENNReal.ofReal (7 / 48) := by
  have hC := C_body (n := 3) (by norm_num) (l := 1 / 2) (by norm_num) (by norm_num)
  have hfin : volume (C 3 (1 / 2)) ≠ ⊤ := hC.2.1.measure_lt_top.ne
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 → (volume (C 3 (1 / 2))).toReal ≤ (1 - t ^ 3) / 6 := by
    intro t ht0 ht
    have hdis : Disjoint (St 3 t) (C 3 (1 / 2)) := by
      rw [Set.disjoint_left]; rintro x ⟨_, h⟩ ⟨_, h', _⟩; linarith
    have hsub : St 3 t ∪ C 3 (1 / 2) ⊆ St 3 1 := by
      rintro x (⟨h1, h⟩ | ⟨h1, _, h⟩)
      · exact ⟨h1, by linarith⟩
      · exact ⟨h1, h⟩
    have h1 := measure_mono (μ := volume) hsub
    rw [measure_union hdis hC.2.1.isClosed.measurableSet, volume_St 3 t ht0,
      volume_St 3 1 zero_le_one, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    norm_num [Nat.factorial] at h1
    linarith
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlim : Filter.Tendsto (fun t : ℝ => (1 - t ^ 3) / 6) (nhdsWithin (1 / 2) (Set.Iio (1 / 2)))
      (nhds ((1 - (1 / 2 : ℝ) ^ 3) / 6)) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (b := (volume (C 3 (1 / 2))).toReal) (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    exact key t ht.1.le ht.2)
  norm_num at this ⊢
  exact this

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

/-- A 0/1 matrix of order 3 has determinant at most 2 in absolute value. -/
lemma det3 (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : ∀ i, ZOv (M i)) : |M.det| ≤ 2 := by
  rw [Matrix.det_fin_three]
  rcases hM 0 0 with h1 | h1 <;> rcases hM 0 1 with h2 | h2 <;> rcases hM 0 2 with h3 | h3 <;>
  rcases hM 1 0 with h4 | h4 <;> rcases hM 1 1 with h5 | h5 <;> rcases hM 1 2 with h6 | h6 <;>
  rw [h1, h2, h3, h4, h5, h6] <;>
  rcases hM 2 0 with h7 | h7 <;> rcases hM 2 1 with h8 | h8 <;> rcases hM 2 2 with h9 | h9 <;>
  rw [h7, h8, h9] <;> norm_num [abs_le]

/-- With an all-ones row the determinant is at most 1 in absolute value. -/
lemma det3_ones (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : ∀ i, ZOv (M i))
    (h : ∃ i, ∀ j, M i j = 1) : |M.det| ≤ 1 := by
  obtain ⟨i, hi⟩ := h
  rw [Matrix.det_fin_three]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi
  · rw [hi 0, hi 1, hi 2]
    rcases hM 1 0 with h4 | h4 <;> rcases hM 1 1 with h5 | h5 <;> rcases hM 1 2 with h6 | h6 <;>
    rcases hM 2 0 with h7 | h7 <;> rcases hM 2 1 with h8 | h8 <;> rcases hM 2 2 with h9 | h9 <;>
    rw [h4, h5, h6, h7, h8, h9] <;> norm_num [abs_le]
  · rw [hi 0, hi 1, hi 2]
    rcases hM 0 0 with h4 | h4 <;> rcases hM 0 1 with h5 | h5 <;> rcases hM 0 2 with h6 | h6 <;>
    rcases hM 2 0 with h7 | h7 <;> rcases hM 2 1 with h8 | h8 <;> rcases hM 2 2 with h9 | h9 <;>
    rw [h4, h5, h6, h7, h8, h9] <;> norm_num [abs_le]
  · rw [hi 0, hi 1, hi 2]
    rcases hM 0 0 with h4 | h4 <;> rcases hM 0 1 with h5 | h5 <;> rcases hM 0 2 with h6 | h6 <;>
    rcases hM 1 0 with h7 | h7 <;> rcases hM 1 1 with h8 | h8 <;> rcases hM 1 2 with h9 | h9 <;>
    rw [h4, h5, h6, h7, h8, h9] <;> norm_num [abs_le]

/-- There is a convex body in `ℝ^3` all of whose circumscribed parallelepipeds have volume at
least `24/7` times its own volume. -/
theorem exists_24_7 : ∃ C : Set (Fin 3 → ℝ), IsConvexBody C ∧
    ∀ P : Set (Fin 3 → ℝ), IsParallelotope P → C ⊆ P →
      ENNReal.ofReal (24 / 7) * volume C ≤ volume P := by
  refine ⟨C 3 (1 / 2), C_body (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rintro _ ⟨a, rfl⟩ hP
  have hb : a.symm '' C 3 (1 / 2) ⊆ unitCube 3 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hP hx
    rw [← hyx, AffineEquiv.symm_apply_apply]; exact hy
  have hd := det_le (n := 3) (F := 2) (h := 1) (l := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) det3 det3_ones a.symm hb
  have hmul : LinearMap.det (a.linear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) *
      LinearMap.det (a.symm.linear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = 1 := by
    rw [← LinearMap.det_comp]
    have : (a.linear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ∘ₗ
        (a.symm.linear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      exact a.linear.apply_symm_apply x
    rw [this, LinearMap.det_id]
  have hhalf : 1 / 2 ≤ |LinearMap.det (a.linear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| := by
    have h := congrArg abs hmul
    rw [abs_mul, abs_one] at h
    nlinarith [abs_nonneg (LinearMap.det (a.linear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))]
  rw [volume_affine_image, volume_cube, mul_one]
  calc ENNReal.ofReal (24 / 7) * volume (C 3 (1 / 2))
      ≤ ENNReal.ofReal (24 / 7) * ENNReal.ofReal (7 / 48) := by gcongr; exact volume_C
    _ = ENNReal.ofReal (1 / 2) := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal hhalf

theorem solution : ¬ Statement := by
  intro H
  obtain ⟨C, hC, h⟩ := exists_24_7
  obtain ⟨P, hP, hCP, hle⟩ := H C hC
  have h1 := (h P hP hCP).trans hle
  have hpos : volume C ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hC.2.2).ne'
  have hfin : volume C ≠ ⊤ := hC.2.1.measure_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left hpos hfin).1 h1
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  norm_num at h2

end Swarm
