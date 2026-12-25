import Mathlib

namespace Swarm

open scoped RealInnerProductSpace

/-- `hdist A` is `d(A) = sup_{x ∈ conv A} inf_{y ∈ A} ‖x - y‖`, the Hausdorff distance from `A`
to its convex hull (Euclidean norm). -/
noncomputable def hdist {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x => Metric.infDist x A) '' convexHull ℝ A)

/-- `avg k A` is the Minkowski average `A(k) = (A + ... + A) / k` with `k` summands. -/
def avg {n : ℕ} (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ a : Fin k → EuclideanSpace ℝ (Fin n), (∀ i, a i ∈ A) ∧ x = (k : ℝ)⁻¹ • ∑ i, a i}

/-- The question after Theorem 1.4 of P. van Hintum, "The sharp threshold for Hausdorff
convexification under Minkowski addition" (arXiv:2606.10815), answered positively:
for every `n ≥ 2` and every nonempty compact `A ⊆ ℝⁿ`, `d(A(n)) ≤ (1 - 1/n) d(A)`. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty → IsCompact A →
    hdist (avg n A) ≤ (1 - 1 / (n : ℝ)) * hdist A

/-- Moving along a direction with a negative coordinate until a first coordinate vanishes. -/
lemma exists_step {ι : Type*} [Fintype ι] {y g : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hg : ∃ i, g i < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ y i + t * g i) ∧ ∃ i, y i + t * g i = 0 := by
  classical
  have hne : (Finset.univ.filter (fun i => g i < 0)).Nonempty := by
    obtain ⟨i, hi⟩ := hg
    exact ⟨i, by simpa using hi⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i => y i / (- g i)) hne
  have hgi : g i < 0 := by simpa using hi
  have ht : 0 ≤ y i / (- g i) := div_nonneg (hy i) (by linarith)
  refine ⟨y i / (- g i), ht, ?_, i, ?_⟩
  · intro j
    by_cases hj : g j < 0
    · have h1 := hmin j (by simpa using hj)
      have h2 : y i / (- g i) * (- g j) ≤ y j := (le_div_iff₀ (by linarith)).1 h1
      linarith
    · have := mul_nonneg ht (not_lt.1 hj)
      linarith [hy j]
  · have : g i ≠ 0 := hgi.ne
    field_simp
    ring

/-- Any `n + 2` points of `ℝⁿ` are affinely dependent. -/
lemma exists_relation {n : ℕ} (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n)) :
    ∃ (g : Fin (n + 1) → ℝ) (δ : ℝ), δ + ∑ i, g i = 0 ∧ δ • e + ∑ i, g i • a i = 0 ∧ 0 ≤ δ ∧
      ∃ i, g i < 0 := by
  classical
  let p : Fin (n + 2) → EuclideanSpace ℝ (Fin n) := Fin.cons e a
  have hdep : ¬ AffineIndependent ℝ p := by
    intro h
    have h1 := h.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
    simp only [Fintype.card_fin, finrank_euclideanSpace] at h1 h2
    omega
  rw [affineIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨s, r, hs, hrel, i, his, hi⟩ := hdep
  -- the relation, extended by zero, up to a sign
  obtain ⟨q, q1, q2, q3, q4⟩ : ∃ q : Fin (n + 2) → ℝ, ∑ j, q j = 0 ∧ ∑ j, q j • p j = 0 ∧
      (∃ j, q j ≠ 0) ∧ 0 ≤ q 0 := by
    let q : Fin (n + 2) → ℝ := fun j => if j ∈ s then r j else 0
    have q1 : ∑ j, q j = 0 := by simpa [q, Finset.sum_ite_mem] using hs
    have q2 : ∑ j, q j • p j = 0 := by
      simpa [q, ite_smul, Finset.sum_ite_mem] using hrel
    have q3 : q i ≠ 0 := by simpa [q, his] using hi
    rcases le_total 0 (q 0) with h | h
    · exact ⟨q, q1, q2, ⟨i, q3⟩, h⟩
    · exact ⟨fun j => - q j, by simp [q1], by simp [neg_smul, q2], ⟨i, by simpa using q3⟩,
        by linarith⟩
  rw [Fin.sum_univ_succ] at q1 q2
  refine ⟨fun i => q i.succ, q 0, q1, by simpa [p] using q2, q4, ?_⟩
  by_contra hc
  push Not at hc
  have h0 : 0 ≤ ∑ i : Fin (n + 1), q i.succ := Finset.sum_nonneg fun i _ => hc i
  have h1 : ∑ i : Fin (n + 1), q i.succ = 0 := by linarith
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i).1 h1
  obtain ⟨j, hj⟩ := q3
  refine hj ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · linarith
  · exact h2 i (Finset.mem_univ _)

/-- Carathéodory's theorem in `ℝⁿ`, in the form with exactly `n + 1` (possibly equal) points. -/
lemma caratheodory {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ A) :
    ∃ (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (w : Fin (n + 1) → ℝ), (∀ i, a i ∈ A) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • a i = x := by
  obtain ⟨ι, _, z, w, hz, hind, hw, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (n + 1)) := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    simp only [Fintype.card_fin, finrank_euclideanSpace] at h1 h2 ⊢
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨p0, hp0⟩ : A.Nonempty := convexHull_nonempty_iff.1 ⟨x, hx⟩
  let z' : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := Function.extend f z (fun _ => p0)
  let w' : Fin (n + 1) → ℝ := Function.extend f w (fun _ => 0)
  have hzf : ∀ i, z' (f i) = z i := fun i => f.injective.extend_apply _ _ _
  have hwf : ∀ i, w' (f i) = w i := fun i => f.injective.extend_apply _ _ _
  have hw0 : ∀ j, j ∉ Set.range f → w' j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ (by simpa using hj)
  refine ⟨z', w', ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      rw [hzf]; exact hz ⟨i, rfl⟩
    · have : z' j = p0 := Function.extend_apply' _ _ _ (by simpa using hj)
      rw [this]; exact hp0
  · intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      rw [hwf]; exact (hw i).le
    · rw [hw0 j hj]
  · rw [← hsum]
    exact (Fintype.sum_of_injective f f.injective w w' hw0 (fun i => (hwf i).symm)).symm
  · rw [← hcomb]
    exact (Fintype.sum_of_injective f f.injective (fun i => w i • z i) (fun j => w' j • z' j)
      (fun j hj => by simp [hw0 j hj]) (fun i => by simp [hwf, hzf])).symm

/-- Twice the sum of the inner products `⟨a i - x, a j - x⟩` over pairs `i < j`. -/
noncomputable def phi {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖∑ i, (a i - x)‖ ^ 2 - ∑ i, ‖a i - x‖ ^ 2

lemma sum_update {n : ℕ} {M : Type*} [AddCommGroup M] (f : Fin (n + 1) → M) (i : Fin (n + 1))
    (v : M) : ∑ j, Function.update f i v j = ∑ j, f j - f i + v := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ f (Finset.mem_univ i)]
  abel

/-- If `S - n x` (`S` the sum of the points) is strictly closer to `e` than to `a i`, then
replacing `a i` by `e` strictly increases `phi`. -/
lemma phi_lt {n : ℕ} {x e : EuclideanSpace ℝ (Fin n)}
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} {i : Fin (n + 1)}
    (h : ‖∑ j, (a j - x) - (e - x)‖ < ‖∑ j, (a j - x) - (a i - x)‖) :
    phi x a < phi x (Function.update a i e) := by
  have h1 : ‖∑ j, (a j - x) - (e - x)‖ ^ 2 < ‖∑ j, (a j - x) - (a i - x)‖ ^ 2 :=
    pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  have e1 : ∑ j, (Function.update a i e j - x) = ∑ j, (a j - x) - (a i - x) + (e - x) := by
    rw [← sum_update (fun j => a j - x) i (e - x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have e2 : ∑ j, ‖Function.update a i e j - x‖ ^ 2
      = ∑ j, ‖a j - x‖ ^ 2 - ‖a i - x‖ ^ 2 + ‖e - x‖ ^ 2 := by
    rw [← sum_update (fun j => ‖a j - x‖ ^ 2) i (‖e - x‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  unfold phi
  rw [e1, e2]
  generalize ∑ j, (a j - x) = S at *
  generalize a i - x = p at *
  generalize e - x = q at *
  have h2 : 0 ≤ ‖q - p‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h1 h2
  rw [norm_sub_sq_real] at h1
  rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_left]
  rw [real_inner_comm] at h2
  linarith

/-- Main step: if every point of `conv A` is within `D` of `A`, then for every `x ∈ conv A` some
sum of `n` points of `A` is within `(n - 1) D` of `n x`. -/
lemma main_step {n : ℕ} (hn : 2 ≤ n) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A)
    {D : ℝ} (hD : ∀ y ∈ convexHull ℝ A, ∃ s ∈ A, ‖y - s‖ ≤ D) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ A) :
    ∃ b : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, b i ∈ A) ∧
      ‖∑ i, b i - (n : ℝ) • x‖ ≤ ((n : ℝ) - 1) * D := by
  classical
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD0 : 0 ≤ D := by
    obtain ⟨s, -, h⟩ := hD x hx
    exact (norm_nonneg _).trans h
  by_contra hcon
  push Not at hcon
  -- the compact set of weighted families representing `x`
  let K : Set ((Fin (n + 1) → EuclideanSpace ℝ (Fin n)) × (Fin (n + 1) → ℝ)) :=
    ((Set.univ.pi fun _ => A) ×ˢ stdSimplex ℝ (Fin (n + 1))) ∩ {t | ∑ i, t.2 i • t.1 i = x}
  have hK : IsCompact K :=
    ((isCompact_univ_pi fun _ => hA).prod (isCompact_stdSimplex ℝ _)).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hKne : K.Nonempty := by
    obtain ⟨a, w, h1, h2, h3, h4⟩ := caratheodory hx
    exact ⟨(a, w), ⟨fun i _ => h1 i, h2, h3⟩, h4⟩
  have hcont : Continuous (fun t : (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) ×
      (Fin (n + 1) → ℝ) => phi x t.1) := by
    unfold phi; fun_prop
  obtain ⟨⟨a, w⟩, ⟨⟨ha', hw, hs⟩, hxx⟩, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  have ha : ∀ i, a i ∈ A := fun i => ha' i (Set.mem_univ i)
  change ∀ i, 0 ≤ w i at hw
  change ∑ i, w i = 1 at hs
  change ∑ i, w i • a i = x at hxx
  -- all weights are smaller than `1 / n`
  have hlt : ∀ i, (n : ℝ) * w i < 1 := by
    intro i
    by_contra hi
    push Not at hi
    have hn1 : (0 : ℝ) < n - 1 := by linarith
    let c : Fin (n + 1) → ℝ := Function.update (fun j => n * w j) i (n * w i - 1)
    have hc : ∀ j, 0 ≤ ((n : ℝ) - 1)⁻¹ * c j := by
      intro j
      refine mul_nonneg (inv_nonneg.2 hn1.le) ?_
      by_cases hj : j = i
      · subst hj; simp [c]; linarith
      · simp only [c, Function.update_of_ne hj]
        exact mul_nonneg (by linarith) (hw j)
    have hc1 : ∑ j, ((n : ℝ) - 1)⁻¹ * c j = 1 := by
      rw [← Finset.mul_sum, sum_update, ← Finset.mul_sum, hs]
      field_simp
      ring
    have hz := (convex_convexHull ℝ A).sum_mem (t := Finset.univ) (fun j _ => hc j) hc1
      (fun j _ => subset_convexHull ℝ A (ha j))
    have hzx : ((n : ℝ) - 1) • ∑ j, (((n : ℝ) - 1)⁻¹ * c j) • a j = (n : ℝ) • x - a i := by
      have h1 : ∀ j, c j • a j
          = Function.update (fun j => ((n : ℝ) * w j) • a j) i ((n * w i - 1) • a i) j := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [c]
        · simp [c, hj]
      simp only [mul_smul, ← Finset.smul_sum]
      rw [smul_inv_smul₀ hn1.ne']
      simp only [h1]
      rw [sum_update, ← hxx, Finset.smul_sum]
      simp only [mul_smul, sub_smul, one_smul]
      abel
    obtain ⟨s, hsA, hle⟩ := hD _ hz
    generalize ∑ j, (((n : ℝ) - 1)⁻¹ * c j) • a j = z at *
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 := hcon (Fin.cons (a i) fun _ => s) (by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using ha i
      · simpa using hsA)
    have h3 : ∑ j, (Fin.cons (a i) (fun _ => s) : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) j
        - ((m + 1 : ℕ) : ℝ) • x = (-(((m + 1 : ℕ) : ℝ) - 1)) • (z - s) := by
      have h4 : ((m + 1 : ℕ) : ℝ) • x = (((m + 1 : ℕ) : ℝ) - 1) • z + a i := by
        rw [hzx]; abel
      rw [h4, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      push_cast
      module
    rw [h3, norm_smul, norm_neg, Real.norm_of_nonneg hn1.le] at h2
    exact absurd (mul_le_mul_of_nonneg_left hle hn1.le) (not_le.2 h2)
  -- hence `z = ∑ a i - n x` is in the hull
  have hz : ∑ i, a i - (n : ℝ) • x ∈ convexHull ℝ A := by
    have h := (convex_convexHull ℝ A).sum_mem (t := Finset.univ) (w := fun i => 1 - n * w i)
      (z := a) (fun i _ => by linarith [hlt i])
      (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]; simp)
      (fun j _ => subset_convexHull ℝ A (ha j))
    have e : ∑ i, a i - (n : ℝ) • x = ∑ i, (1 - (n : ℝ) * w i) • a i := by
      rw [← hxx]
      simp only [sub_smul, one_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
    rw [e]; exact h
  obtain ⟨e, he, hze⟩ := hD _ hz
  have hsumx : ∑ j, (a j - x) = ∑ j, a j - (n : ℝ) • x - x := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    module
  -- every vertex is farther from `z` than `e`
  have hfar : ∀ i, ‖∑ j, (a j - x) - (e - x)‖ < ‖∑ j, (a j - x) - (a i - x)‖ := by
    intro i
    have h1 := hcon (fun j => a (i.succAbove j)) (fun j => ha _)
    have h2 : ∑ j, (a j - x) - (a i - x) = ∑ j, a (i.succAbove j) - (n : ℝ) • x := by
      rw [hsumx, Fin.sum_univ_succAbove a i]; abel
    have h3 : ∑ j, (a j - x) - (e - x) = ∑ i, a i - (n : ℝ) • x - e := by
      rw [hsumx]; abel
    rw [h2, h3]
    nlinarith
  -- exchange one vertex for `e`
  obtain ⟨g, δ, r1, r2, hδ, hneg⟩ := exists_relation a e
  obtain ⟨t, ht, hpos, i, hi⟩ := exists_step hw hneg
  have hmem : (Function.update a i e, Function.update (fun j => w j + t * g j) i (t * δ)) ∈ K := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro j _
      by_cases hj : j = i
      · subst hj; simpa using he
      · simpa [hj] using ha j
    · intro j
      by_cases hj : j = i
      · subst hj; simpa using mul_nonneg ht hδ
      · simpa [hj] using hpos j
    · change ∑ j, Function.update (fun j => w j + t * g j) i (t * δ) j = 1
      rw [sum_update, hi, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      linear_combination t * r1
    · change ∑ j, Function.update (fun j => w j + t * g j) i (t * δ) j • Function.update a i e j = x
      have h1 : ∀ j, Function.update (fun j => w j + t * g j) i (t * δ) j • Function.update a i e j
          = Function.update (fun j => (w j + t * g j) • a j) i ((t * δ) • e) j := by
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      simp only [h1]
      rw [sum_update, hi, zero_smul, sub_zero]
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [hxx, add_assoc, ← smul_add, add_comm (∑ i, g i • a i), r2, smul_zero, add_zero]
  have h1 := isMaxOn_iff.1 hmax _ hmem
  exact absurd (phi_lt (hfar i)) (not_lt.2 h1)

lemma bddAbove_hdist {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) :
    BddAbove ((fun x => Metric.infDist x A) '' convexHull ℝ A) := by
  have hb : Bornology.IsBounded (convexHull ℝ A) := isBounded_convexHull.2 hA.isBounded
  refine ⟨Metric.diam (convexHull ℝ A), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨p, hp⟩ : A.Nonempty := convexHull_nonempty_iff.1 ⟨y, hy⟩
  exact (Metric.infDist_le_dist_of_mem hp).trans
    (Metric.dist_le_diam_of_mem hb hy (subset_convexHull ℝ A hp))

theorem solution : Statement := by
  intro n hn A hne hA
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hD : ∀ y ∈ convexHull ℝ A, ∃ s ∈ A, ‖y - s‖ ≤ hdist A := by
    intro y hy
    obtain ⟨s, hs, h⟩ := hA.exists_infDist_eq_dist hne y
    refine ⟨s, hs, ?_⟩
    rw [← dist_eq_norm, ← h]
    exact le_csSup (bddAbove_hdist hA) ⟨y, hy, rfl⟩
  have hsub : avg n A ⊆ convexHull ℝ A := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Finset.smul_sum]
    exact (convex_convexHull ℝ A).sum_mem (fun _ _ => by positivity) (by simp [hn0])
      (fun i _ => subset_convexHull ℝ A (ha i))
  have hne2 : (avg n A).Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨_, fun _ => p, fun _ => hp, rfl⟩
  apply csSup_le ((convexHull_nonempty_iff.2 hne2).image _)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ convexHull ℝ A := convexHull_min hsub (convex_convexHull ℝ A) hx
  obtain ⟨b, hb, h⟩ := main_step hn hA hD hx'
  have hmem : (n : ℝ)⁻¹ • ∑ i, b i ∈ avg n A := ⟨b, hb, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  have e : x - (n : ℝ)⁻¹ • ∑ i, b i = (-(n : ℝ)⁻¹) • (∑ i, b i - (n : ℝ) • x) := by
    rw [smul_sub, neg_smul, neg_smul, inv_smul_smul₀ hn0]; abel
  rw [dist_eq_norm, e, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  calc (n : ℝ)⁻¹ * ‖∑ i, b i - (n : ℝ) • x‖ ≤ (n : ℝ)⁻¹ * (((n : ℝ) - 1) * hdist A) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (1 - 1 / (n : ℝ)) * hdist A := by field_simp

end Swarm
