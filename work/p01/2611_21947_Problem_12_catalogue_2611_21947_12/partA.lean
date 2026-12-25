import Mathlib

open Set Metric Topology Filter

namespace Swarm

/-! ### Separation from a flag -/

lemma sep {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (L : Submodule ℝ W) (h : W →L[ℝ] ℝ) (hL : ∀ x ∈ L, h x = 0) {U : Set W} (hU : IsCompact U)
    (hne : U.Nonempty) (hpos : ∀ u ∈ U, 0 < h u) :
    ∃ u ∈ U, ∀ U' ⊆ U, IsCompact U' → (∀ y ∈ U', y ∉ L ⊔ Submodule.span ℝ {u}) →
      ∃ g : W →L[ℝ] ℝ, (∀ x ∈ L ⊔ Submodule.span ℝ {u}, g x = 0) ∧ ∀ y ∈ U', 0 < g y := by
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
  have hq' : ∀ x ∈ L, (q x : W) = x := fun x hx => by
    have := LinearMap.congr_fun hq ⟨x, hx⟩
    exact congrArg Subtype.val this
  let π : W →ₗ[ℝ] W := LinearMap.id - L.subtype ∘ₗ q
  have hπ : ∀ x, π x = x - (q x : W) := fun x => rfl
  have hπL : ∀ x ∈ L, π x = 0 := fun x hx => by rw [hπ, hq' x hx, sub_self]
  have hhπ : ∀ x, h (π x) = h x := fun x => by
    rw [hπ, map_sub, hL _ (q x).2, sub_zero]
  have hπc : Continuous π := π.continuous_of_finiteDimensional
  let f : W → W := fun u => (h u)⁻¹ • π u
  have hK0 : IsCompact (f '' U) := hU.image_of_continuousOn
    ((h.continuous.continuousOn.inv₀ fun u hu => (hpos u hu).ne').smul hπc.continuousOn)
  have hK : IsCompact (convexHull ℝ (f '' U)) := compact_hull hK0
  obtain ⟨e, he⟩ := hK.extremePoints_nonempty ((hne.image f).convexHull)
  obtain ⟨u, hu, hue⟩ := extremePoints_convexHull_subset he
  have hconv := ((convex_convexHull ℝ (f '' U)).mem_extremePoints_iff_convex_diff.1 he).2
  have hu0 := hpos u hu
  refine ⟨u, hu, fun U' hU'U hU'c hU' => ?_⟩
  let Z : Set W := {z | 0 < h z ∧ (h z)⁻¹ • z ∈ convexHull ℝ (f '' U) \ {e}}
  have hZ : Convex ℝ Z := by
    refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab => ?_
    have hs : 0 < h (a • x + b • y) := by
      rw [map_add, map_smul, map_smul]
      exact add_pos (mul_pos ha hx.1) (mul_pos hb hy.1)
    refine ⟨hs, ?_⟩
    have h1 := hx.1
    have h2 := hy.1
    have := hconv hx.2 hy.2 (a := a * h x / h (a • x + b • y)) (b := b * h y / h (a • x + b • y))
      (by positivity) (by positivity) (by
        rw [← add_div, div_eq_one_iff_eq hs.ne']; simp)
    convert this using 1
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> field_simp
  have hsub : convexHull ℝ U' ⊆ π ⁻¹' Z := by
    refine convexHull_min (fun y hy => ?_) (hZ.linear_preimage π)
    have hy0 := hpos y (hU'U hy)
    refine ⟨by rw [hhπ]; exact hy0, ?_, ?_⟩
    · rw [hhπ]; exact subset_convexHull ℝ _ ⟨y, hU'U hy, rfl⟩
    · intro hye
      rw [mem_singleton_iff, hhπ, ← hue] at hye
      apply hU' y hy
      have h3 : π y = (h y * (h u)⁻¹) • π u := by
        rw [mul_smul]
        change _ = h y • f u
        rw [← hye, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
      have h4 : y = ((q y : W) - (h y * (h u)⁻¹) • (q u : W)) + (h y * (h u)⁻¹) • u := by
        rw [hπ, hπ] at h3
        have : y = (h y * (h u)⁻¹) • (u - (q u : W)) + (q y : W) := by rw [← h3]; abel
        conv_lhs => rw [this]
        module
      rw [h4]
      exact Submodule.add_mem_sup (L.sub_mem (q y).2 (L.smul_mem _ (q u).2))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
  have hdis : Disjoint (convexHull ℝ U') (L ⊔ Submodule.span ℝ {u} : Submodule ℝ W) := by
    rw [Set.disjoint_left]
    intro x hx hxL
    have hxZ := hsub hx
    obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.1 hxL
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
    have h5 : π (l + c • u) = c • π u := by rw [map_add, hπL l hl, zero_add, map_smul]
    have h6 : h (π (l + c • u)) = c * h u := by
      rw [h5, map_smul, hhπ, smul_eq_mul]
    obtain ⟨h7, -, h8⟩ := hxZ
    rw [h6] at h7 h8
    apply h8
    have hc : 0 < c := pos_of_mul_pos_left h7 hu0.le
    rw [h5, mem_singleton_iff, ← hue, smul_smul]
    change _ = (h u)⁻¹ • π u
    congr 1
    field_simp
  obtain ⟨g, s, t, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ U')
    (compact_hull hU'c) (Submodule.convex _) (Submodule.closed_of_finiteDimensional _) hdis
  have hg0 : ∀ x ∈ L ⊔ Submodule.span ℝ {u}, g x = 0 := by
    intro x hx
    by_contra hne
    have := h3 ((t / g x) • x) (Submodule.smul_mem _ _ hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    exact lt_irrefl _ this
  have ht0 : t < 0 := by simpa using h3 0 (Submodule.zero_mem _)
  refine ⟨-g, fun x hx => by simp [hg0 x hx], fun y hy => ?_⟩
  have := h1 y (subset_convexHull ℝ _ hy)
  simp only [ContinuousLinearMap.neg_apply]
  linarith

/-! ### Families of maximal determinant -/

/-- Determinant of a family of `N` vectors (as rows). -/
noncomputable def dt {N : ℕ} (v : Fin N → Fin N → ℝ) : ℝ := (Matrix.of v).det

lemma dt_cont {N : ℕ} : Continuous (dt (N := N)) :=
  Continuous.matrix_det (continuous_id)

lemma cramer {N : ℕ} (v : Fin N → Fin N → ℝ) (y : Fin N → ℝ) :
    ∑ i, dt (Function.update v i y) • v i = dt v • y := by
  have h := Matrix.mulVec_cramer (Matrix.of v).transpose y
  rw [Matrix.det_transpose] at h
  rw [dt, ← h]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cramer_transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; rfl

lemma dt_indep {N : ℕ} {v : Fin N → Fin N → ℝ} : dt v ≠ 0 ↔ LinearIndependent ℝ v := by
  rw [dt, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)).symm

/-- `w` is a family in `V` whose determinant has absolute value `M`. -/
def Mx {N : ℕ} (V : Set (Fin N → ℝ)) (M : ℝ) (w : Fin N → Fin N → ℝ) : Prop :=
  (∀ i, w i ∈ V) ∧ |dt w| = M

lemma Mx_compact {N : ℕ} {V : Set (Fin N → ℝ)} (hV : IsCompact V) (M : ℝ)
    (v : Fin N → Fin N → ℝ) (I : Finset (Fin N)) :
    IsCompact {y | ∃ w, (Mx V M w ∧ ∀ i ∈ I, w i = v i) ∧ ∃ l ∉ I, w l = y} := by
  have h1 : IsCompact {w | Mx V M w ∧ ∀ i ∈ I, w i = v i} := by
    have h2 : IsCompact (Set.univ.pi fun _ : Fin N => V) := isCompact_univ_pi fun _ => hV
    have h3 : IsClosed {w : Fin N → Fin N → ℝ | |dt w| = M} :=
      isClosed_eq dt_cont.abs continuous_const
    have h4 : IsClosed {w : Fin N → Fin N → ℝ | ∀ i ∈ I, w i = v i} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    convert (h2.inter_right h3).inter_right h4 using 1
    ext w
    simp [Mx]
  have h5 : {y | ∃ w, (Mx V M w ∧ ∀ i ∈ I, w i = v i) ∧ ∃ l ∉ I, w l = y} =
      ⋃ l ∈ Finset.univ \ I, (fun w : Fin N → Fin N → ℝ => w l) ''
        {w | Mx V M w ∧ ∀ i ∈ I, w i = v i} := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨w, hw, l, hl, rfl⟩; exact ⟨l, hl, w, hw, rfl⟩
    · rintro ⟨l, hl, w, hw, rfl⟩; exact ⟨w, hw, l, hl, rfl⟩
  rw [h5]
  exact Finset.isCompact_biUnion _ fun l _ => h1.image (continuous_apply l)

/-- The flag construction. -/
lemma flag {N : ℕ} {V : Set (Fin N → ℝ)} (hV : IsCompact V) {M : ℝ} (hM : 0 < M)
    (h0 : (Fin N → ℝ) →L[ℝ] ℝ) (hh0 : ∀ y ∈ V, 0 < h0 y) (hne : ∃ v, Mx V M v) :
    ∀ k ≤ N, ∃ v, Mx V M v ∧ ∃ I : Finset (Fin N), I.card = k ∧
      ∃ h : (Fin N → ℝ) →L[ℝ] ℝ, (∀ i ∈ I, h (v i) = 0) ∧
        ∀ w, Mx V M w → (∀ i ∈ I, w i = v i) → ∀ j ∉ I, 0 < h (w j) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, ∅, rfl, h0, by simp, fun w hw _ j _ => hh0 _ (hw.1 j)⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, hv, I, hI, h, hh, hw⟩ := ih (by omega)
    obtain ⟨j0, hj0⟩ : ∃ j, j ∉ I := by
      by_contra hcon
      push Not at hcon
      have : I = Finset.univ := Finset.eq_univ_iff_forall.2 hcon
      rw [this, Finset.card_univ, Fintype.card_fin] at hI
      omega
    have hLz : ∀ x ∈ Submodule.span ℝ (v '' (I : Set (Fin N))), h x = 0 := by
      intro x hx
      have : Submodule.span ℝ (v '' (I : Set (Fin N))) ≤ LinearMap.ker (h : (Fin N → ℝ) →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hh i hi
      exact this hx
    obtain ⟨u, ⟨w, ⟨hwM, hwv⟩, j, hj, rfl⟩, hu⟩ :=
      sep (Submodule.span ℝ (v '' (I : Set (Fin N)))) h hLz (Mx_compact hV M v I)
        ⟨v j0, v, ⟨hv, fun _ _ => rfl⟩, j0, hj0, rfl⟩
        (by rintro _ ⟨w, hw1, l, hl, rfl⟩; exact hw w hw1.1 hw1.2 l hl)
    have key := hu {y | ∃ w', (Mx V M w' ∧ ∀ i ∈ insert j I, w' i = w i) ∧
      ∃ l ∉ insert j I, w' l = y} ?_ (Mx_compact hV M w (insert j I)) ?_
    · obtain ⟨g, hg1, hg2⟩ := key
      refine ⟨w, hwM, insert j I, by rw [Finset.card_insert_of_notMem hj, hI], g, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hg1 _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        · exact hg1 _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, (hwv i hi).symm⟩))
      · intro w' h1 h2 l hl
        exact hg2 _ ⟨w', ⟨h1, h2⟩, l, hl, rfl⟩
    · rintro _ ⟨w', ⟨h1, h2⟩, l, hl, rfl⟩
      refine ⟨w', ⟨h1, fun i hi => ?_⟩, l, fun hl' => hl (Finset.mem_insert_of_mem hl'), rfl⟩
      rw [h2 i (Finset.mem_insert_of_mem hi), hwv i hi]
    · rintro _ ⟨w', ⟨h1, h2⟩, l, hl, rfl⟩ hmem
      have hli : LinearIndependent ℝ w' := dt_indep.1 (abs_pos.1 (by rw [h1.2]; exact hM))
      refine hli.notMem_span_image (s := ((insert j I : Finset (Fin N)) : Set (Fin N)))
        (by exact_mod_cast hl) ?_
      refine (sup_le ?_ ?_ : _ ≤ Submodule.span ℝ (w' '' _)) hmem
      · refine Submodule.span_mono ?_
        rintro _ ⟨i, hi, rfl⟩
        refine ⟨i, by simpa using Or.inr hi, ?_⟩
        rw [h2 i (Finset.mem_insert_of_mem hi), hwv i hi]
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨j, by simp, h2 j (Finset.mem_insert_self _ _)⟩

/-- Among the families of maximal determinant there is one, `v`, with an index `j` such that the
`j`-th coordinate never takes the value `-1` on `V`. -/
lemma core {n : ℕ} {V : Set (Fin (n + 1) → ℝ)} (hV : IsCompact V)
    (h0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (hh0 : ∀ y ∈ V, 0 < h0 y)
    {v0 : Fin (n + 1) → Fin (n + 1) → ℝ} (hv0 : ∀ i, v0 i ∈ V) (hd : dt v0 ≠ 0) :
    ∃ v, (∀ i, v i ∈ V) ∧ dt v ≠ 0 ∧ (∀ w, (∀ i, w i ∈ V) → |dt w| ≤ |dt v|) ∧
      ∃ j, ∀ y ∈ V, dt (Function.update v j y) ≠ -dt v := by
  have h2 : IsCompact (Set.univ.pi fun _ : Fin (n + 1) => V) := isCompact_univ_pi fun _ => hV
  obtain ⟨m, hm, hmax⟩ := h2.exists_isMaxOn ⟨v0, fun i _ => hv0 i⟩ dt_cont.abs.continuousOn
  have hmax' : ∀ w : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i, w i ∈ V) → |dt w| ≤ |dt m| :=
    fun w hw => hmax (fun i _ => hw i)
  have hM : 0 < |dt m| := (abs_pos.2 hd).trans_le (hmax' v0 hv0)
  obtain ⟨v, hv, I, hI, h, hh, hw⟩ := flag hV hM h0 hh0 ⟨m, fun i => hm i (mem_univ i), rfl⟩ n
    (by omega)
  have hdv : dt v ≠ 0 := abs_pos.1 (by rw [hv.2]; exact hM)
  obtain ⟨j, hj⟩ : ∃ j, Iᶜ = {j} := Finset.card_eq_one.1 (by
    rw [Finset.card_compl, hI, Fintype.card_fin]; omega)
  have hjI : j ∉ I := by rw [← Finset.mem_compl, hj]; simp
  have hI' : ∀ i, i ≠ j → i ∈ I := fun i hi => by
    by_contra hcon
    rw [← Finset.mem_compl, hj] at hcon
    exact hi (by simpa using hcon)
  refine ⟨v, hv.1, hdv, by rw [hv.2]; exact hmax', j, fun y hy hcon => ?_⟩
  have h1 : Mx V |dt m| (Function.update v j y) := by
    refine ⟨fun i => ?_, by rw [hcon, abs_neg, hv.2]⟩
    by_cases hij : i = j
    · subst hij; simpa using hy
    · simpa [hij] using hv.1 i
  have h3 := hw _ h1 (fun i hi => Function.update_of_ne (fun h => hjI (h ▸ hi)) _ _) j hjI
  rw [Function.update_self] at h3
  have h4 := hw v hv (fun _ _ => rfl) j hjI
  have h5 := congrArg h (cramer v y)
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by rw [map_smul, hh i (hI' i hi), smul_zero])
    (by simp), map_smul, map_smul, hcon, smul_eq_mul, smul_eq_mul] at h5
  have : dt v * (h y + h (v j)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hdv h
  · linarith

end Swarm
