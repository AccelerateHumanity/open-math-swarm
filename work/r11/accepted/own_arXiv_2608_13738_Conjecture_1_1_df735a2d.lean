import Mathlib

namespace Swarm

open scoped Pointwise

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `d(S) := d_H(S, conv(S))`, the (Euclidean) Hausdorff distance between a set `S ⊆ ℝ²` and
its convex hull. -/
noncomputable def d (S : Set Plane) : ℝ := Metric.hausdorffDist S (convexHull ℝ S)

/-- Conjecture 1.1 of M. Meyer, "Norm rigidity and equality cases for the Dyn–Farkhi
inequality" (arXiv:2608.13738): if `A ⊆ ℝ²` is a nonconvex compact set, then
`d((A + A)/2) ≤ d(A)/2`, where `A + A` is the Minkowski sum and
`d(S) = d_H(S, conv(S))` is the Hausdorff distance to the convex hull. -/
def Statement : Prop :=
  ∀ A : Set Plane, IsCompact A → ¬ Convex ℝ A →
    d ((1 / 2 : ℝ) • (A + A)) ≤ (1 / 2 : ℝ) * d A

/-- For a nonempty compact set, `d` is also given by the formula
`d(S) = sup_{x ∈ conv(S)} inf_{s ∈ S} |x - s|` used in the paper. -/
theorem d_eq_iSup (S : Set Plane) (hS : IsCompact S) (hne : S.Nonempty) :
    d S = ⨆ x : convexHull ℝ S, Metric.infDist (x : Plane) S := by
  have hfin : Metric.hausdorffEDist (convexHull ℝ S) S ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne.convexHull hne
      (isBounded_convexHull.2 hS.isBounded) hS.isBounded
  have hle : ∀ x : convexHull ℝ S, Metric.infDist (x : Plane) S ≤ d S := by
    intro x
    rw [d, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem x.2 hfin
  have : Nonempty (convexHull ℝ S) := hne.convexHull.to_subtype
  apply le_antisymm
  · have hb : BddAbove (Set.range fun x : convexHull ℝ S => Metric.infDist (x : Plane) S) := by
      refine ⟨d S, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact hle x
    have h0 : 0 ≤ ⨆ x : convexHull ℝ S, Metric.infDist (x : Plane) S :=
      Real.iSup_nonneg fun x => Metric.infDist_nonneg
    refine Metric.hausdorffDist_le_of_infDist h0 ?_ ?_
    · intro x hx
      rw [Metric.infDist_zero_of_mem (subset_convexHull ℝ S hx)]
      exact h0
    · intro x hx
      exact le_ciSup hb ⟨x, hx⟩
  · exact ciSup_le hle

/-- Carathéodory in the plane with exactly three (possibly equal) points. -/
lemma three_points {A : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ A) :
    ∃ (w : Fin 3 → ℝ) (t : Fin 3 → Plane), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, t i ∈ A) ∧
      ∑ i, w i • t i = x := by
  classical
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Fintype.card (Fin 3) := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    have h3 : Module.finrank ℝ Plane = 2 := by simp [Plane]
    rw [Fintype.card_fin]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨p, hp⟩ : A.Nonempty := convexHull_nonempty_iff.1 ⟨x, hx⟩
  have hout : ∀ j, j ∉ Set.range g → Function.extend g w 0 j = 0 := fun j hj => by
    rw [Function.extend_apply' _ _ _ (by simpa using hj)]; rfl
  refine ⟨Function.extend g w 0, Function.extend g z (fun _ => p), ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range g
    · obtain ⟨i, rfl⟩ := hj
      rw [g.injective.extend_apply]; exact (hw i).le
    · rw [hout j hj]
  · rw [← hw1]
    refine (Fintype.sum_of_injective g g.injective _ _ hout ?_).symm
    intro i; rw [g.injective.extend_apply]
  · intro j
    by_cases hj : j ∈ Set.range g
    · obtain ⟨i, rfl⟩ := hj
      rw [g.injective.extend_apply]; exact hz ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ (by simpa using hj)]; exact hp
  · rw [← hwx]
    refine (Fintype.sum_of_injective g g.injective _ _ ?_ ?_).symm
    · intro j hj; rw [hout j hj, zero_smul]
    · intro i; rw [g.injective.extend_apply, g.injective.extend_apply]

/-- Moving nonnegative weights in a direction with a negative entry until one weight vanishes. -/
lemma ratio (w s : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∃ i, s i < 0) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ i, 0 ≤ w i + c * s i) ∧ ∃ i, w i + c * s i = 0 := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => s i < 0)
    (fun i => w i / (-s i)) (by obtain ⟨i, hi⟩ := hs; exact ⟨i, by simp [hi]⟩)
  have hi' : s i < 0 := by simpa using hi
  have hc : 0 ≤ w i / (-s i) := div_nonneg (hw i) (by linarith)
  refine ⟨w i / (-s i), hc, ?_, i, ?_⟩
  · intro j
    by_cases hj : s j < 0
    · have h := hmin j (by simp [hj])
      rw [le_div_iff₀ (by linarith : 0 < -s j)] at h
      linarith
    · have := mul_nonneg hc (not_lt.1 hj)
      linarith [hw j]
  · have hne : s i ≠ 0 := hi'.ne
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hne, add_neg_cancel]

/-- Exchange: if `x` is a convex combination of three points of the plane and `e` is any point,
then one of the three points can be replaced by `e`. -/
lemma exchange (w : Fin 3 → ℝ) (t : Fin 3 → Plane) (x e : Plane) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∑ i, w i • t i = x) :
    ∃ (i : Fin 3) (v : Fin 3 → ℝ), (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧
      ∑ j, v j • Function.update t i e j = x := by
  classical
  have hdep : ¬ LinearIndependent ℝ (fun i => t i - e) := by
    intro h
    have := h.fintype_card_le_finrank
    simp [Plane] at this
  obtain ⟨s₀, hs₀, k, hk⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨s, hs, hle, hneg⟩ : ∃ s : Fin 3 → ℝ, ∑ i, s i • (t i - e) = 0 ∧ ∑ i, s i ≤ 0 ∧
      ∃ i, s i < 0 := by
    have key : ∀ s : Fin 3 → ℝ, ∑ i, s i ≤ 0 → s k ≠ 0 → ∃ i, s i < 0 := by
      intro s h hk
      by_contra hcon
      push Not at hcon
      have h0 : ∑ i, s i = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => hcon i)
      exact hk ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hcon i).1 h0 k (Finset.mem_univ k))
    rcases le_total (∑ i, s₀ i) 0 with h | h
    · exact ⟨s₀, hs₀, h, key s₀ h hk⟩
    · have h' : ∑ i, (-s₀) i ≤ 0 := by simpa using h
      exact ⟨-s₀, by simpa using hs₀, h', key _ h' (by simpa using hk)⟩
  obtain ⟨c, hc, hnn, i, hi⟩ := ratio w s hw hneg
  refine ⟨i, Function.update (fun j => w j + c * s j) i (-(c * ∑ j, s j)), ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; nlinarith
    · simp only [Function.update_of_ne hj]; exact hnn j
  · fin_cases i <;> simp [Fin.sum_univ_three, Function.update] at * <;> linarith
  · rw [← hx]
    simp only [Fin.sum_univ_three] at hs ⊢
    have e0 : c • (s 0 • (t 0 - e) + s 1 • (t 1 - e) + s 2 • (t 2 - e)) = 0 := by
      rw [hs, smul_zero]
    fin_cases i
    · have h0 : w 0 = -(c * s 0) := by simpa using eq_neg_of_add_eq_zero_left hi
      simp [Function.update]
      rw [h0]
      rw [← sub_eq_zero, ← e0]
      module
    · have h0 : w 1 = -(c * s 1) := by simpa using eq_neg_of_add_eq_zero_left hi
      simp [Function.update]
      rw [h0]
      rw [← sub_eq_zero, ← e0]
      module
    · have h0 : w 2 = -(c * s 2) := by simpa using eq_neg_of_add_eq_zero_left hi
      simp [Function.update]
      rw [h0]
      rw [← sub_eq_zero, ← e0]
      module

/-- The sum of the pairwise inner products of `t i - x`. -/
noncomputable def F (x : Plane) (t : Fin 3 → Plane) : ℝ :=
  inner ℝ (t 0 - x) (t 1 - x) + inner ℝ (t 1 - x) (t 2 - x) + inner ℝ (t 0 - x) (t 2 - x)

/-- The change of the sum of pairwise inner products when `a` is replaced by `e`. -/
lemma change (x a b c e : Plane) : inner ℝ (b + c - (2 : ℝ) • x) (e - a) =
    (inner ℝ (e - x) (b - x) + inner ℝ (b - x) (c - x) + inner ℝ (e - x) (c - x)) -
    (inner ℝ (a - x) (b - x) + inner ℝ (b - x) (c - x) + inner ℝ (a - x) (c - x)) := by
  have h1 : b + c - (2 : ℝ) • x = (b - x) + (c - x) := by module
  have h2 : e - a = (e - x) - (a - x) := by abel
  rw [h1, h2, inner_add_left, inner_sub_right (b - x) (e - x) (a - x),
    inner_sub_right (c - x) (e - x) (a - x),
    real_inner_comm (e - x) (b - x), real_inner_comm (a - x) (b - x),
    real_inner_comm (e - x) (c - x), real_inner_comm (a - x) (c - x)]
  ring

/-- If `⟪S, e - u⟫ ≤ 0` and `|S + u - e| ≤ r`, then `|S| ≤ r`. -/
lemma norm_step (S u e : Plane) (r : ℝ) (h : inner ℝ S (e - u) ≤ 0) (hr : ‖S - (e - u)‖ ≤ r) :
    ‖S‖ ≤ r := by
  refine le_trans ?_ hr
  have h1 := norm_sub_sq_real S (e - u)
  have h2 := sq_nonneg ‖e - u‖
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- Among the triples of points of `A` having `x` in their convex hull there is one that maximizes
`F x`. -/
lemma exists_max {A : Set Plane} (hA : IsCompact A) {x : Plane} (hx : x ∈ convexHull ℝ A) :
    ∃ (w : Fin 3 → ℝ) (t : Fin 3 → Plane), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, t i ∈ A) ∧
      ∑ i, w i • t i = x ∧
      ∀ (v : Fin 3 → ℝ) (s : Fin 3 → Plane), (∀ i, 0 ≤ v i) → ∑ i, v i = 1 → (∀ i, s i ∈ A) →
        ∑ i, v i • s i = x → F x s ≤ F x t := by
  let T : Set ((Fin 3 → ℝ) × (Fin 3 → Plane)) :=
    (stdSimplex ℝ (Fin 3) ×ˢ Set.pi Set.univ fun _ => A) ∩ {q | ∑ i, q.1 i • q.2 i = x}
  have hT : IsCompact T := by
    refine ((isCompact_stdSimplex ℝ (Fin 3)).prod (isCompact_univ_pi fun _ => hA)).inter_right ?_
    exact isClosed_eq (by fun_prop) continuous_const
  have hTne : T.Nonempty := by
    obtain ⟨w, t, h1, h2, h3, h4⟩ := three_points hx
    exact ⟨(w, t), ⟨⟨h1, h2⟩, fun i _ => h3 i⟩, h4⟩
  have hcont : Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → Plane) => F x q.2 := by
    unfold F; fun_prop
  obtain ⟨⟨w, t⟩, ⟨⟨⟨hw, hw1⟩, ht⟩, hwx⟩, hmax⟩ := hT.exists_isMaxOn hTne hcont.continuousOn
  refine ⟨w, t, hw, hw1, fun i => ht i (Set.mem_univ i), hwx, ?_⟩
  intro v s h1 h2 h3 h4
  have hm : (v, s) ∈ T := ⟨⟨⟨h1, h2⟩, fun i _ => h3 i⟩, h4⟩
  have h := isMaxOn_iff.1 hmax (v, s) hm
  exact h

/-- Main lemma: if every point of `conv A` is within `r` of `A`, then `2x` is within `r` of
`A + A`, for every `x ∈ conv A`. -/
lemma main {A : Set Plane} (hA : IsCompact A) {r : ℝ}
    (hr : ∀ y ∈ convexHull ℝ A, ∃ e ∈ A, ‖y - e‖ ≤ r) {x : Plane} (hx : x ∈ convexHull ℝ A) :
    ∃ p ∈ A, ∃ q ∈ A, ‖p + q - (2 : ℝ) • x‖ ≤ r := by
  classical
  obtain ⟨w, t, hw, hw1, ht', hwx, hmax⟩ := exists_max hA hx
  have htc : ∀ i, t i ∈ convexHull ℝ A := fun i => subset_convexHull ℝ A (ht' i)
  have hcomb : ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 →
      ∑ i, v i • t i ∈ convexHull ℝ A := fun v h1 h2 =>
    (convex_convexHull ℝ A).sum_mem (fun i _ => h1 i) h2 fun i _ => htc i
  by_cases hbig : ∃ i, 1 / 2 < w i
  · -- a weight exceeds 1/2: `2x - t i` lies in `conv A`
    obtain ⟨i, hi⟩ := hbig
    have hmem : (2 : ℝ) • x - t i ∈ convexHull ℝ A := by
      have h := hcomb (fun j => 2 * w j - if j = i then 1 else 0) (by
        intro j
        by_cases hj : j = i
        · subst hj; simp; linarith
        · simp [hj, hw j]) (by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]; simp; norm_num)
      convert h using 1
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hwx]
      simp
    obtain ⟨e, he, hle⟩ := hr _ hmem
    refine ⟨t i, ht' i, e, he, ?_⟩
    rw [← norm_neg]
    convert hle using 2
    abel
  · -- all weights are at most 1/2
    push Not at hbig
    have hmem : t 0 + t 1 + t 2 - (2 : ℝ) • x ∈ convexHull ℝ A := by
      have h := hcomb (fun j => 1 - 2 * w j) (fun j => by linarith [hbig j]) (by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]; simp; norm_num)
      convert h using 1
      rw [← hwx]
      simp only [Fin.sum_univ_three]
      module
    obtain ⟨e, he, hle⟩ := hr _ hmem
    obtain ⟨i, v, hv, hv1, hvx⟩ := exchange w t x e hw hw1 hwx
    have hF : F x (Function.update t i e) ≤ F x t := by
      refine hmax v _ hv hv1 ?_ hvx
      intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact he
      · rw [Function.update_of_ne hj]; exact ht' j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · refine ⟨t 1, ht' 1, t 2, ht' 2, norm_step _ (t 0) e r ?_ ?_⟩
      · rw [change x (t 0) (t 1) (t 2) e]
        simp only [F, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)] at hF
        linarith
      · have h1 : t 1 + t 2 - (2 : ℝ) • x - (e - t 0) = t 0 + t 1 + t 2 - (2 : ℝ) • x - e := by
          abel
        rw [h1]; exact hle
    · refine ⟨t 0, ht' 0, t 2, ht' 2, norm_step _ (t 1) e r ?_ ?_⟩
      · rw [change x (t 1) (t 0) (t 2) e]
        simp only [F, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)] at hF
        rw [real_inner_comm (e - x) (t 0 - x), real_inner_comm (t 1 - x) (t 0 - x)] at hF
        linarith
      · have h1 : t 0 + t 2 - (2 : ℝ) • x - (e - t 1) = t 0 + t 1 + t 2 - (2 : ℝ) • x - e := by
          abel
        rw [h1]; exact hle
    · refine ⟨t 0, ht' 0, t 1, ht' 1, norm_step _ (t 2) e r ?_ ?_⟩
      · rw [change x (t 2) (t 0) (t 1) e]
        simp only [F, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] at hF
        rw [real_inner_comm (e - x) (t 0 - x), real_inner_comm (t 2 - x) (t 0 - x),
          real_inner_comm (e - x) (t 1 - x), real_inner_comm (t 2 - x) (t 1 - x)] at hF
        linarith
      · have h1 : t 0 + t 1 - (2 : ℝ) • x - (e - t 2) = t 0 + t 1 + t 2 - (2 : ℝ) • x - e := by
          abel
        rw [h1]; exact hle

/-- Conjecture 1.1 of arXiv:2608.13738 is true. -/
theorem solution : Statement := by
  intro A hA hnc
  have hne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with h | h
    · subst h; exact absurd convex_empty hnc
    · exact h
  have hfin : Metric.hausdorffEDist (convexHull ℝ A) A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne.convexHull hne
      (isBounded_convexHull.2 hA.isBounded) hA.isBounded
  have hr : ∀ y ∈ convexHull ℝ A, ∃ e ∈ A, ‖y - e‖ ≤ d A := by
    intro y hy
    obtain ⟨e, he, h⟩ := hA.exists_infDist_eq_dist hne y
    refine ⟨e, he, ?_⟩
    rw [← dist_eq_norm, ← h, d, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hy hfin
  have hd : 0 ≤ (1 / 2 : ℝ) * d A := mul_nonneg (by norm_num) Metric.hausdorffDist_nonneg
  have hsub : convexHull ℝ ((1 / 2 : ℝ) • (A + A)) ⊆ convexHull ℝ A := by
    refine convexHull_min ?_ (convex_convexHull ℝ A)
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    have := (convex_convexHull ℝ A) (subset_convexHull ℝ A ha) (subset_convexHull ℝ A hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_add] using this
  refine Metric.hausdorffDist_le_of_infDist hd ?_ ?_
  · intro x hx
    rw [Metric.infDist_zero_of_mem (subset_convexHull ℝ _ hx)]
    exact hd
  · intro x hx
    obtain ⟨p, hp, q, hq, h⟩ := main hA hr (hsub hx)
    refine (Metric.infDist_le_dist_of_mem
      (Set.smul_mem_smul_set (Set.add_mem_add hp hq))).trans ?_
    have e1 : x - (1 / 2 : ℝ) • (p + q) = (-(1 / 2) : ℝ) • (p + q - (2 : ℝ) • x) := by module
    rw [dist_eq_norm, e1, norm_smul]
    have : ‖(-(1 / 2) : ℝ)‖ = 1 / 2 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

end Swarm
