import Mathlib

open scoped Pointwise

namespace Swarm

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `d(S) = sup_{x ∈ conv S} inf_{s ∈ S} |x - s|`, the (Euclidean) Hausdorff distance of a set `S`
from its convex hull. -/
noncomputable def hullDist (S : Set Plane) : ℝ :=
  sSup ((fun x : Plane => Metric.infDist x S) '' convexHull ℝ S)

/-- Conjecture 1.1 of M. Meyer, "Norm rigidity and equality cases for the Dyn-Farkhi inequality",
arXiv:2608.13738: if `A ⊂ ℝ²` is a nonconvex compact set, then `d((A + A)/2) ≤ d(A)/2`, where
`d(S)` is the Hausdorff distance of `S` from its convex hull and `A + A` is the Minkowski sum. -/
def Statement : Prop :=
  ∀ A : Set Plane, IsCompact A → ¬ Convex ℝ A →
    hullDist ((1 / 2 : ℝ) • (A + A)) ≤ (1 / 2 : ℝ) * hullDist A

/-- Exchange: if `0` is a convex combination of three points of the plane and `e` is any point,
then `e` can replace one of the three. -/
lemma exchange (v : Fin 3 → Plane) (l : Fin 3 → ℝ) (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1)
    (h0 : ∑ i, l i • v i = 0) (e : Plane) :
    ∃ (i : Fin 3) (m : Fin 3 → ℝ), (∀ j, 0 ≤ m j) ∧ ∑ j, m j = 1 ∧
      ∑ j, m j • (Function.update v i e) j = 0 := by
  classical
  have hdep : ∃ (μ : Fin 3 → ℝ) (ν : ℝ), 0 ≤ ν ∧ ν + ∑ i, μ i = 0 ∧ ν • e + ∑ i, μ i • v i = 0 ∧
      ∃ i, μ i < 0 := by
    let w : Option (Fin 3) → Plane × ℝ := fun o => o.elim (e, 1) (fun i => (v i, 1))
    have hw : ¬ LinearIndependent ℝ w := by
      intro h
      have := h.fintype_card_le_finrank
      simp at this
    rw [Fintype.not_linearIndependent_iff] at hw
    obtain ⟨g, hg, o, ho⟩ := hw
    rw [Fintype.sum_option] at hg
    have h1 : g none • e + ∑ i, g (some i) • v i = 0 := by
      have := congrArg Prod.fst hg
      simpa [w, Prod.fst_sum] using this
    have h2 : g none + ∑ i, g (some i) = 0 := by
      have := congrArg Prod.snd hg
      simpa [w, Prod.snd_sum] using this
    have key : ∀ (μ : Fin 3 → ℝ) (ν : ℝ), 0 ≤ ν → ν + ∑ i, μ i = 0 → (ν ≠ 0 ∨ ∃ i, μ i ≠ 0) →
        ∃ i, μ i < 0 := by
      intro μ ν hν hsum hne
      by_contra hcon
      push Not at hcon
      have h3 : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun i _ => hcon i
      have h4 : ∑ i, μ i = 0 := by linarith
      have h5 : ν = 0 := by linarith
      rcases hne with h | ⟨i, hi⟩
      · exact h h5
      · exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hcon i)).1 h4 i (Finset.mem_univ i))
    have hne : g none ≠ 0 ∨ ∃ i, g (some i) ≠ 0 := by
      cases o with
      | none => exact Or.inl ho
      | some i => exact Or.inr ⟨i, ho⟩
    rcases le_total 0 (g none) with hν | hν
    · exact ⟨fun i => g (some i), g none, hν, h2, h1, key _ _ hν h2 hne⟩
    · have h2' : -g none + ∑ i, -g (some i) = 0 := by
        rw [Finset.sum_neg_distrib]; linarith
      refine ⟨fun i => -g (some i), -g none, by linarith, h2', ?_, key _ _ (by linarith) h2' ?_⟩
      · have : -(g none • e + ∑ i, g (some i) • v i) = 0 := by rw [h1, neg_zero]
        simpa [neg_add, Finset.sum_neg_distrib, add_comm] using this
      · simpa using hne
  obtain ⟨μ, ν, hν, hsum, hrel, i0, hi0⟩ := hdep
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => μ i < 0)
    (fun i => l i / (-μ i)) ⟨i0, by simp [hi0]⟩
  have hi' : μ i < 0 := by simpa using hi
  set t := l i / (-μ i) with ht
  have ht0 : 0 ≤ t := div_nonneg (hl i) (by linarith)
  have hti : l i + t * μ i = 0 := by
    have : t * (-μ i) = l i := div_mul_cancel₀ _ (by linarith)
    linarith
  have hnn : ∀ j, 0 ≤ l j + t * μ j := by
    intro j
    by_cases hj : μ j < 0
    · have h := hmin j (by simp [hj])
      have : t * (-μ j) ≤ l j := (le_div_iff₀ (by linarith)).1 h
      linarith
    · have := mul_nonneg ht0 (not_lt.1 hj)
      have := hl j
      linarith
  have hS : ∑ j, (l j + t * μ j) = 1 - t * ν := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    have : ∑ i, μ i = -ν := by linarith
    rw [this]; ring
  have hV : ∑ j, (l j + t * μ j) • v j = -((t * ν) • e) := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [h0, zero_add, ← smul_neg, eq_neg_of_add_eq_zero_right hrel]
  refine ⟨i, Function.update (fun j => l j + t * μ j) i (t * ν), ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj; simpa using mul_nonneg ht0 hν
    · simpa [hj] using hnn j
  · rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hti] at hS
    rw [Finset.sdiff_singleton_eq_erase]
    linarith
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hti, zero_smul, zero_add] at hV
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ j ∈ Finset.univ.erase i, Function.update (fun j => l j + t * μ j) i (t * ν) j •
        Function.update v i e j = ∑ j ∈ Finset.univ.erase i, (l j + t * μ j) • v j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hj']
    rw [this, hV]
    simp

/-- The functional that is maximised: `v₀·v₁ + v₁·v₂ + v₂·v₀`. -/
noncomputable def G (v : Fin 3 → Plane) : ℝ :=
  inner ℝ (v 0) (v 1) + inner ℝ (v 1) (v 2) + inner ℝ (v 2) (v 0)

/-- Replacing a vertex by a point strictly closer to `v₀ + v₁ + v₂` increases `G`. -/
lemma G_update (v : Fin 3 → Plane) (i : Fin 3) (e : Plane)
    (h : ‖v 0 + v 1 + v 2 - e‖ < ‖v 0 + v 1 + v 2 - v i‖) : G v < G (Function.update v i e) := by
  have h2 := mul_self_lt_mul_self (norm_nonneg _) h
  rw [← real_inner_self_eq_norm_mul_norm, ← real_inner_self_eq_norm_mul_norm] at h2
  have h3 : 0 ≤ inner ℝ (e - v i) (e - v i) := real_inner_self_nonneg
  fin_cases i <;>
  · simp only [G, Function.update, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right] at *
    simp at *
    simp only [real_inner_comm (v 0) e, real_inner_comm (v 1) e, real_inner_comm (v 2) e,
      real_inner_comm (v 0) (v 1), real_inner_comm (v 1) (v 2), real_inner_comm (v 0) (v 2)] at *
    linarith

/-- A point of the hull is a convex combination of three points (Caratheodory). -/
lemma carath (A : Set Plane) (h : (0 : Plane) ∈ convexHull ℝ A) :
    ∃ (v : Fin 3 → Plane) (l : Fin 3 → ℝ), (∀ i, v i ∈ A) ∧ (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      ∑ i, l i • v i = 0 := by
  classical
  rw [convexHull_eq_union] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨t, htA, hind, h0⟩ := h
  have hne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | h
    · simp at h0
    · exact h
  have hcard : t.card ≤ 3 := by
    have := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Plane)))
    simp at this h2
    omega
  have : Nonempty t := hne.to_subtype
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → t, Function.Surjective f := by
    have : Fintype.card t ≤ Fintype.card (Fin 3) := by simpa using hcard
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le this
    exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩
  obtain ⟨w, hw0, hw1, hw⟩ := Finset.mem_convexHull'.1 h0
  choose s hs using hf
  have hsinj : Function.Injective s := fun a b hab => by rw [← hs a, ← hs b, hab]
  refine ⟨fun i => f i, fun i => if s (f i) = i then w (f i) else 0, fun i => htA (f i).2, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact hw0 _ (f i).2
    · exact le_rfl
  · rw [← hw1, ← Finset.sum_coe_sort t]
    symm
    refine Finset.sum_of_injOn s hsinj.injOn (by simp) ?_ ?_
    · intro i _ hi
      rw [ite_eq_right]
      intro h
      exact hi ⟨f i, by simp, h⟩
    · intro a _
      simp [hs]
  · rw [← hw, ← Finset.sum_coe_sort t]
    symm
    refine Finset.sum_of_injOn s hsinj.injOn (by simp) ?_ ?_
    · intro i _ hi
      dsimp only
      rw [ite_eq_right, zero_smul]
      intro h
      exact hi ⟨f i, by simp, h⟩
    · intro a _
      simp [hs]

/-- The core: if every point of `conv A` is within `D` of `A` and `0 ∈ conv A`, then two points of
`A` have a sum of norm at most `D`. -/
lemma core (A : Set Plane) (hA : IsCompact A) (D : ℝ)
    (hD : ∀ y ∈ convexHull ℝ A, ∃ e ∈ A, ‖y - e‖ ≤ D) (h : (0 : Plane) ∈ convexHull ℝ A) :
    ∃ u ∈ A, ∃ w ∈ A, ‖u + w‖ ≤ D := by
  classical
  let P : Set ((Fin 3 → ℝ) × (Fin 3 → Plane)) :=
    (stdSimplex ℝ (Fin 3) ×ˢ Set.pi Set.univ fun _ => A) ∩ {p | ∑ i, p.1 i • p.2 i = 0}
  have hP : IsCompact P := by
    refine ((isCompact_stdSimplex ℝ (Fin 3)).prod (isCompact_univ_pi fun _ => hA)).inter_right ?_
    exact isClosed_eq (by fun_prop) continuous_const
  have hPne : P.Nonempty := by
    obtain ⟨v, l, hv, hl, hs, h0⟩ := carath A h
    exact ⟨(l, v), ⟨⟨hl, hs⟩, fun i _ => hv i⟩, h0⟩
  have hc : ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → Plane) => G p.2) P := by
    unfold G
    fun_prop
  obtain ⟨⟨l, v⟩, ⟨⟨⟨hl, hs⟩, hv⟩, h0⟩, hmax⟩ := hP.exists_isMaxOn hPne hc
  have hmax' : ∀ p ∈ P, G p.2 ≤ G v := isMaxOn_iff.1 hmax
  clear hmax
  replace hv : ∀ i, v i ∈ A := fun i => hv i trivial
  replace h0 : ∑ i, l i • v i = 0 := h0
  replace hl : ∀ i, 0 ≤ l i := hl
  replace hs : ∑ i, l i = 1 := hs
  have hcv : Convex ℝ (convexHull ℝ A) := convex_convexHull ℝ A
  have hvm : ∀ i, v i ∈ convexHull ℝ A := fun i => subset_convexHull ℝ A (hv i)
  by_cases hbig : ∃ i, 1 / 2 ≤ l i
  · obtain ⟨i, hi⟩ := hbig
    have hmem : -v i ∈ convexHull ℝ A := by
      have hm := hcv.sum_mem (t := Finset.univ)
        (w := fun j => 2 * l j - if j = i then 1 else 0) (z := v) ?_ ?_ (fun j _ => hvm j)
      · convert hm using 1
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h0]
        simp
      · intro j _
        split_ifs with hj
        · subst hj; linarith
        · have := hl j; linarith
      · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
        simp; norm_num
    obtain ⟨e, he, hed⟩ := hD _ hmem
    refine ⟨v i, hv i, e, he, ?_⟩
    rw [← norm_neg]
    convert hed using 2
    abel
  · push Not at hbig
    have hmem : v 0 + v 1 + v 2 ∈ convexHull ℝ A := by
      have hm := hcv.sum_mem (t := Finset.univ)
        (w := fun j => 1 - 2 * l j) (z := v) ?_ ?_ (fun j _ => hvm j)
      · convert hm using 1
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h0]
        simp [Fin.sum_univ_three]
      · intro j _
        have := hbig j
        linarith
      · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
        simp; norm_num
    obtain ⟨e, he, hed⟩ := hD _ hmem
    by_cases hnear : ∃ i, ‖v 0 + v 1 + v 2 - v i‖ ≤ ‖v 0 + v 1 + v 2 - e‖
    · obtain ⟨i, hi⟩ := hnear
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi3 with rfl | rfl | rfl
      · refine ⟨v 1, hv 1, v 2, hv 2, ?_⟩
        rw [show v 1 + v 2 = v 0 + v 1 + v 2 - v 0 by abel]
        exact hi.trans hed
      · refine ⟨v 0, hv 0, v 2, hv 2, ?_⟩
        rw [show v 0 + v 2 = v 0 + v 1 + v 2 - v 1 by abel]
        exact hi.trans hed
      · refine ⟨v 0, hv 0, v 1, hv 1, ?_⟩
        rw [show v 0 + v 1 = v 0 + v 1 + v 2 - v 2 by abel]
        exact hi.trans hed
    · push Not at hnear
      exfalso
      obtain ⟨i, m, hm, hms, hm0⟩ := exchange v l hl hs h0 e
      have hPm : (m, Function.update v i e) ∈ P := by
        refine ⟨⟨⟨hm, hms⟩, fun j _ => ?_⟩, hm0⟩
        by_cases hj : j = i
        · subst hj; simpa using he
        · simpa [hj] using hv j
      have h1 := hmax' (m, Function.update v i e) hPm
      have h2 := G_update v i e (hnear i)
      dsimp only at h1
      linarith

/-- Every point of `conv A` is within `d(A)` of `A`. -/
lemma near (A : Set Plane) (hA : IsCompact A) (hne : A.Nonempty) (y : Plane)
    (hy : y ∈ convexHull ℝ A) : ∃ e ∈ A, ‖y - e‖ ≤ hullDist A := by
  obtain ⟨e, he, hed⟩ := hA.exists_infDist_eq_dist hne y
  refine ⟨e, he, ?_⟩
  rw [← dist_eq_norm, ← hed]
  refine le_csSup ?_ ⟨y, hy, rfl⟩
  obtain ⟨a, ha⟩ := hne
  have hb : Bornology.IsBounded (convexHull ℝ A) := isBounded_convexHull.2 hA.isBounded
  obtain ⟨R, hR⟩ := hb.subset_closedBall a
  refine ⟨R, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (Metric.infDist_le_dist_of_mem ha).trans (hR hz)

/-- The conjecture is true. -/
theorem solution : Statement := by
  intro A hA hnc
  have hne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | h
    · exact absurd convex_empty hnc
    · exact h
  have hhull : convexHull ℝ ((1 / 2 : ℝ) • (A + A)) ⊆ convexHull ℝ A := by
    refine convexHull_min ?_ (convex_convexHull ℝ A)
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    have := (convex_convexHull ℝ A) (subset_convexHull ℝ A ha) (subset_convexHull ℝ A hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_add] using this
  refine csSup_le (Set.Nonempty.image _ ?_) ?_
  · obtain ⟨a, ha⟩ := hne
    exact ⟨_, subset_convexHull ℝ _ ⟨a + a, ⟨a, ha, a, ha, rfl⟩, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hhull hx
  -- translate `x` to the origin
  have htr : ∀ y, y ∈ convexHull ℝ ((-x) +ᵥ A) ↔ x + y ∈ convexHull ℝ A := by
    intro y
    rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem]
    simp
  obtain ⟨u, hu, w, hw, huw⟩ := core ((-x) +ᵥ A) (hA.vadd (-x)) (hullDist A) (by
      intro y hy
      obtain ⟨e, he, hed⟩ := near A hA hne _ ((htr y).1 hy)
      refine ⟨-x + e, ⟨e, he, rfl⟩, ?_⟩
      convert hed using 2
      abel) ((htr 0).2 (by simpa using hx'))
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hw
  have hm : (1 / 2 : ℝ) • (a + b) ∈ (1 / 2 : ℝ) • (A + A) := ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hm).trans ?_
  have : x - (1 / 2 : ℝ) • (a + b) = -((1 / 2 : ℝ) • ((-x +ᵥ a) + (-x +ᵥ b))) := by
    simp only [vadd_eq_add]
    module
  rw [dist_eq_norm, this, norm_neg, norm_smul]
  have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left huw (by norm_num)

end Swarm
