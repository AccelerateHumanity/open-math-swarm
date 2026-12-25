import Mathlib

namespace Swarm

set_option linter.unusedSectionVars false

open scoped Classical in
/-- The dimension of a face: `-1` for the empty face, and otherwise the dimension of its
affine hull. -/
noncomputable def faceDim {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) : ℤ :=
  if F.Nonempty then (Module.finrank ℝ (vectorSpan ℝ F) : ℤ) else -1

/-- The faces of `P` (the empty set, and every set of maximisers over `P` of a linear functional;
`P` itself is the face of the zero functional), ordered by inclusion. For a polytope this is its
face lattice. -/
abbrev Face {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) : Type _ :=
  {F : Set E // IsExposed ℝ P F}

/-- Combinatorial equivalence (Definition 5.18 of the paper): there is a bijection `φ` between the
vertices of `P` and those of `Q` and an isomorphism `e` between the face lattices of `P` and `Q`,
such that `φ` carries the vertex set of each face `F` to the vertex set of the face `e F`, and `e`
preserves dimensions. -/
def CombEquiv {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (P : Set E) (Q : Set E') : Prop :=
  ∃ (φ : Set.extremePoints ℝ P ≃ Set.extremePoints ℝ Q) (e : Face P ≃o Face Q),
    (∀ (F : Face P) (v : Set.extremePoints ℝ P), (v : E) ∈ F.1 ↔ (φ v : E') ∈ (e F).1) ∧
    ∀ F : Face P, faceDim (e F).1 = faceDim F.1

section generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I J : Type*} [Fintype I]

/-- The polyhedron `{p | a p + b ≥ 0, C p = c}`. -/
def Poly (a : E →ₗ[ℝ] (I → ℝ)) (b : I → ℝ) (C : E →ₗ[ℝ] (J → ℝ)) (c : J → ℝ) : Set E :=
  {p | (∀ i, 0 ≤ a p i + b i) ∧ C p = c}

/-- Directions along which the constraints that are tight at `p` stay tight. -/
def Dir (a : E →ₗ[ℝ] (I → ℝ)) (b : I → ℝ) (C : E →ₗ[ℝ] (J → ℝ)) (p : E) : Submodule ℝ E where
  carrier := {w | C w = 0 ∧ ∀ i, a p i + b i = 0 → a w i = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨by simp [h1, h3], fun i hi => by simp [h2 i hi, h4 i hi]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro t x ⟨h1, h2⟩
    refine ⟨by simp [h1], fun i hi => by simp [h2 i hi]⟩

/-- The smallest face containing `p`. -/
def Gf (a : E →ₗ[ℝ] (I → ℝ)) (b : I → ℝ) (C : E →ₗ[ℝ] (J → ℝ)) (c : J → ℝ) (p : E) : Set E :=
  {q | q ∈ Poly a b C c ∧ ∀ i, a p i + b i = 0 → a q i + b i = 0}

variable {a : E →ₗ[ℝ] (I → ℝ)} {b : I → ℝ} {C : E →ₗ[ℝ] (J → ℝ)} {c : J → ℝ}

lemma move {p w : E} (hp : p ∈ Poly a b C c) (hw : w ∈ Dir a b C p) :
    ∃ ε : ℝ, 0 < ε ∧ p + ε • w ∈ Gf a b C c p ∧ p - ε • w ∈ Gf a b C c p := by
  have h1 : ∀ i, ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), |t * a w i| ≤ a p i + b i := by
    intro i
    rcases (hp.1 i).eq_or_lt with h | h
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [hw.2 i h.symm, ← h]; simp
    · have : Filter.Tendsto (fun t : ℝ => |t * a w i|) (nhds 0) (nhds 0) := by
        have : Continuous (fun t : ℝ => |t * a w i|) := by fun_prop
        simpa using this.tendsto 0
      exact ((this.eventually (gt_mem_nhds h)).mono fun t ht => ht.le).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε, h2, h3⟩ := ((Filter.eventually_all.2 h1).and self_mem_nhdsWithin).exists
  refine ⟨ε, h3, ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩⟩
  · have := (abs_le.1 (h2 i)).1
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp [hw.1, hp.2]
  · simp [hw.2 i hi, hi]
  · have := (abs_le.1 (h2 i)).2
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp [hw.1, hp.2]
  · simp [hw.2 i hi, hi]

lemma mem_Gf_self {p : E} (hp : p ∈ Poly a b C c) : p ∈ Gf a b C c p := ⟨hp, fun _ h => h⟩

lemma sub_mem_Dir {p q r : E} (hp : p ∈ Gf a b C c r) (hq : q ∈ Gf a b C c r) :
    q - p ∈ Dir a b C r := by
  refine ⟨by simp [hp.1.2, hq.1.2], fun i hi => ?_⟩
  have h1 := hp.2 i hi
  have h2 := hq.2 i hi
  simp only [map_sub, Pi.sub_apply]; linarith

lemma vectorSpan_Gf {p : E} (hp : p ∈ Poly a b C c) :
    vectorSpan ℝ (Gf a b C c p) = Dir a b C p := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_mem_Dir hy hx
  · intro w hw
    obtain ⟨ε, h0, h1, -⟩ := move hp hw
    have := vsub_mem_vectorSpan ℝ h1 (mem_Gf_self hp)
    simp only [vsub_eq_sub, add_sub_cancel_left] at this
    simpa [smul_smul, h0.ne'] using Submodule.smul_mem _ ε⁻¹ this

lemma isExposed_Gf {p : E} (hp : p ∈ Poly a b C c) :
    IsExposed ℝ (Poly a b C c) (Gf a b C c p) := by
  classical
  intro _
  let T := Finset.univ.filter (fun i => a p i + b i = 0)
  let l : E →ₗ[ℝ] ℝ := -∑ i ∈ T, (LinearMap.proj i).comp a
  have hl : ∀ x, l x = ∑ i ∈ T, b i - ∑ i ∈ T, (a x i + b i) := by
    intro x
    simp [l, Finset.sum_add_distrib]
  have hlp : l p = ∑ i ∈ T, b i := by
    rw [hl, Finset.sum_eq_zero (s := T) (f := fun i => a p i + b i)]
    · simp
    · intro i hi; exact (Finset.mem_filter.1 hi).2
  refine ⟨LinearMap.toContinuousLinearMap l, ?_⟩
  ext q
  simp only [Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap']
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨hq, fun y hy => ?_⟩
    have h1 : ∑ i ∈ T, (a q i + b i) = 0 :=
      Finset.sum_eq_zero fun i hi => h i (Finset.mem_filter.1 hi).2
    have h2 : 0 ≤ ∑ i ∈ T, (a y i + b i) := Finset.sum_nonneg fun i _ => hy.1 i
    rw [hl, hl, h1]; linarith
  · rintro ⟨hq, h⟩
    refine ⟨hq, fun i hi => ?_⟩
    have h1 := h p hp
    rw [hlp, hl] at h1
    have h2 : ∑ i ∈ T, (a q i + b i) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hq.1 i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hq.1 i).1 h2 i
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

lemma convex_Poly : Convex ℝ (Poly a b C c) := by
  rintro x hx y hy s t hs ht hst
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := mul_nonneg hs (hx.1 i)
    have h2 := mul_nonneg ht (hy.1 i)
    have h3 : b i = s * b i + t * b i := by rw [← add_mul, hst, one_mul]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp [hx.2, hy.2, ← add_smul, hst]

/-- Every nonempty face is the smallest face of one of its points. -/
lemma face_eq_Gf {F : Set E} (hF : IsExposed ℝ (Poly a b C c) F) (hne : F.Nonempty) :
    ∃ p ∈ F, F = Gf a b C c p := by
  classical
  let N : E → ℕ := fun p => (Finset.univ.filter (fun i => a p i + b i = 0)).card
  obtain ⟨p, hpF, hmin⟩ : ∃ p ∈ F, ∀ q ∈ F, N p ≤ N q := by
    obtain ⟨p, hp, h⟩ := WellFounded.has_min (measure N).wf F hne
    exact ⟨p, hp, fun q hq => not_lt.1 (h q hq)⟩
  have hconv := hF.convex convex_Poly
  have hpP := hF.subset hpF
  refine ⟨p, hpF, Set.Subset.antisymm ?_ ?_⟩
  · intro q hq
    have hqP := hF.subset hq
    refine ⟨hqP, fun i hi => ?_⟩
    let m : E := (1/2:ℝ) • p + (1/2:ℝ) • q
    have hm : m ∈ F := hconv hpF hq (by norm_num) (by norm_num) (by norm_num)
    have hmv : ∀ j, a m j + b j = (1/2) * (a p j + b j) + (1/2) * (a q j + b j) := by
      intro j
      simp only [m, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsub : Finset.univ.filter (fun i => a m i + b i = 0) ⊆
        Finset.univ.filter (fun i => a p i + b i = 0) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hmv] at hj
      linarith [hpP.1 j, hqP.1 j]
    have heq := Finset.eq_of_subset_of_card_le hsub (hmin m hm)
    have : i ∈ Finset.univ.filter (fun i => a m i + b i = 0) := by
      rw [heq]; simp [hi]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [hmv] at this
    linarith [hpP.1 i, hqP.1 i]
  · intro q hq
    obtain ⟨l, hl⟩ := hF hne
    rw [hl] at hpF ⊢
    refine ⟨hq.1, fun y hy => (hpF.2 y hy).trans ?_⟩
    obtain ⟨ε, h0, -, h1⟩ := move hpP (sub_mem_Dir (mem_Gf_self hpP) hq)
    have h2 := hpF.2 _ h1.1
    simp only [map_sub, map_smul, smul_eq_mul] at h2
    by_contra h3
    push Not at h3
    nlinarith

lemma extreme_iff {p : E} (hp : p ∈ Poly a b C c) :
    p ∈ Set.extremePoints ℝ (Poly a b C c) ↔ Dir a b C p = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨ε, h0, h1, h2⟩ := move hp hw
    have h3 : p ∈ openSegment ℝ (p + ε • w) (p - ε • w) :=
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
    have h4 := h.2 h1.1 h2.1 h3
    simpa [h0.ne'] using h4
  · intro h
    have h1 : Gf a b C c p = {p} := by
      ext q
      constructor
      · intro hq
        have := sub_mem_Dir (mem_Gf_self hp) hq
        rw [h, Submodule.mem_bot, sub_eq_zero] at this
        exact this
      · rintro rfl; exact mem_Gf_self hp
    have := isExposed_Gf hp
    rw [h1] at this
    exact isExtreme_singleton.1 this.isExtreme

lemma eq_of_extreme {p q : E} (hp : p ∈ Set.extremePoints ℝ (Poly a b C c))
    (hq : q ∈ Poly a b C c) (h : ∀ i, a p i + b i = 0 → a q i + b i = 0) : q = p := by
  have h1 := sub_mem_Dir (mem_Gf_self hp.1) (⟨hq, h⟩ : q ∈ Gf a b C c p)
  rw [(extreme_iff hp.1).1 hp, Submodule.mem_bot, sub_eq_zero] at h1
  exact h1

/-- Transport of a face along equality of zero patterns. -/
def tr {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (a : E →ₗ[ℝ] (I → ℝ)) (b : I → ℝ) {J' : Type*} (a' : E' →ₗ[ℝ] (I → ℝ)) (b' : I → ℝ)
    (C' : E' →ₗ[ℝ] (J' → ℝ)) (c' : J' → ℝ) (F : Set E) : Set E' :=
  {q | q ∈ Poly a' b' C' c' ∧ ∃ p ∈ F, ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0}

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {J' : Type*} {a' : E' →ₗ[ℝ] (I → ℝ)} {b' : I → ℝ} {C' : E' →ₗ[ℝ] (J' → ℝ)} {c' : J' → ℝ}

lemma tr_Gf (h2 : ∀ q ∈ Poly a' b' C' c', ∃ p ∈ Poly a b C c,
      ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0)
    {p : E} {q : E'} (h : ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0) :
    tr a b a' b' C' c' (Gf a b C c p) = Gf a' b' C' c' q := by
  ext r
  constructor
  · rintro ⟨hr, s, hs, hsr⟩
    exact ⟨hr, fun i hi => (hsr i).1 (hs.2 i ((h i).2 hi))⟩
  · rintro ⟨hr, hz⟩
    obtain ⟨s, hs, hsr⟩ := h2 r hr
    exact ⟨hr, s, ⟨hs, fun i hi => (hsr i).2 (hz i ((h i).1 hi))⟩, hsr⟩

lemma tr_exposed (h1 : ∀ p ∈ Poly a b C c, ∃ q ∈ Poly a' b' C' c',
      ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0)
    (h2 : ∀ q ∈ Poly a' b' C' c', ∃ p ∈ Poly a b C c,
      ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0) {F : Set E}
    (hF : IsExposed ℝ (Poly a b C c) F) :
    IsExposed ℝ (Poly a' b' C' c') (tr a b a' b' C' c' F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [show tr a b a' b' C' c' ∅ = ∅ by ext; simp [tr]]
    exact isExposed_empty
  · obtain ⟨p, hp, hFp⟩ := face_eq_Gf hF hne
    obtain ⟨q, hq, hpq⟩ := h1 p (hF.subset hp)
    rw [hFp, tr_Gf h2 hpq]
    exact isExposed_Gf hq

lemma mem_face {F : Set E} (hF : IsExposed ℝ (Poly a b C c) F) {p q : E} (hp : p ∈ F)
    (hq : q ∈ Poly a b C c) (h : ∀ i, a p i + b i = 0 → a q i + b i = 0) : q ∈ F := by
  obtain ⟨r, hr, hFr⟩ := face_eq_Gf hF ⟨p, hp⟩
  rw [hFr] at hp ⊢
  exact ⟨hq, fun i hi => h i (hp.2 i hi)⟩

lemma tr_tr (h1 : ∀ p ∈ Poly a b C c, ∃ q ∈ Poly a' b' C' c',
      ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0) {F : Set E}
    (hF : IsExposed ℝ (Poly a b C c) F) :
    tr a' b' a b C c (tr a b a' b' C' c' F) = F := by
  ext p
  constructor
  · rintro ⟨hp, q, ⟨-, r, hr, hrq⟩, hqp⟩
    exact mem_face hF hr hp fun i hi => (hqp i).1 ((hrq i).1 hi)
  · intro hp
    obtain ⟨q, hq, hpq⟩ := h1 p (hF.subset hp)
    exact ⟨hF.subset hp, q, ⟨hq, p, hp, hpq⟩, fun i => (hpq i).symm⟩

lemma tr_mono {F G : Set E} (h : F ⊆ G) : tr a b a' b' C' c' F ⊆ tr a b a' b' C' c' G :=
  fun _ ⟨hq, p, hp, hh⟩ => ⟨hq, p, h hp, hh⟩

/-- Two polyhedra with the same set of zero patterns, and equal dimensions pattern by pattern,
are combinatorially equivalent. -/
theorem combEquiv_of_patterns
    (h1 : ∀ p ∈ Poly a b C c, ∃ q ∈ Poly a' b' C' c',
      ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0)
    (h2 : ∀ q ∈ Poly a' b' C' c', ∃ p ∈ Poly a b C c,
      ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0)
    (hd : ∀ p ∈ Poly a b C c, ∀ q ∈ Poly a' b' C' c',
      (∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0) →
      Module.finrank ℝ (Dir a b C p) = Module.finrank ℝ (Dir a' b' C' q)) :
    CombEquiv (Poly a b C c) (Poly a' b' C' c') := by
  have h1' : ∀ q ∈ Poly a' b' C' c', ∃ p ∈ Poly a b C c,
      ∀ i, a' q i + b' i = 0 ↔ a p i + b i = 0 := fun q hq => by
    obtain ⟨p, hp, h⟩ := h2 q hq
    exact ⟨p, hp, fun i => (h i).symm⟩
  have h2' : ∀ p ∈ Poly a b C c, ∃ q ∈ Poly a' b' C' c',
      ∀ i, a' q i + b' i = 0 ↔ a p i + b i = 0 := fun p hp => by
    obtain ⟨q, hq, h⟩ := h1 p hp
    exact ⟨q, hq, fun i => (h i).symm⟩
  have ext1 : ∀ p ∈ Poly a b C c, ∀ q ∈ Poly a' b' C' c',
      (∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0) →
      (p ∈ Set.extremePoints ℝ (Poly a b C c) ↔ q ∈ Set.extremePoints ℝ (Poly a' b' C' c')) := by
    intro p hp q hq h
    rw [extreme_iff hp, extreme_iff hq, ← Submodule.finrank_eq_zero (R := ℝ),
      ← Submodule.finrank_eq_zero (R := ℝ), hd p hp q hq h]
  choose f hfm hf using h1
  let φ0 : Set.extremePoints ℝ (Poly a b C c) → Set.extremePoints ℝ (Poly a' b' C' c') :=
    fun v => ⟨f v v.2.1, (ext1 v v.2.1 _ (hfm v v.2.1) (hf v v.2.1)).1 v.2⟩
  have hφ0 : ∀ v i, a v.1 i + b i = 0 ↔ a' (φ0 v).1 i + b' i = 0 := fun v => hf v v.2.1
  have hbij : Function.Bijective φ0 := by
    constructor
    · intro v w hvw
      apply Subtype.ext
      refine eq_of_extreme w.2 v.2.1 fun i hi => ?_
      rw [hφ0, hvw, ← hφ0]; exact hi
    · intro q
      obtain ⟨p, hp, hpq⟩ := h2 q q.2.1
      refine ⟨⟨p, (ext1 p hp q q.2.1 hpq).2 q.2⟩, Subtype.ext ?_⟩
      refine eq_of_extreme q.2 (φ0 _).2.1 fun i hi => ?_
      rw [← hφ0]; exact (hpq i).2 hi
  have h1 : ∀ p ∈ Poly a b C c, ∃ q ∈ Poly a' b' C' c',
      ∀ i, a p i + b i = 0 ↔ a' q i + b' i = 0 := fun p hp => ⟨f p hp, hfm p hp, hf p hp⟩
  let e : Face (Poly a b C c) ≃o Face (Poly a' b' C' c') :=
    { toFun := fun F => ⟨tr a b a' b' C' c' F.1, tr_exposed h1 h2 F.2⟩
      invFun := fun F => ⟨tr a' b' a b C c F.1, tr_exposed h1' h2' F.2⟩
      left_inv := fun F => Subtype.ext (tr_tr h1 F.2)
      right_inv := fun F => Subtype.ext (tr_tr h1' F.2)
      map_rel_iff' := by
        intro F G
        constructor
        · intro h
          have := tr_mono (a := a') (b := b') (a' := a) (b' := b) (C' := C) (c' := c)
            (show tr a b a' b' C' c' F.1 ⊆ tr a b a' b' C' c' G.1 from h)
          rw [tr_tr h1 F.2, tr_tr h1 G.2] at this
          exact this
        · intro h
          exact tr_mono h }
  refine ⟨Equiv.ofBijective φ0 hbij, e, ?_, ?_⟩
  · intro F v
    constructor
    · intro hv
      exact ⟨(φ0 v).2.1, v, hv, hφ0 v⟩
    · rintro ⟨-, p, hp, hpv⟩
      exact mem_face F.2 hp v.2.1 fun i hi => (hφ0 v i).2 ((hpv i).1 hi)
  · rintro ⟨F, hF⟩
    show faceDim (tr a b a' b' C' c' F) = faceDim F
    rcases F.eq_empty_or_nonempty with rfl | hne
    · rw [show tr a b a' b' C' c' ∅ = ∅ by ext; simp [tr]]
      simp [faceDim]
    · obtain ⟨p, hp, hFp⟩ := face_eq_Gf hF hne
      have hpP := hF.subset hp
      obtain ⟨q, hq, hpq⟩ := h1 p hpP
      rw [hFp, tr_Gf h2 hpq, faceDim, faceDim, ite_eq_left ⟨q, mem_Gf_self hq⟩,
        ite_eq_left ⟨p, mem_Gf_self hpP⟩, vectorSpan_Gf hq, vectorSpan_Gf hpP, hd p hpP q hq hpq]

end generic
