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

/-- The coordinates `x_1, ..., x_k` of a vector, indexed from `1` as in the paper; the value is `0`
at indices outside `1, ..., k`. -/
def at1 {k : ℕ} (x : Fin k → ℝ) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ k then x ⟨j - 1, by omega⟩ else 0

/-- The polytope `P_d ⊆ ℝ^{2d-3}` of Definition 5.11: a point is a triple `(x, y, z)` with
`x = (x_1, ..., x_{d-2})`, `y = (y_1, ..., y_{d-2})` and `z` real. The constraints are listed in the
order of the paper. -/
def ferrersPolytope (d : ℕ) : Set ((Fin (d - 2) → ℝ) × (Fin (d - 2) → ℝ) × ℝ) :=
  {p | (∀ j ∈ Finset.Icc 1 (d - 3), 0 ≤ at1 p.1 j - at1 p.1 (j + 1)) ∧
    (∀ j ∈ Finset.Icc 1 (d - 3), 0 ≤ at1 p.2.1 j - at1 p.2.1 (j + 1)) ∧
    (∀ j ∈ Finset.Icc 1 (d - 2), 0 ≤ at1 p.1 j ∧ 0 ≤ at1 p.2.1 j) ∧
    (∀ j ∈ Finset.Icc 1 (d - 2),
      0 ≤ (j : ℝ) * (p.2.2 + d - 1 - j) + ∑ i ∈ Finset.range (j - 1), at1 p.1 (d - 2 - i)
        - ∑ i ∈ Finset.Icc 1 j, at1 p.2.1 i) ∧
    ∑ i ∈ Finset.Icc 1 (d - 2), at1 p.2.1 i - ∑ i ∈ Finset.Icc 1 (d - 2), at1 p.1 i
      = p.2.2 * ((d : ℝ) - 1)}

/-- The Cartesian product of `k` triangles, each being the standard `2`-simplex in `ℝ^3`. -/
def triangleProduct (k : ℕ) : Set (Fin k → Fin 3 → ℝ) :=
  Set.pi Set.univ fun _ => stdSimplex ℝ (Fin 3)

/-- Conjecture 5.28 (Product of triangles) of H. Beeloo-Sauerbier Couvée and A. Neri, "Irreducible
Ferrers diagrams in the Etzion-Silberstein conjecture", arXiv:2604.27868: for all `d ≥ 3`, the
polytope `P_d` is combinatorially equivalent to the Cartesian product of `d - 2` triangles. -/
def Statement : Prop :=
  ∀ d : ℕ, 3 ≤ d → CombEquiv (ferrersPolytope d) (triangleProduct (d - 2))

section concrete

variable {k : ℕ}

lemma at1_succ (x : Fin k → ℝ) (i : Fin k) : at1 x (i + 1) = x i := by
  have := i.2
  rw [at1, dite_eq_left ⟨by omega, by omega⟩]; rfl

lemma at1_zero (x : Fin k → ℝ) : at1 x 0 = 0 := by simp [at1]

lemma at1_big (x : Fin k → ℝ) {j : ℕ} (h : k < j) : at1 x j = 0 := by
  rw [at1, dite_eq_right (by omega)]

lemma at1_add (x y : Fin k → ℝ) (j : ℕ) : at1 (x + y) j = at1 x j + at1 y j := by
  unfold at1; split_ifs <;> simp

lemma at1_smul (t : ℝ) (x : Fin k → ℝ) (j : ℕ) : at1 (t • x) j = t * at1 x j := by
  unfold at1; split_ifs <;> simp

lemma at1_nonneg {x : Fin k → ℝ} (h : ∀ i, 0 ≤ x i) (j : ℕ) : 0 ≤ at1 x j := by
  unfold at1; split_ifs
  · exact h _
  · exact le_rfl

/-- Sum of the two neighbours of the `i`-th coordinate. -/
def nb (w : Fin k → ℝ) (i : Fin k) : ℝ := at1 w i + at1 w (i + 2)

lemma nb_add (x y : Fin k → ℝ) (i : Fin k) : nb (x + y) i = nb x i + nb y i := by
  simp only [nb, at1_add]; ring

lemma nb_smul (t : ℝ) (x : Fin k → ℝ) (i : Fin k) : nb (t • x) i = t * nb x i := by
  simp only [nb, at1_smul]; ring

lemma nb_nonneg {x : Fin k → ℝ} (h : ∀ i, 0 ≤ x i) (i : Fin k) : 0 ≤ nb x i :=
  add_nonneg (at1_nonneg h _) (at1_nonneg h _)

/-- Maximum principle, by comparison with `j (k + 1 - j)`. -/
lemma max_principle {c w : Fin k → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (h : ∀ i, 2 * w i ≤ c i * nb w i) (i : Fin k) : w i ≤ 0 := by
  let H : ℕ → ℝ := fun j => (j : ℝ) * (k + 1 - j)
  have hH : ∀ i : Fin k, 1 ≤ H (i + 1) := by
    intro i
    have h1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.2
    have h2 : (0 : ℝ) ≤ i := by positivity
    simp only [H]; push_cast; nlinarith
  have : Nonempty (Fin k) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max (fun i : Fin k => w i / H (i + 1))
  set t := w m / H (m + 1) with ht
  have hle : ∀ i : Fin k, w i ≤ t * H (i + 1) := fun i =>
    (div_le_iff₀ (by linarith [hH i])).1 (hm i)
  by_cases ht0 : t ≤ 0
  · exact (hle i).trans (mul_nonpos_of_nonpos_of_nonneg ht0 (by linarith [hH i]))
  exfalso
  push Not at ht0
  have hall : ∀ j ≤ k + 1, at1 w j ≤ t * H j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [at1_zero, H]
    rcases Nat.lt_or_ge k j with h1 | h1
    · have : j = k + 1 := by omega
      subst this
      simp [at1_big w h1, H]
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      have := at1_succ w ⟨n, by omega⟩
      simp only at this
      rw [this]
      exact hle ⟨n, by omega⟩
  have h1 := hall m (by omega)
  have h2 := hall (m + 2) (by omega)
  have h3 : w m = t * H (m + 1) := by
    rw [ht, div_mul_cancel₀]; linarith [hH m]
  have h4 : nb w m ≤ t * (2 * H (m + 1) - 2) := by
    have : t * (2 * H (m + 1) - 2) = t * H m + t * H (m + 2) := by
      simp only [H]; push_cast; ring
    rw [this]; exact add_le_add h1 h2
  have h5 : 0 ≤ t * (2 * H (m + 1) - 2) := mul_nonneg ht0.le (by linarith [hH m])
  have h6 : c m * nb w m ≤ t * (2 * H (m + 1) - 2) :=
    (mul_le_mul_of_nonneg_left h4 (hc m).1).trans (mul_le_of_le_one_left h5 (hc m).2)
  have h7 := h m
  rw [h3] at h7
  linarith

lemma eq_zero_of {c w : Fin k → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (h : ∀ i, 2 * w i = c i * nb w i) : w = 0 := by
  funext i
  refine le_antisymm (max_principle hc (fun i => (h i).le) i) ?_
  have := max_principle (w := (-1 : ℝ) • w) hc (fun i => by
    rw [nb_smul]; simp only [Pi.smul_apply, smul_eq_mul]; linarith [h i]) i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simp only [Pi.zero_apply]; linarith

lemma exists_solution {c : Fin k → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (g : Fin k → ℝ) :
    ∃ w : Fin k → ℝ, ∀ i, 2 * w i = c i * nb w i + g i := by
  let T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun w i => 2 * w i - c i * nb w i
      map_add' := fun x y => by
        funext i; simp only [nb_add, Pi.add_apply]; ring
      map_smul' := fun t x => by
        funext i; simp only [nb_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    refine eq_zero_of hc fun i => ?_
    have : 2 * w i - c i * nb w i = 0 := congrFun hw i
    linarith
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj) g
  refine ⟨w, fun i => ?_⟩
  have : 2 * w i - c i * nb w i = g i := congrFun hw i
  linarith

/-- The ambient space of `P_d`, with `k = d - 2`. -/
abbrev V (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ) × ℝ

/-- Linear part of the slacks of `P_d`, sorted into `k` rows of three. -/
def aP (k : ℕ) : V k →ₗ[ℝ] (Fin k × Fin 3 → ℝ) where
  toFun p ic := ![at1 p.1 (k - ic.1) - at1 p.1 (k - ic.1 + 1),
    at1 p.2.1 (ic.1 + 1) - at1 p.2.1 (ic.1 + 2),
    ((ic.1 : ℕ) + 1 : ℝ) * p.2.2 + ∑ t ∈ Finset.range ic.1, at1 p.1 (k - t)
      - ∑ t ∈ Finset.Icc 1 ((ic.1 : ℕ) + 1), at1 p.2.1 t] ic.2
  map_add' p q := by
    funext ⟨i, c⟩
    fin_cases c <;> simp [at1_add, Finset.sum_add_distrib] <;> ring
  map_smul' t p := by
    funext ⟨i, c⟩
    fin_cases c <;> simp [at1_smul, ← Finset.mul_sum] <;> ring

/-- Constant part of the slacks. -/
def bP (k : ℕ) (ic : Fin k × Fin 3) : ℝ :=
  ![0, 0, ((ic.1 : ℕ) + 1 : ℝ) * (k - (ic.1 : ℕ))] ic.2

/-- The linear equation of `P_d`. -/
def CP (k : ℕ) : V k →ₗ[ℝ] (Unit → ℝ) where
  toFun p _ := ∑ t ∈ Finset.Icc 1 k, at1 p.2.1 t - ∑ t ∈ Finset.Icc 1 k, at1 p.1 t
    - p.2.2 * (k + 1)
  map_add' p q := by
    funext _
    simp only [Prod.fst_add, Prod.snd_add, at1_add, Finset.sum_add_distrib, Pi.add_apply]; ring
  map_smul' t p := by
    funext _
    simp only [Prod.smul_fst, Prod.smul_snd, at1_smul, ← Finset.mul_sum, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring

/-- The row map `(u, v, w) ↦ u + v + A w` with `A` tridiagonal `(-1, 2, -1)`. -/
def BP (k : ℕ) : (Fin k × Fin 3 → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun ξ i := ξ (i, 0) + ξ (i, 1) + 2 * ξ (i, 2) - nb (fun i => ξ (i, 2)) i
  map_add' x y := by
    funext i
    have : (fun i => (x + y) (i, (2 : Fin 3))) = (fun i => x (i, 2)) + fun i => y (i, 2) := rfl
    rw [this, nb_add]; simp only [Pi.add_apply]; ring
  map_smul' t x := by
    funext i
    have : (fun i => (t • x) (i, (2 : Fin 3))) = t • (fun i => x (i, 2)) := rfl
    rw [this, nb_smul]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma BP_apply (ξ : Fin k × Fin 3 → ℝ) (i : Fin k) :
    BP k ξ i = ξ (i, 0) + ξ (i, 1) + 2 * ξ (i, 2) - nb (fun i => ξ (i, 2)) i := rfl

/-- `at1` of a restricted function vanishing at `0` and `k + 1`. -/
lemma at1_restrict (f : ℕ → ℝ) (h0 : f 0 = 0) (h1 : f (k + 1) = 0) {j : ℕ} (hj : j ≤ k + 1) :
    at1 (fun i : Fin k => f (i + 1)) j = f j := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [at1_zero, h0]
  rcases Nat.lt_or_ge k j with h2 | h2
  · rw [at1_big _ h2, show j = k + 1 by omega, h1]
  · rw [at1, dite_eq_left ⟨h, h2⟩]
    simp only
    rw [show j - 1 + 1 = j by omega]

lemma BP_bP (i : Fin k) : BP k (bP k) i = 2 := by
  have h : ∀ j ≤ k + 1, at1 (fun i : Fin k => bP k (i, 2)) j = (j : ℝ) * (k + 1 - j) := by
    intro j hj
    rw [← at1_restrict (k := k) (fun j : ℕ => (j : ℝ) * (k + 1 - j)) (by simp)
      (by push_cast; ring) hj]
    congr 1
    funext i
    simp [bP]
  rw [BP_apply, nb, h _ (by omega), h _ (by omega)]
  simp [bP]; ring

lemma sum_reflect (x : Fin k → ℝ) :
    ∑ t ∈ Finset.range k, at1 x (k - t) = ∑ t ∈ Finset.Icc 1 k, at1 x t := by
  refine Finset.sum_bij' (fun t _ => k - t) (fun t _ => k - t) ?_ ?_ ?_ ?_ ?_ <;>
    intro t ht <;> simp only [Finset.mem_range, Finset.mem_Icc] at * <;> omega

lemma BP_aP {p : V k} (hp : CP k p = 0) : BP k (aP k p) = 0 := by
  funext i
  let f : ℕ → ℝ := fun j => (j : ℝ) * p.2.2 + ∑ t ∈ Finset.range (j - 1), at1 p.1 (k - t)
      - ∑ t ∈ Finset.Icc 1 j, at1 p.2.1 t
  have hp' : ∑ t ∈ Finset.Icc 1 k, at1 p.2.1 t - ∑ t ∈ Finset.Icc 1 k, at1 p.1 t
    - p.2.2 * (k + 1) = 0 := congrFun hp ()
  have hf : (fun i : Fin k => aP k p (i, 2)) = fun i : Fin k => f (i + 1) := by
    funext i; simp [aP, f]
  have f1 : f (k + 1) = 0 := by
    simp only [f, Nat.add_sub_cancel]
    rw [sum_reflect, Finset.sum_Icc_succ_top (by omega), at1_big _ (Nat.lt_succ_self k)]
    push_cast; linarith
  have f0 : f 0 = 0 := by simp [f]
  rw [BP_apply, nb, hf, at1_restrict f f0 f1 (by omega), at1_restrict f f0 f1 (by omega)]
  have e2 : aP k p (i, 2) = f (i + 1) := congrFun hf i
  rw [e2]
  have e0 : aP k p (i, 0) = at1 p.1 (k - i) - at1 p.1 (k - i + 1) := by simp [aP]
  have e1 : aP k p (i, 1) = at1 p.2.1 (i + 1) - at1 p.2.1 (i + 2) := by simp [aP]
  rw [e0, e1]
  have hi := i.2
  generalize (i : ℕ) = n at *
  rcases n with _ | n
  · simp only [f, Pi.zero_apply]
    simp [Finset.sum_Icc_succ_top, at1_big p.1 (Nat.lt_succ_self k)]
    ring
  · simp only [f, Pi.zero_apply]
    rw [Finset.sum_Icc_succ_top (b := n + 1 + 1) (by omega),
      Finset.sum_Icc_succ_top (b := n + 1) (by omega),
      show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 2 - 1 = n + 1 + 1 by omega,
      show n + 1 - 1 = n by omega, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n,
      show k - (n + 1) + 1 = k - n by omega]
    push_cast; ring

lemma aP_injective {p : V k} (hC : CP k p = 0) (ha : aP k p = 0) : p = 0 := by
  obtain ⟨x, y, z⟩ := p
  have hx : ∀ n ≤ k, at1 x (k - n + 1) = 0 := by
    intro n
    induction n with
    | zero => intro _; exact at1_big _ (by omega)
    | succ n ih =>
      intro hn
      have := congrFun ha (⟨n, by omega⟩, 0)
      simp [aP] at this
      rw [show k - (n + 1) + 1 = k - n by omega]
      linarith [ih (by omega)]
  have hy : ∀ n ≤ k, at1 y (k - n + 1) = 0 := by
    intro n
    induction n with
    | zero => intro _; exact at1_big _ (by omega)
    | succ n ih =>
      intro hn
      have := congrFun ha (⟨k - (n + 1), by omega⟩, 1)
      simp [aP] at this
      have h2 := ih (by omega)
      rw [show k - n + 1 = k - (n + 1) + 2 by omega] at h2
      linarith
  have hx0 : x = 0 := by
    funext i
    have := hx (k - i) (by omega)
    rwa [show k - (k - (i : ℕ)) + 1 = i + 1 by omega, at1_succ] at this
  have hy0 : y = 0 := by
    funext i
    have := hy (k - i) (by omega)
    rwa [show k - (k - (i : ℕ)) + 1 = i + 1 by omega, at1_succ] at this
  subst hx0 hy0
  have hz : ∑ t ∈ Finset.Icc 1 k, at1 (0 : Fin k → ℝ) t - ∑ t ∈ Finset.Icc 1 k,
    at1 (0 : Fin k → ℝ) t - z * (k + 1) = 0 := congrFun hC ()
  have : z = 0 := by
    have h0 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [sub_self, zero_sub, neg_eq_zero] at hz
    exact (mul_eq_zero.1 hz).resolve_right h0
  rw [this]; rfl

lemma aP_surj {ξ : Fin k × Fin 3 → ℝ} (h : BP k ξ = 0) : ∃ p : V k, CP k p = 0 ∧ aP k p = ξ := by
  let u : Fin k → ℝ := fun i => ξ (i, 0)
  let v : Fin k → ℝ := fun i => ξ (i, 1)
  let x : Fin k → ℝ := fun m => ∑ t ∈ Finset.range (k - m), at1 u (t + 1)
  let y : Fin k → ℝ := fun m => ∑ t ∈ Finset.Ico (m + 1 : ℕ) (k + 1), at1 v t
  let z : ℝ := (∑ t ∈ Finset.Icc 1 k, at1 y t - ∑ t ∈ Finset.Icc 1 k, at1 x t) / (k + 1)
  have hx : ∀ n ≤ k, 0 < n → at1 x (k - n + 1) = ∑ t ∈ Finset.range n, at1 u (t + 1) := by
    intro n hn hn0
    have := at1_succ x ⟨k - n, by omega⟩
    simp only [x] at this ⊢
    rw [this, show k - (k - n) = n by omega]
  have hy : ∀ n ≤ k, at1 y (n + 1) = ∑ t ∈ Finset.Ico (n + 1) (k + 1), at1 v t := by
    intro n hn
    rcases hn.lt_or_eq with h | rfl
    · exact at1_succ y ⟨n, h⟩
    · rw [at1_big _ (by omega)]; simp
  have hC : CP k (x, y, z) = 0 := by
    funext _
    show ∑ t ∈ Finset.Icc 1 k, at1 y t - ∑ t ∈ Finset.Icc 1 k, at1 x t - z * (k + 1) = 0
    have h0 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [z]; rw [div_mul_cancel₀ _ h0, sub_self]
  refine ⟨(x, y, z), hC, ?_⟩
  have e0 : ∀ i : Fin k, aP k (x, y, z) (i, 0) = ξ (i, 0) := by
    intro i
    have hi := i.2
    have h1 : aP k (x, y, z) (i, 0) = at1 x (k - i) - at1 x (k - i + 1) := by simp [aP]
    have h2 := hx (i + 1) (by omega) (by omega)
    rw [show k - ((i : ℕ) + 1) + 1 = k - i by omega, Finset.sum_range_succ, at1_succ u i] at h2
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h3 | h3
    · rw [h3, at1_big x (by omega)]; simp [u]
    · rw [hx i (by omega) h3]; simp [u]
  have e1 : ∀ i : Fin k, aP k (x, y, z) (i, 1) = ξ (i, 1) := by
    intro i
    have hi := i.2
    have h1 : aP k (x, y, z) (i, 1) = at1 y (i + 1) - at1 y (i + 1 + 1) := by simp [aP]
    rw [h1, hy _ (by omega), hy _ (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega),
      at1_succ v i]
    simp [v]
  have hB := BP_aP hC
  let w : Fin k → ℝ := (fun i => aP k (x, y, z) (i, 2)) + (-1 : ℝ) • fun i => ξ (i, 2)
  have hw : w = 0 := by
    refine eq_zero_of (c := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) fun i => ?_
    have h1 := congrFun hB i
    have h2 := congrFun h i
    rw [BP_apply, e0, e1] at h1
    rw [BP_apply] at h2
    simp only [w, nb_add, nb_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.zero_apply] at h1 h2
    linarith
  funext ⟨i, c⟩
  fin_cases c
  · exact e0 i
  · exact e1 i
  · have := congrFun hw i
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    show aP k (x, y, z) (i, 2) = ξ (i, 2)
    linarith

/-- Vectors vanishing where `s` vanishes. -/
def VS {I : Type*} (s : I → ℝ) : Submodule ℝ (I → ℝ) where
  carrier := {ξ | ∀ i, s i = 0 → ξ i = 0}
  add_mem' := fun h1 h2 i hi => by simp [h1 i hi, h2 i hi]
  zero_mem' := by simp
  smul_mem' := fun t x h i hi => by simp [h i hi]

lemma finrank_Dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Type*} [Fintype I] {a : E →ₗ[ℝ] (I → ℝ)} {b : I → ℝ} {C : E →ₗ[ℝ] (J → ℝ)}
    (B : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hinj : ∀ w, C w = 0 → a w = 0 → w = 0)
    (him : ∀ w, C w = 0 → B (a w) = 0) (hsur : ∀ ξ, B ξ = 0 → ∃ w, C w = 0 ∧ a w = ξ)
    (p : E) (hsol : ∀ r, ∃ ξ ∈ VS (fun i => a p i + b i), B ξ = r) :
    k + Module.finrank ℝ (Dir a b C p) = Module.finrank ℝ (VS (fun i => a p i + b i)) := by
  let g := B.domRestrict (VS (fun i => a p i + b i))
  have hg : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    obtain ⟨ξ, h1, h2⟩ := hsol r
    exact ⟨⟨ξ, h1⟩, h2⟩
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, finrank_top, Module.finrank_fin_fun] at h
  rw [← h]
  congr 1
  let m : Dir a b C p →ₗ[ℝ] LinearMap.ker g :=
    { toFun := fun w => ⟨⟨a w.1, w.2.2⟩, him _ w.2.1⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun t x => by ext; simp }
  refine (LinearEquiv.ofBijective m ⟨?_, ?_⟩).finrank_eq
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have : a w.1 = 0 := congrArg (fun q => q.1.1) hw
    exact Subtype.ext (hinj _ w.2.1 this)
  · rintro ⟨⟨ξ, h1⟩, h2⟩
    obtain ⟨w, h3, h4⟩ := hsur ξ h2
    refine ⟨⟨w, h3, fun i hi => ?_⟩, ?_⟩
    · rw [h4]; exact h1 i hi
    · apply Subtype.ext; apply Subtype.ext; exact h4

/-- Linear part of the slacks of the product of triangles. -/
def aQ (k : ℕ) : (Fin k → Fin 3 → ℝ) →ₗ[ℝ] (Fin k × Fin 3 → ℝ) where
  toFun q ic := q ic.1 ic.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Row sums. -/
def CQ (k : ℕ) : (Fin k → Fin 3 → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun q i := q i 0 + q i 1 + q i 2
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' t x := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Row sums, on the slack space. -/
def BQ (k : ℕ) : (Fin k × Fin 3 → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun q i := q (i, 0) + q (i, 1) + q (i, 2)
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' t x := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma triangleProduct_eq : triangleProduct k = Poly (aQ k) 0 (CQ k) (fun _ => 1) := by
  ext q
  simp only [triangleProduct, Set.mem_pi, Set.mem_univ, true_imp_iff, stdSimplex,
    Set.mem_ofPred_eq, Fin.sum_univ_three, Poly]
  constructor
  · intro h
    exact ⟨fun ic => by simpa [aQ] using (h ic.1).1 ic.2, funext fun i => (h i).2⟩
  · rintro ⟨h1, h2⟩ i
    exact ⟨fun c => by simpa [aQ] using h1 (i, c), congrFun h2 i⟩

lemma ferrers_eq {d : ℕ} (hd : 3 ≤ d) :
    ferrersPolytope d = Poly (aP (d - 2)) (bP (d - 2)) (CP (d - 2)) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  ext ⟨x, y, z⟩
  simp only [ferrersPolytope, Poly, Set.mem_ofPred_eq, Finset.mem_Icc]
  have hk : k + 2 - 2 = k := rfl
  have hk3 : k + 2 - 3 = k - 1 := by omega
  rw [hk3]
  have hCeq : CP (k + 2 - 2) (x, y, z) = 0 ↔
      ∑ i ∈ Finset.Icc 1 (k + 2 - 2), at1 y i - ∑ i ∈ Finset.Icc 1 (k + 2 - 2), at1 x i
        = z * (((k + 2 : ℕ) : ℝ) - 1) := by
    have h0 : CP (k + 2 - 2) (x, y, z) () = ∑ i ∈ Finset.Icc 1 (k + 2 - 2), at1 y i
      - ∑ i ∈ Finset.Icc 1 (k + 2 - 2), at1 x i - z * ((k : ℝ) + 1) := rfl
    constructor
    · intro h
      have := congrFun h ()
      rw [h0] at this
      simp only [Pi.zero_apply] at this
      rw [sub_eq_zero.1 this]; push_cast; ring
    · intro h
      funext u
      show CP (k + 2 - 2) (x, y, z) () = 0
      rw [h0, h]; push_cast; ring
  rw [hCeq]
  have e0 : ∀ i : Fin k, aP (k + 2 - 2) (x, y, z) (i, 0) + bP (k + 2 - 2) (i, 0)
      = at1 x (k - i) - at1 x (k - i + 1) := by intro i; simp [aP, bP]
  have e1 : ∀ i : Fin k, aP (k + 2 - 2) (x, y, z) (i, 1) + bP (k + 2 - 2) (i, 1)
      = at1 y (i + 1) - at1 y (i + 2) := by intro i; simp [aP, bP]
  have e2 : ∀ i : Fin k, aP (k + 2 - 2) (x, y, z) (i, 2) + bP (k + 2 - 2) (i, 2)
      = (((i + 1 : ℕ)) : ℝ) * (z + ((k + 2 : ℕ) : ℝ) - 1 - ((i + 1 : ℕ) : ℝ))
        + ∑ t ∈ Finset.range (i + 1 - 1), at1 x (k + 2 - 2 - t)
        - ∑ t ∈ Finset.Icc 1 ((i : ℕ) + 1), at1 y t := by
    intro i; simp [aP, bP]; ring
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, h5⟩
    rintro ⟨i, c⟩
    have hi : (i : ℕ) < k := i.2
    fin_cases c
    · refine le_of_le_of_eq ?_ (e0 i).symm
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · rw [h, at1_big x (show k + 2 - 2 < k - 0 + 1 by omega), sub_zero]
        exact (h3 _ ⟨by omega, by omega⟩).1
      · exact h1 _ ⟨by omega, by omega⟩
    · refine le_of_le_of_eq ?_ (e1 i).symm
      rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h | h
      · exact h2 _ ⟨by omega, by omega⟩
      · rw [at1_big y (show k + 2 - 2 < (i : ℕ) + 2 by omega), sub_zero]
        exact (h3 _ ⟨by omega, by omega⟩).2
    · exact le_of_le_of_eq (h4 _ ⟨by omega, by omega⟩) (e2 i).symm
  · rintro ⟨h, h5⟩
    have g0 : ∀ j, 1 ≤ j → j ≤ k → at1 x (j + 1) ≤ at1 x j := by
      intro j h1 h2
      have := le_of_le_of_eq (h (⟨k - j, by omega⟩, 0)) (e0 ⟨k - j, by omega⟩)
      simp only [show k - (k - j) = j by omega] at this
      linarith
    have g1 : ∀ j, 1 ≤ j → j ≤ k → at1 y (j + 1) ≤ at1 y j := by
      intro j h1 h2
      have := le_of_le_of_eq (h (⟨j - 1, by omega⟩, 1)) (e1 ⟨j - 1, by omega⟩)
      simp only [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at this
      linarith
    have pos : ∀ f : ℕ → ℝ, f (k + 1) = 0 → (∀ j, 1 ≤ j → j ≤ k → f (j + 1) ≤ f j) →
        ∀ j, 1 ≤ j → j ≤ k → 0 ≤ f j := by
      intro f hf hm j h1 h2
      have : ∀ n, n < k → 0 ≤ f (k - n) := by
        intro n
        induction n with
        | zero => intro hn; have := hm k (by omega) le_rfl; rw [hf] at this; simpa using this
        | succ n ih =>
          intro hn
          have h3 := hm (k - (n + 1)) (by omega) (by omega)
          rw [show k - (n + 1) + 1 = k - n by omega] at h3
          exact (ih (by omega)).trans h3
      have := this (k - j) (by omega)
      rwa [show k - (k - j) = j by omega] at this
    refine ⟨fun j hj => sub_nonneg.2 (g0 j hj.1 (by omega)),
      fun j hj => sub_nonneg.2 (g1 j hj.1 (by omega)),
      fun j hj => ⟨pos _ (at1_big x (by omega)) g0 j hj.1 (by omega),
        pos _ (at1_big y (by omega)) g1 j hj.1 (by omega)⟩, fun j hj => ?_, h5⟩
    have := le_of_le_of_eq (h (⟨j - 1, by omega⟩, 2)) (e2 ⟨j - 1, by omega⟩)
    simp only [show j - 1 + 1 = j by omega] at this
    exact this

/-- The slacks of a point of `P_d` satisfy the row equations. -/
lemma row_eq {p : V k} (hp : p ∈ Poly (aP k) (bP k) (CP k) 0) (i : Fin k) :
    (aP k p + bP k) (i, 0) + (aP k p + bP k) (i, 1) + 2 * (aP k p + bP k) (i, 2)
      = 2 + nb (fun i => (aP k p + bP k) (i, 2)) i := by
  have h1 : BP k (aP k p + bP k) i = 2 := by
    rw [map_add, BP_aP hp.2, zero_add, BP_bP]
  rw [BP_apply] at h1; linarith

lemma forward {p : V k} (hp : p ∈ Poly (aP k) (bP k) (CP k) 0) :
    ∃ q ∈ Poly (aQ k) 0 (CQ k) (fun _ => 1),
      ∀ ic, aP k p ic + bP k ic = 0 ↔ aQ k q ic + (0 : Fin k × Fin 3 → ℝ) ic = 0 := by
  set s := aP k p + bP k with hs
  have hs0 : ∀ ic, 0 ≤ s ic := hp.1
  have hN : ∀ i, 0 < 2 + nb (fun i => s (i, 2)) i := fun i => by
    linarith [nb_nonneg (x := fun i => s (i, 2)) (fun i => hs0 _) i]
  refine ⟨fun i c => ![s (i, 0), s (i, 1), 2 * s (i, 2)] c / (2 + nb (fun i => s (i, 2)) i),
    ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, c⟩
    simp only [aQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, add_zero]
    refine div_nonneg ?_ (hN i).le
    fin_cases c
    · exact hs0 _
    · exact hs0 _
    · exact mul_nonneg zero_le_two (hs0 _)
  · funext i
    show s (i, 0) / _ + s (i, 1) / _ + 2 * s (i, 2) / _ = 1
    rw [← add_div, ← add_div, row_eq hp i, div_self (hN i).ne']
  · rintro ⟨i, c⟩
    show s (i, c) = 0 ↔ _
    simp only [aQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, add_zero, div_eq_zero_iff,
      (hN i).ne', or_false]
    fin_cases c <;> simp

lemma backward {q : Fin k → Fin 3 → ℝ} (hq : q ∈ Poly (aQ k) 0 (CQ k) (fun _ => 1)) :
    ∃ p ∈ Poly (aP k) (bP k) (CP k) 0,
      ∀ ic, aP k p ic + bP k ic = 0 ↔ aQ k q ic + (0 : Fin k × Fin 3 → ℝ) ic = 0 := by
  have q0 : ∀ i c, 0 ≤ q i c := fun i c => by simpa [aQ] using hq.1 (i, c)
  have q1 : ∀ i, q i 0 + q i 1 + q i 2 = 1 := fun i => congrFun hq.2 i
  have hc : ∀ i, 0 ≤ q i 2 ∧ q i 2 ≤ 1 := fun i =>
    ⟨q0 i 2, by linarith [q0 i 0, q0 i 1, q1 i]⟩
  obtain ⟨w, hw⟩ := exists_solution hc (fun i => 2 * q i 2)
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    have := max_principle (w := (-1 : ℝ) • w) hc (fun i => by
      rw [nb_smul]; simp only [Pi.smul_apply, smul_eq_mul]; linarith [hw i, q0 i 2]) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hN : ∀ i, 0 < 2 + nb w i := fun i => by linarith [nb_nonneg hw0 i]
  let ξ : Fin k × Fin 3 → ℝ := fun ic =>
    ![q ic.1 0 * (2 + nb w ic.1), q ic.1 1 * (2 + nb w ic.1), w ic.1] ic.2
  have hξ : BP k (ξ - bP k) = 0 := by
    funext i
    have h1 : BP k ξ i = 2 := by
      rw [BP_apply]
      show q i 0 * (2 + nb w i) + q i 1 * (2 + nb w i) + 2 * w i - nb w i = 2
      rw [hw i]
      linear_combination (2 + nb w i) * q1 i
    rw [map_sub, Pi.sub_apply, h1, BP_bP]; simp
  obtain ⟨p, hp1, hp2⟩ := aP_surj hξ
  have hp3 : ∀ ic, aP k p ic + bP k ic = ξ ic := fun ic => by rw [hp2]; simp
  refine ⟨p, ⟨?_, hp1⟩, ?_⟩
  · rintro ⟨i, c⟩
    rw [hp3]
    fin_cases c
    · exact mul_nonneg (q0 i 0) (hN i).le
    · exact mul_nonneg (q0 i 1) (hN i).le
    · exact hw0 i
  · rintro ⟨i, c⟩
    rw [hp3]
    show _ ↔ q i c + 0 = 0
    rw [add_zero]
    fin_cases c
    · show q i 0 * (2 + nb w i) = 0 ↔ q i 0 = 0
      simp [(hN i).ne']
    · show q i 1 * (2 + nb w i) = 0 ↔ q i 1 = 0
      simp [(hN i).ne']
    · show w i = 0 ↔ q i 2 = 0
      have h2 : 2 * w i = q i 2 * (2 + nb w i) := by rw [hw i]; ring
      constructor
      · intro h
        rw [h, mul_zero] at h2
        exact (mul_eq_zero.1 h2.symm).resolve_right (hN i).ne'
      · intro h
        rw [h, zero_mul] at h2
        linarith

open scoped Classical in
lemma solP {p : V k} (hp : p ∈ Poly (aP k) (bP k) (CP k) 0) (r : Fin k → ℝ) :
    ∃ ξ ∈ VS (fun ic => aP k p ic + bP k ic), BP k ξ = r := by
  set s := aP k p + bP k with hs
  have hs0 : ∀ ic, 0 ≤ s ic := hp.1
  have hrow : ∀ i, s (i, 2) = 0 → s (i, 0) = 0 → s (i, 1) ≠ 0 := by
    intro i h2 h0 h1
    have h3 := row_eq hp i
    rw [← hs, h0, h1, h2] at h3
    linarith [nb_nonneg (x := fun i => s (i, 2)) (fun i => hs0 _) i]
  let c : Fin k → ℝ := fun i => if s (i, 2) = 0 then 0 else 1
  have hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 := fun i => by
    simp only [c]; split_ifs <;> norm_num
  obtain ⟨w, hw⟩ := exists_solution hc (fun i => c i * r i)
  let ξ : Fin k × Fin 3 → ℝ := fun ic =>
    ![if s (ic.1, 0) = 0 then 0 else r ic.1 - (2 * w ic.1 - nb w ic.1),
      if s (ic.1, 0) = 0 then r ic.1 - (2 * w ic.1 - nb w ic.1) else 0, w ic.1] ic.2
  have hw2 : ∀ i, s (i, 2) = 0 → w i = 0 := by
    intro i h
    have := hw i
    simp only [c, h, ite_true, zero_mul, add_zero] at this
    linarith
  have hw3 : ∀ i, s (i, 2) ≠ 0 → r i - (2 * w i - nb w i) = 0 := by
    intro i h
    have := hw i
    simp only [c, h, ite_false, one_mul] at this
    linarith
  refine ⟨ξ, ?_, ?_⟩
  · rintro ⟨i, j⟩ hi
    change s (i, j) = 0 at hi
    fin_cases j
    · show (if s (i, 0) = 0 then 0 else r i - (2 * w i - nb w i)) = 0
      split_ifs with h
      · rfl
      · exact absurd hi h
    · show (if s (i, 0) = 0 then r i - (2 * w i - nb w i) else 0) = 0
      split_ifs with h
      · exact hw3 i fun h2 => hrow i h2 h hi
      · rfl
    · exact hw2 i hi
  · funext i
    rw [BP_apply]
    show (if s (i, 0) = 0 then 0 else r i - (2 * w i - nb w i))
      + (if s (i, 0) = 0 then r i - (2 * w i - nb w i) else 0) + 2 * w i - nb w i = r i
    split_ifs <;> ring

open scoped Classical in
lemma solQ {q : Fin k → Fin 3 → ℝ} (hq : q ∈ Poly (aQ k) 0 (CQ k) (fun _ => 1))
    (r : Fin k → ℝ) :
    ∃ ξ ∈ VS (fun ic => aQ k q ic + (0 : Fin k × Fin 3 → ℝ) ic), BQ k ξ = r := by
  have q1 : ∀ i, q i 0 + q i 1 + q i 2 = 1 := fun i => congrFun hq.2 i
  have : ∀ i, ∃ c, q i c ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    have := q1 i
    rw [h, h, h] at this
    norm_num at this
  choose c hc using this
  refine ⟨fun ic => if ic.2 = c ic.1 then r ic.1 else 0, ?_, ?_⟩
  · rintro ⟨i, j⟩ hi
    have hi' : q i j = 0 := by simpa [aQ] using hi
    show (if j = c i then r i else 0) = 0
    split_ifs with h
    · exact absurd (h ▸ hi') (hc i)
    · rfl
  · funext i
    show (if 0 = c i then r i else 0) + (if 1 = c i then r i else 0)
      + (if 2 = c i then r i else 0) = r i
    generalize c i = j
    fin_cases j <;> simp

end concrete

theorem solution : Statement := by
  intro d hd
  rw [ferrers_eq hd, triangleProduct_eq]
  refine combEquiv_of_patterns (fun p hp => forward hp) (fun q hq => backward hq) ?_
  intro p hp q hq h
  have h1 := finrank_Dir (b := bP (d - 2)) (BP (d - 2)) (fun w => aP_injective)
    (fun w => BP_aP) (fun ξ => aP_surj) p (solP hp)
  have h2 := finrank_Dir (a := aQ (d - 2)) (b := 0) (C := CQ (d - 2)) (BQ (d - 2))
    (fun w _ ha => by funext i c; exact congrFun ha (i, c)) (fun w hw => hw)
    (fun ξ hξ => ⟨fun i c => ξ (i, c), hξ, rfl⟩) q (solQ hq)
  have h3 : VS (fun i => aP (d - 2) p i + bP (d - 2) i)
      = VS (fun i => aQ (d - 2) q i + (0 : Fin (d - 2) × Fin 3 → ℝ) i) := by
    ext ξ
    exact forall_congr' fun i => by rw [h i]
  rw [h3] at h1
  exact Nat.add_left_cancel (h1.trans h2.symm)

end Swarm
