import Mathlib
namespace Swarm
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Finset

/-- Number of positions in which two injections differ. -/
def hd {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι ↪ α) : ℕ :=
  (univ.filter fun i => x i ≠ y i).card

section S1
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- `y` arises from `x` by changing coordinate `i` to the unused value `b`. -/
def Mv (x : ι ↪ α) (i : ι) (b : α) (y : ι ↪ α) : Prop :=
  (∀ l, x l ≠ b) ∧ y i = b ∧ ∀ l, l ≠ i → y l = x l

omit [Fintype ι] [Fintype α] [DecidableEq α] in
lemma mv_exists (x : ι ↪ α) (i : ι) (b : α) (hb : ∀ l, x l ≠ b) : ∃ y, Mv x i b y := by
  refine ⟨⟨fun l => if l = i then b else x l, ?_⟩, hb, if_pos rfl, fun l hl => if_neg hl⟩
  intro p q h
  dsimp only at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd h.symm (hb q)
  · exact absurd h (hb p)
  · exact x.injective h

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
lemma mv_unique {x y y' : ι ↪ α} {i : ι} {b : α} (h : Mv x i b y) (h' : Mv x i b y') : y = y' := by
  ext l
  by_cases hl : l = i
  · rw [hl, h.2.1, h'.2.1]
  · rw [h.2.2 l hl, h'.2.2 l hl]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
lemma mv_symm {x y : ι ↪ α} {i : ι} {b : α} (h : Mv x i b y) : Mv y i (x i) x := by
  refine ⟨fun l hl => ?_, rfl, fun l hl => (h.2.2 l hl).symm⟩
  by_cases h1 : l = i
  · rw [h1, h.2.1] at hl; exact h.1 i hl.symm
  · rw [h.2.2 l h1] at hl; exact h1 (x.injective hl)

omit [Fintype α] [DecidableEq ι] in
lemma hd_one_iff {x y : ι ↪ α} : hd x y = 1 ↔ ∃ i b, Mv x i b y := by
  unfold hd
  rw [card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have h1 : ∀ l, x l ≠ y l ↔ l = i := fun l => by
      have := congrArg (l ∈ ·) hi
      simpa using this
    have h2 : ∀ l, l ≠ i → y l = x l := fun l hl => by
      by_contra h; exact hl ((h1 l).1 (Ne.symm h))
    refine ⟨i, y i, fun l hl => ?_, rfl, h2⟩
    by_cases h : l = i
    · subst h; exact (h1 l).2 rfl hl
    · rw [← h2 l h] at hl; exact h (y.injective hl)
  · rintro ⟨i, b, hb, h1, h2⟩
    refine ⟨i, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; by_contra hl; exact h (h2 l hl).symm
    · rintro rfl; rw [h1]; exact hb l

omit [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq ι] in
lemma mv_ne {x y : ι ↪ α} {i : ι} {b : α} (h : Mv x i b y) : y ≠ x := by
  rintro rfl; exact h.1 i h.2.1

/-- adjacency of two neighbours -/
lemma mv_adj_iff {x u v : ι ↪ α} {i j : ι} {b e : α} (hu : Mv x i b u) (hv : Mv x j e v) (hne : u ≠ v) :
    hd u v = 1 ↔ i = j := by
  rw [hd_one_iff]
  constructor
  · rintro ⟨p, c, h⟩
    by_contra hij
    have h1 : v i ≠ u i := by rw [hv.2.2 i hij, hu.2.1]; exact hu.1 i
    have h2 : v j ≠ u j := by rw [hv.2.1, hu.2.2 j (Ne.symm hij)]; exact (hv.1 j).symm
    have h3 : i = p := by by_contra hh; exact h1 (h.2.2 i hh)
    have h4 : j = p := by by_contra hh; exact h2 (h.2.2 j hh)
    exact hij (h3.trans h4.symm)
  · rintro rfl
    have hbe : e ≠ b := by rintro rfl; exact hne (mv_unique hu hv)
    refine ⟨i, e, fun l hl => ?_, hv.2.1, fun l hl => by rw [hv.2.2 l hl, hu.2.2 l hl]⟩
    by_cases h : l = i
    · rw [h, hu.2.1] at hl; exact hbe hl.symm
    · rw [hu.2.2 l h] at hl; exact hv.1 l hl

/-- second common neighbour -/
lemma mv_common_iff {x u v : ι ↪ α} {i j : ι} {b e : α} (hu : Mv x i b u) (hv : Mv x j e v) (hij : i ≠ j) :
    (∃ z, z ≠ x ∧ hd u z = 1 ∧ hd v z = 1) ↔ b ≠ e := by
  constructor
  · rintro ⟨z, hz, h1, h2⟩ rfl
    obtain ⟨p, c, hp⟩ := hd_one_iff.1 h1
    obtain ⟨q, d, hq⟩ := hd_one_iff.1 h2
    have ui := hu.2.1
    have vj := hv.2.1
    have uj := hu.2.2 j (Ne.symm hij)
    have vi := hv.2.2 i hij
    by_cases hpi : p = i
    · by_cases hqj : q = j
      · subst hpi; subst hqj
        apply hz
        ext l
        by_cases hl : l = p
        · subst hl; rw [hq.2.2 l hij, vi]
        · rw [hp.2.2 l hl, hu.2.2 l hl]
      · subst hpi
        have a1 : z j = x j := by rw [hp.2.2 j (Ne.symm hij), uj]
        have a2 : z j = b := by rw [hq.2.2 j (Ne.symm hqj), vj]
        exact hu.1 j (a1.symm.trans a2)
    · have a1 : z i = b := by rw [hp.2.2 i (Ne.symm hpi), ui]
      by_cases hqi : q = i
      · subst hqi
        have a2 : z j = b := by rw [hq.2.2 j (Ne.symm hij), vj]
        exact hij (z.injective (a1.trans a2.symm))
      · have a2 : z i = x i := by rw [hq.2.2 i (Ne.symm hqi), vi]
        exact hu.1 i (a2.symm.trans a1)
  · intro hbe
    have h0 : ∀ l, u l ≠ e := fun l hl => by
      by_cases h : l = i
      · rw [h, hu.2.1] at hl; exact hbe hl
      · rw [hu.2.2 l h] at hl; exact hv.1 l hl
    obtain ⟨z, hz⟩ := mv_exists u j e h0
    refine ⟨z, ?_, hd_one_iff.2 ⟨_, _, hz⟩, hd_one_iff.2 ⟨i, b, fun l hl => ?_, ?_, fun l hl => ?_⟩⟩
    · rintro rfl; exact hv.1 j hz.2.1
    · by_cases h : l = j
      · rw [h, hv.2.1] at hl; exact hbe hl.symm
      · rw [hv.2.2 l h] at hl; exact hu.1 l hl
    · rw [hz.2.2 i hij, hu.2.1]
    · by_cases h : l = j
      · rw [h, hz.2.1, hv.2.1]
      · rw [hz.2.2 l h, hu.2.2 l hl, hv.2.2 l h]

/-- Local structure at a vertex. -/
lemma local1 (φ : (ι ↪ α) ≃ (ι ↪ α)) (hφ : ∀ x y, hd x y = 1 ↔ hd (φ x) (φ y) = 1) (x : ι ↪ α)
    (hx : ∃ b, ∀ l, x l ≠ b) (hι : Nonempty ι) :
    ∃ (s : ι → ι) (t : α → α), Function.Injective s ∧ (∀ b e, (∀ l, x l ≠ b) → (∀ l, x l ≠ e) → t b = t e → b = e) ∧
      ∀ i b y, Mv x i b y → Mv (φ x) (s i) (t b) (φ y) := by
  classical
  have key : ∀ i b, (∀ l, x l ≠ b) → ∃ p : ι × α, ∀ y, Mv x i b y → Mv (φ x) p.1 p.2 (φ y) := by
    intro i b hb
    obtain ⟨y, hy⟩ := mv_exists x i b hb
    obtain ⟨p, c, h⟩ := hd_one_iff.1 ((hφ x y).1 (hd_one_iff.2 ⟨i, b, hy⟩))
    exact ⟨(p, c), fun y' hy' => by rw [mv_unique hy' hy]; exact h⟩
  haveI : Nonempty (ι × α) := ⟨(hι.some, hx.choose)⟩
  choose! P hP using key
  obtain ⟨b0, hb0⟩ := hx
  obtain ⟨i0⟩ := hι
  have hs : ∀ i b, (∀ l, x l ≠ b) → (P i b).1 = (P i b0).1 := by
    intro i b hb
    by_cases h : b = b0
    · rw [h]
    obtain ⟨y, hy⟩ := mv_exists x i b hb
    obtain ⟨y', hy'⟩ := mv_exists x i b0 hb0
    have hne : y ≠ y' := by rintro rfl; exact h (hy.2.1.symm.trans hy'.2.1)
    have := (mv_adj_iff hy hy' hne).2 rfl
    exact (mv_adj_iff (hP i b hb y hy) (hP i b0 hb0 y' hy') (φ.injective.ne hne)).1 ((hφ _ _).1 this)
  have hsi : ∀ i j b e, (∀ l, x l ≠ b) → (∀ l, x l ≠ e) → i ≠ j → (P i b).1 ≠ (P j e).1 := by
    intro i j b e hb he hij h
    obtain ⟨y, hy⟩ := mv_exists x i b hb
    obtain ⟨y', hy'⟩ := mv_exists x j e he
    have hne : y ≠ y' := by
      rintro rfl
      exact hy.1 i ((hy'.2.2 i hij).symm.trans hy.2.1)
    exact hij ((mv_adj_iff hy hy' hne).1 ((hφ _ _).2
      ((mv_adj_iff (hP i b hb y hy) (hP j e he y' hy') (φ.injective.ne hne)).2 h)))
  have hcom : ∀ i j b e, (∀ l, x l ≠ b) → (∀ l, x l ≠ e) → i ≠ j → (b ≠ e ↔ (P i b).2 ≠ (P j e).2) := by
    intro i j b e hb he hij
    obtain ⟨y, hy⟩ := mv_exists x i b hb
    obtain ⟨y', hy'⟩ := mv_exists x j e he
    rw [← mv_common_iff hy hy' hij,
      ← mv_common_iff (hP i b hb y hy) (hP j e he y' hy') (hsi i j b e hb he hij)]
    constructor
    · rintro ⟨z, h1, h2, h3⟩
      exact ⟨φ z, φ.injective.ne h1, (hφ _ _).1 h2, (hφ _ _).1 h3⟩
    · rintro ⟨z, h1, h2, h3⟩
      refine ⟨φ.symm z, fun h => h1 (by rw [← h]; simp), (hφ _ _).2 (by simpa using h2), (hφ _ _).2 (by simpa using h3)⟩
  have ht : ∀ i b, (∀ l, x l ≠ b) → (P i b).2 = (P i0 b).2 := by
    intro i b hb
    by_cases h : i = i0
    · rw [h]
    by_contra h2
    exact (hcom i i0 b b hb hb h).2 h2 rfl
  refine ⟨fun i => (P i b0).1, fun b => (P i0 b).2, ?_, ?_, ?_⟩
  · intro i j h
    by_contra hij
    exact hsi i j b0 b0 hb0 hb0 hij h
  · intro b e hb he h
    by_contra hbe
    obtain ⟨y, hy⟩ := mv_exists x i0 b hb
    obtain ⟨y', hy'⟩ := mv_exists x i0 e he
    have h1 := hP i0 b hb y hy
    have h2 := hP i0 e he y' hy'
    have h3 : (P i0 b).1 = (P i0 e).1 := by rw [hs i0 b hb, hs i0 e he]
    dsimp only at h
    rw [h3, h] at h1
    have := φ.injective (mv_unique h1 h2)
    rw [this] at hy
    exact hbe (hy.2.1.symm.trans hy'.2.1)
  · intro i b y hy
    have := hP i b hy.1 y hy
    dsimp only
    rw [← hs i b hy.1, ← ht i b hy.1]
    exact this

lemma mv_conn (hc : Fintype.card ι < Fintype.card α) (C : (ι ↪ α) → Prop)
    (hC : ∀ x y, hd x y = 1 → C x → C y) (x y : ι ↪ α) (h : C x) : C y := by
  induction' hN : hd x y using Nat.strong_induction_on with N ih generalizing x
  have free : ∀ x : ι ↪ α, ∃ b, ∀ l, x l ≠ b := fun x => by
    by_contra hh
    push Not at hh
    exact absurd (Fintype.card_le_of_surjective x hh) (by omega)
  -- one step that fixes a coordinate
  have step : ∀ (x : ι ↪ α) (i : ι), C x → x i ≠ y i → (∀ l, x l ≠ y i) → hd x y ≤ N → C y := by
    intro x i hx hi hl hle
    obtain ⟨z, hz⟩ := mv_exists x i (y i) hl
    have hlt : hd z y < hd x y := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨i, by simpa using hi, by simp [hz.2.1]⟩
      · intro l
        simp only [mem_filter, mem_univ, true_and]
        intro h
        by_cases hli : l = i
        · rw [hli]; exact hi
        · rwa [hz.2.2 l hli] at h
    exact ih _ (lt_of_lt_of_le hlt hle) z (hC x z (hd_one_iff.2 ⟨_, _, hz⟩) hx) rfl
  by_cases hxy : x = y
  · rwa [← hxy]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra hh; push Not at hh; exact hxy (DFunLike.ext _ _ hh)
  by_cases hl : ∀ l, x l ≠ y i
  · exact step x i h hi hl hN.le
  · push Not at hl
    obtain ⟨j, hj⟩ := hl
    obtain ⟨b, hb⟩ := free x
    obtain ⟨z, hz⟩ := mv_exists x j b hb
    have hji : j ≠ i := by rintro rfl; exact hi hj
    have hjy : x j ≠ y j := by rw [hj]; exact fun h => hji (y.injective h).symm
    refine step z i (hC x z (hd_one_iff.2 ⟨_, _, hz⟩) h) ?_ ?_ ?_
    · rw [hz.2.2 i hji.symm]; exact hi
    · intro l hl
      by_cases h1 : l = j
      · rw [h1, hz.2.1, ← hj] at hl; exact hb j hl.symm
      · rw [hz.2.2 l h1, ← hj] at hl; exact h1 (x.injective hl)
    · rw [← hN]
      apply card_le_card
      intro l
      simp only [mem_filter, mem_univ, true_and]
      intro h
      by_cases h1 : l = j
      · rw [h1]; exact hjy
      · rwa [hz.2.2 l h1] at h

/-- An automorphism fixing a vertex and its neighbours is trivial. -/
lemma rigid1 (hc : Fintype.card ι < Fintype.card α) (φ : (ι ↪ α) ≃ (ι ↪ α))
    (hφ : ∀ x y, hd x y = 1 ↔ hd (φ x) (φ y) = 1) (x : ι ↪ α)
    (h0 : φ x = x) (h1 : ∀ y, hd x y = 1 → φ y = y) (y : ι ↪ α) : φ y = y := by
  have free : ∀ x : ι ↪ α, ∃ b, ∀ l, x l ≠ b := fun x => by
    by_contra hh
    push Not at hh
    exact absurd (Fintype.card_le_of_surjective x hh) (by omega)
  refine (mv_conn hc (fun x => φ x = x ∧ ∀ y, hd x y = 1 → φ y = y) ?_ x y ⟨h0, h1⟩).1
  clear h0 h1 x y
  rintro x c hxc ⟨h0, h1⟩
  have hcc := h1 c hxc
  refine ⟨hcc, ?_⟩
  obtain ⟨i, b, hm⟩ := hd_one_iff.1 hxc
  obtain ⟨s, t, hs, ht, hst⟩ := local1 φ hφ c (free c) ⟨i⟩
  rw [hcc] at hst
  have e1 := hst i (x i) x (mv_symm hm)
  rw [h0] at e1
  have hsi : s i = i := by
    by_contra h
    have := e1.2.2 i (Ne.symm h)
    rw [hm.2.1] at this
    exact hm.1 i this
  have hti : t (x i) = x i := by rw [← e1.2.1, hsi]
  have htt : ∀ e, (∀ l, c l ≠ e) → t e = e := by
    intro e he
    by_cases hei : e = x i
    · rw [hei, hti]
    · have hxe : ∀ l, x l ≠ e := fun l hl => by
        by_cases h : l = i
        · rw [h] at hl; exact hei hl.symm
        · rw [← hm.2.2 l h] at hl; exact he l hl
      obtain ⟨w, hw⟩ := mv_exists x i e hxe
      have hw' : Mv c i e w := ⟨he, hw.2.1, fun l hl => by rw [hw.2.2 l hl, hm.2.2 l hl]⟩
      have h3 := hst i e w hw'
      rw [h1 w (hd_one_iff.2 ⟨_, _, hw⟩), hsi] at h3
      rw [← h3.2.1, hw.2.1]
  have hss : ∀ j, s j = j := by
    intro j
    by_cases hji : j = i
    · rw [hji, hsi]
    by_contra hsj
    have hsji : s j ≠ i := fun h => hji (hs (h.trans hsi.symm))
    obtain ⟨c', hc'⟩ := mv_exists x j b hm.1
    have hc'' := h1 c' (hd_one_iff.2 ⟨_, _, hc'⟩)
    obtain ⟨s', t', hs', ht', hst'⟩ := local1 φ hφ c' (free c') ⟨i⟩
    rw [hc''] at hst'
    have e2 := hst' j (x j) x (mv_symm hc')
    rw [h0] at e2
    have hsj' : s' j = j := by
      by_contra h
      have := e2.2.2 j (Ne.symm h)
      rw [hc'.2.1] at this
      exact hc'.1 j this
    have htj' : t' (x j) = x j := by rw [← e2.2.1, hsj']
    obtain ⟨w, hw⟩ := mv_exists c j (x i) (mv_symm hm).1
    obtain ⟨w', hw'⟩ := mv_exists c' i (x j) (mv_symm hc').1
    have a1 := hst _ _ _ hw
    have a2 := hst' _ _ _ hw'
    rw [hti] at a1
    rw [htj'] at a2
    have hs'i : s' i ≠ j := fun h => hji (hs' (h.trans hsj'.symm)).symm
    -- common neighbour
    obtain ⟨z, hz⟩ := mv_exists w i (x j) (fun l hl => by
      by_cases h : l = j
      · rw [h, hw.2.1] at hl; exact hji (x.injective hl).symm
      · rw [hw.2.2 l h] at hl
        by_cases h' : l = i
        · rw [h', hm.2.1] at hl; exact hm.1 j hl.symm
        · rw [hm.2.2 l h'] at hl; exact h (x.injective hl))
    have hz' : Mv w' j (x i) z := by
      refine ⟨fun l hl => ?_, ?_, fun l hl => ?_⟩
      · by_cases h : l = i
        · rw [h, hw'.2.1] at hl; exact hji (x.injective hl)
        · rw [hw'.2.2 l h] at hl
          by_cases h' : l = j
          · rw [h', hc'.2.1] at hl; exact hm.1 i hl.symm
          · rw [hc'.2.2 l h'] at hl; exact h (x.injective hl)
      · rw [hz.2.2 j hji, hw.2.1]
      · by_cases h : l = i
        · rw [h, hz.2.1, hw'.2.1]
        · rw [hz.2.2 l h, hw.2.2 l hl, hm.2.2 l h, hw'.2.2 l h, hc'.2.2 l hl]
    obtain ⟨p, _, hp⟩ := hd_one_iff.1 ((hφ _ _).1 (hd_one_iff.2 ⟨_, _, hz⟩))
    obtain ⟨q, _, hq⟩ := hd_one_iff.1 ((hφ _ _).1 (hd_one_iff.2 ⟨_, _, hz'⟩))
    have two : ∀ l, φ w l ≠ φ w' l → l = p ∨ l = q := by
      intro l hl
      by_contra hh
      push Not at hh
      exact hl (by rw [← hp.2.2 l hh.1, ← hq.2.2 l hh.2])
    have d1 : φ w i ≠ φ w' i := by
      rw [a1.2.2 i (Ne.symm hsji), hm.2.1]
      by_cases h : s' i = i
      · have := a2.2.1; rw [h] at this; rw [this]; exact (hm.1 j).symm
      · rw [a2.2.2 i (Ne.symm h), hc'.2.2 i (Ne.symm hji)]; exact (hm.1 i).symm
    have d2 : φ w j ≠ φ w' j := by
      rw [a1.2.2 j (Ne.symm hsj), hm.2.2 j hji, a2.2.2 j (Ne.symm hs'i), hc'.2.1]
      exact hm.1 j
    have d3 : φ w (s j) ≠ φ w' (s j) := by
      rw [a1.2.1]
      by_cases h : s' i = s j
      · have := a2.2.1; rw [h] at this; rw [this]; exact fun h => hji (x.injective h).symm
      · rw [a2.2.2 (s j) (Ne.symm h), hc'.2.2 (s j) hsj]; exact fun h => hsji (x.injective h).symm
    rcases two _ d1 with h | h <;> rcases two _ d2 with h' | h' <;> rcases two _ d3 with h'' | h'' <;>
      first
      | exact hji (h'.trans h.symm)
      | exact hsji (h''.trans h.symm)
      | exact hsj (h''.trans h'.symm)
  intro y hy
  obtain ⟨j, e, hj⟩ := hd_one_iff.1 hy
  have := hst j e y hj
  rw [hss, htt e hj.1] at this
  exact mv_unique this hj

/-- (Yin, Feng, Zhou, Guo) Automorphisms of the arrangement graph. -/
theorem struct1 (hc : Fintype.card ι < Fintype.card α) (φ : (ι ↪ α) ≃ (ι ↪ α))
    (hφ : ∀ x y, hd x y = 1 ↔ hd (φ x) (φ y) = 1) :
    ∃ (g : Equiv.Perm α) (h : Equiv.Perm ι), ∀ x i, φ x i = g (x (h i)) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, 1, fun x i => (hι.false i).elim⟩
  obtain ⟨x⟩ : Nonempty (ι ↪ α) := Function.Embedding.nonempty_of_card_le hc.le
  have free : ∃ b, ∀ l, x l ≠ b := by
    by_contra hh
    push Not at hh
    exact absurd (Fintype.card_le_of_surjective x hh) (by omega)
  obtain ⟨s, t, hs, ht, hst⟩ := local1 φ hφ x free hι
  let h : Equiv.Perm ι := (Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)).symm
  have hh : ∀ i, h (s i) = i := fun i => (Equiv.ofBijective s _).symm_apply_apply i
  have hh' : ∀ i, s (h i) = i := fun i => (Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)).apply_symm_apply i
  have htr : ∀ b, (∀ l, x l ≠ b) → ∀ l, φ x l ≠ t b := by
    intro b hb
    obtain ⟨i⟩ := hι
    obtain ⟨y, hy⟩ := mv_exists x i b hb
    exact (hst i b y hy).1
  let g0 : α → α := fun a => if ha : ∃ l, x l = a then φ x (s ha.choose) else t a
  have g0x : ∀ l, g0 (x l) = φ x (s l) := by
    intro l
    have ha : ∃ l', x l' = x l := ⟨l, rfl⟩
    have : ha.choose = l := x.injective ha.choose_spec
    simp only [g0, dif_pos ha, this]
  have g0n : ∀ b, (∀ l, x l ≠ b) → g0 b = t b := by
    intro b hb
    have ha : ¬ ∃ l', x l' = b := by push Not; exact hb
    simp only [g0, dif_neg ha]
  have hg0 : Function.Injective g0 := by
    intro a b hab
    by_cases ha : ∃ l, x l = a <;> by_cases hb : ∃ l, x l = b
    · obtain ⟨p, rfl⟩ := ha; obtain ⟨q, rfl⟩ := hb
      rw [g0x, g0x] at hab
      rw [hs ((φ x).injective hab)]
    · obtain ⟨p, rfl⟩ := ha; push Not at hb
      rw [g0x, g0n b hb] at hab
      exact absurd hab (htr b hb _)
    · obtain ⟨p, rfl⟩ := hb; push Not at ha
      rw [g0x, g0n a ha] at hab
      exact absurd hab.symm (htr a ha _)
    · push Not at ha hb
      rw [g0n a ha, g0n b hb] at hab
      exact ht a b ha hb hab
  let g : Equiv.Perm α := Equiv.ofBijective g0 (Finite.injective_iff_bijective.1 hg0)
  have hg : ∀ a, g a = g0 a := fun a => rfl
  let κ : (ι ↪ α) ≃ (ι ↪ α) := Equiv.embeddingCongr h.symm g
  have hκ : ∀ x i, κ x i = g (x (h i)) := fun x i => rfl
  have hκd : ∀ x y, hd (κ x) (κ y) = hd x y := by
    intro x y
    unfold hd
    refine card_bij (fun i _ => h i) ?_ (fun a _ b _ hab => h.injective hab) ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and, hκ] at hi ⊢; exact fun hh => hi (by rw [hh])
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨h.symm i, by simpa [hκ] using hi, by simp⟩
  have fin := rigid1 hc (φ.trans κ.symm) (fun a b => by
      rw [hφ a b, ← hκd ((φ.trans κ.symm) a) ((φ.trans κ.symm) b)]; simp) x
    (by
      rw [Equiv.trans_apply, Equiv.symm_apply_eq]
      ext i; rw [hκ, hg, g0x, hh'])
    (by
      intro y hy
      rw [Equiv.trans_apply, Equiv.symm_apply_eq]
      obtain ⟨i, b, hm⟩ := hd_one_iff.1 hy
      have := hst i b y hm
      ext l
      rw [hκ, hg]
      by_cases hl : l = s i
      · rw [hl, this.2.1, hh, hm.2.1, g0n b hm.1]
      · rw [this.2.2 l hl, hm.2.2 (h l) (fun h' => hl (by rw [← h', hh'])), g0x, hh'])
  refine ⟨g, h, fun y i => ?_⟩
  have := fin y
  rw [Equiv.trans_apply, Equiv.symm_apply_eq] at this
  rw [this, hκ]
end S1
end Swarm
