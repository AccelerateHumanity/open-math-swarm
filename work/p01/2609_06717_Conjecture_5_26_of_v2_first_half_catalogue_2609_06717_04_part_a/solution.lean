import Mathlib

namespace Swarm

/-- `π` contains no occurrence of the pattern `1324`: there are no positions `a < b < c < d`
with `π a < π c < π b < π d`. -/
def Avoids1324 {m : ℕ} (π : Equiv.Perm (Fin m)) : Prop :=
  ¬ ∃ a b c d : Fin m, a < b ∧ b < c ∧ c < d ∧ π a < π c ∧ π c < π b ∧ π b < π d

/-- `π` is (sum-)indecomposable: no proper nonempty initial segment of positions
is mapped into (equivalently, onto) the initial segment of values of the same length. -/
def Indecomposable {m : ℕ} (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ k : ℕ, 0 < k → k < m → ¬ ∀ i : Fin m, (i : ℕ) < k → (π i : ℕ) < k

/-- The set of inversions of `π`, as pairs of positions `(i, j)` with `i < j` and `π j < π i`. -/
def inversions {m : ℕ} (π : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ π p.2 < π p.1

/-- First half of Conjecture 5.26 of arXiv:2609.06717v2 (L. Meng): let `τ` be an indecomposable
`1324`-avoiding permutation of length `m` with `inv(τ) = m - 1 + γ`. Then three entries of `τ`
meet all but at most `γ` of its inversions. Entries are indexed by their positions; for the
degenerate lengths `m < 3`, where there are no three entries, all `m` entries are taken. -/
def Statement : Prop :=
  ∀ (m γ : ℕ) (τ : Equiv.Perm (Fin m)), 1 ≤ m → Avoids1324 τ → Indecomposable τ →
    (inversions τ).card = m - 1 + γ →
    ∃ T : Finset (Fin m), T.card = min 3 m ∧
      ((inversions τ).filter fun p => p.1 ∉ T ∧ p.2 ∉ T).card ≤ γ

variable {m : ℕ}

/-- Adjacency in the inversion graph. -/
def Adj (π : Equiv.Perm (Fin m)) (x y : Fin m) : Prop :=
  (x < y ∧ π y < π x) ∨ (y < x ∧ π x < π y)

lemma Adj.symm {π : Equiv.Perm (Fin m)} {x y : Fin m} (h : Adj π x y) : Adj π y x := Or.symm h

lemma Adj.ne {π : Equiv.Perm (Fin m)} {x y : Fin m} (h : Adj π x y) : x ≠ y := by
  rintro rfl
  rcases h with h | h <;> exact lt_irrefl _ h.1

/-- Some entry lies to the lower left of both `x` and `y`. -/
def Low (π : Equiv.Perm (Fin m)) (x y : Fin m) : Prop :=
  ∃ z, z < x ∧ z < y ∧ π z < π x ∧ π z < π y

/-- Some entry lies to the upper right of both `x` and `y`. -/
def High (π : Equiv.Perm (Fin m)) (x y : Fin m) : Prop :=
  ∃ z, x < z ∧ y < z ∧ π x < π z ∧ π y < π z

lemma trich (π : Equiv.Perm (Fin m)) {x z : Fin m} (hne : z ≠ x) (h : ¬ Adj π z x) :
    (z < x ∧ π z < π x) ∨ (x < z ∧ π x < π z) := by
  have hv : π z ≠ π x := fun e => hne (π.injective e)
  unfold Adj at h
  rcases lt_or_gt_of_ne hne with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2 <;> tauto

lemma not_low_high {π : Equiv.Perm (Fin m)} (hav : Avoids1324 π) {x y : Fin m}
    (h : Adj π x y) (hl : Low π x y) (hh : High π x y) : False := by
  obtain ⟨a, a1, a2, a3, a4⟩ := hl
  obtain ⟨d, d1, d2, d3, d4⟩ := hh
  rcases h with h | h
  · exact hav ⟨a, x, y, d, a1, h.1, d2, a4, h.2, d3⟩
  · exact hav ⟨a, y, x, d, a2, h.1, d1, a3, h.2, d4⟩

/-- An entry not dominated by an inversion lies below it or above it. -/
lemma undominated {π : Equiv.Perm (Fin m)} {x y z : Fin m} (h : Adj π x y)
    (hx : z ≠ x) (hy : z ≠ y) (h1 : ¬ Adj π z x) (h2 : ¬ Adj π z y) :
    Low π x y ∨ High π x y := by
  rcases trich π hx h1 with a | a <;> rcases trich π hy h2 with b | b
  · exact Or.inl ⟨z, a.1, b.1, a.2, b.2⟩
  · exfalso
    have p := b.1.trans a.1
    have q := b.2.trans a.2
    rcases h with h | h
    · exact lt_asymm p h.1
    · exact lt_asymm q h.2
  · exfalso
    have p := a.1.trans b.1
    have q := a.2.trans b.2
    rcases h with h | h
    · exact lt_asymm q h.2
    · exact lt_asymm p h.1
  · exact Or.inr ⟨z, a.1, b.1, a.2, b.2⟩

/-- If every entry in positions `< k` is below every entry in positions `≥ k`,
then the initial segment is preserved. -/
lemma prefix_of_below (π : Equiv.Perm (Fin m)) (k : Fin m)
    (h : ∀ i j : Fin m, i < k → k ≤ j → π i < π j) :
    ∀ i : Fin m, (i : ℕ) < k → (π i : ℕ) < k := by
  intro i hi
  have hsub : (Finset.Ici k).map π.toEmbedding ⊆ Finset.Ioi (π i) := by
    intro v hv
    simp only [Finset.mem_map, Finset.mem_Ici, Equiv.coe_toEmbedding] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact Finset.mem_Ioi.2 (h i j hi hj)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, Fin.card_Ici, Fin.card_Ioi] at hc
  have := k.isLt
  have := (π i).isLt
  omega

/-- The inversion graph is connected: a set of entries containing the first position
and closed under adjacency (as is its complement) is everything. -/
lemma closed_zero {π : Equiv.Perm (Fin m)} (hind : Indecomposable π) (C : Set (Fin m))
    (hC : ∀ x y, Adj π x y → x ∈ C → y ∈ C) (h0 : ∀ x : Fin m, (x : ℕ) = 0 → x ∈ C) :
    ∀ x, x ∈ C := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨u, hu⟩ := hne
  let U : Finset (Fin m) := Finset.univ.filter fun x => x ∉ C
  have hU : U.Nonempty := ⟨u, by simp [U, hu]⟩
  set k := U.min' hU with hk
  have hkU : k ∉ C := by
    have := U.min'_mem hU
    simpa [U] using this
  have hlt : ∀ i, i < k → i ∈ C := by
    intro i hi
    by_contra hiC
    have : k ≤ i := U.min'_le i (by simp [U, hiC])
    exact absurd hi (not_lt.2 this)
  have cross : ∀ i j, i ∈ C → j ∉ C → i < j → π i < π j := by
    intro i j hi hj hij
    by_contra hcon
    have hne : π j ≠ π i := fun e => hij.ne' (π.injective e)
    exact hj (hC i j (Or.inl ⟨hij, lt_of_le_of_ne (not_lt.1 hcon) hne⟩) hi)
  have hpos : 0 < (k : ℕ) := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · exact absurd (h0 k h) hkU
    · exact h
  refine hind k hpos k.isLt (prefix_of_below π k ?_)
  intro i j hi hj
  by_cases hjC : j ∈ C
  · have hkj : k < j := lt_of_le_of_ne hj (fun e => hkU (e ▸ hjC))
    have h2 : π k < π j := by
      by_contra hcon
      have hne : π j ≠ π k := fun e => hkj.ne' (π.injective e)
      exact hkU (hC j k (Or.inr ⟨hkj, lt_of_le_of_ne (not_lt.1 hcon) hne⟩) hjC)
    exact (cross i k (hlt i hi) hkU hi).trans h2
  · exact cross i j (hlt i hi) hjC (lt_of_lt_of_le hi hj)

lemma closed_all {π : Equiv.Perm (Fin m)} (hind : Indecomposable π) (C : Set (Fin m))
    (hC : ∀ x y, Adj π x y → x ∈ C → y ∈ C) {a : Fin m} (ha : a ∈ C) : ∀ x, x ∈ C := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  by_cases h0 : (⟨0, hm⟩ : Fin m) ∈ C
  · exact closed_zero hind C hC (fun x hx => by
      have : x = ⟨0, hm⟩ := Fin.ext hx
      rwa [this])
  · exact absurd ha (closed_zero hind Cᶜ
      (fun x y hxy hx hy => hx (hC y x hxy.symm hy))
      (fun x hx => by
        have : x = ⟨0, hm⟩ := Fin.ext hx
        rwa [this]) a)

/-- Each entry of an indecomposable permutation of length at least two is in an inversion. -/
lemma exists_adj {π : Equiv.Perm (Fin m)} (hind : Indecomposable π) (hm : 2 ≤ m) (x : Fin m) :
    ∃ y, Adj π x y := by
  by_contra h
  push Not at h
  have hall := closed_all hind {x} (fun a b hab ha => by
    rw [Set.mem_singleton_iff] at ha
    exact absurd (ha ▸ hab) (h b)) (Set.mem_singleton x)
  have h1 := hall ⟨0, by omega⟩
  have h2 := hall ⟨1, by omega⟩
  rw [Set.mem_singleton_iff] at h1 h2
  have := congrArg Fin.val (h1.trans h2.symm)
  simp at this

/-- Main lemma: a dominating inversion, or two inversions sharing an entry `y`
whose three entries dominate. -/
lemma dominating {π : Equiv.Perm (Fin m)} (hav : Avoids1324 π) (hind : Indecomposable π)
    (hm : 2 ≤ m) :
    (∃ x y, Adj π x y ∧ ∀ z, z = x ∨ z = y ∨ Adj π z x ∨ Adj π z y) ∨
    (∃ x y w, Adj π x y ∧ Adj π y w ∧ x ≠ w ∧
      ∀ z, z = x ∨ z = y ∨ z = w ∨ Adj π z x ∨ Adj π z y ∨ Adj π z w) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  -- every inversion is low or high
  have hLH : ∀ x y, Adj π x y → Low π x y ∨ High π x y := by
    intro x y hxy
    by_contra hn
    refine hA ⟨x, y, hxy, fun z => ?_⟩
    by_contra hz
    push Not at hz
    exact hn (undominated hxy hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
  -- adjacent inversions have the same type
  have hmix : ∀ x y w, Adj π x y → Adj π y w → Low π x y → High π y w → False := by
    intro x y w hxy hyw hl hh
    have hxw : x ≠ w := by
      rintro rfl
      obtain ⟨d, d1, d2, d3, d4⟩ := hh
      exact not_low_high hav hxy hl ⟨d, d2, d1, d4, d3⟩
    refine hB ⟨x, y, w, hxy, hyw, hxw, fun z => ?_⟩
    by_contra hz
    push Not at hz
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
    rcases trich π z2 z5 with b | b
    · have : Low π y w := by
        rcases undominated hyw z2 z3 z5 z6 with h | h
        · exact h
        · rcases trich π z3 z6 with c | c
          · exact ⟨z, b.1, c.1, b.2, c.2⟩
          · exfalso
            have p := c.1.trans b.1
            have q := c.2.trans b.2
            rcases hyw with h | h
            · exact lt_asymm p h.1
            · exact lt_asymm q h.2
      exact not_low_high hav hyw this hh
    · have : High π x y := by
        rcases trich π z1 z4 with c | c
        · exfalso
          have p := b.1.trans c.1
          have q := b.2.trans c.2
          rcases hxy with h | h
          · exact lt_asymm p h.1
          · exact lt_asymm q h.2
        · exact ⟨z, c.1, b.1, c.2, b.2⟩
      exact not_low_high hav hxy hl this
  let C : Set (Fin m) := {x | ∃ y, Adj π x y ∧ Low π x y}
  have lowsymm : ∀ x y, Low π x y → Low π y x := by
    rintro x y ⟨z, a, b, c, d⟩
    exact ⟨z, b, a, d, c⟩
  have hC : ∀ x y, Adj π x y → x ∈ C → y ∈ C := by
    rintro x y hxy ⟨w, hxw, hl⟩
    rcases hLH x y hxy with h | h
    · exact ⟨x, hxy.symm, lowsymm _ _ h⟩
    · exact (hmix w x y hxw.symm hxy (lowsymm _ _ hl) h).elim
  -- the largest entry
  let t : Fin m := π.symm ⟨m - 1, by omega⟩
  obtain ⟨s, hs⟩ := exists_adj hind hm t
  have htC : t ∈ C := by
    refine ⟨s, hs, ?_⟩
    rcases hLH t s hs with h | ⟨z, -, -, h, -⟩
    · exact h
    · exfalso
      have h3 : ((π t : Fin m) : ℕ) = m - 1 := by simp [t]
      have h4 := (π z).isLt
      have h5 : ((π t : Fin m) : ℕ) < (π z : ℕ) := h
      omega
  -- the smallest entry
  obtain ⟨y, -, z, -, -, h, -⟩ := closed_all hind C hC htC (π.symm ⟨0, by omega⟩)
  rw [Equiv.apply_symm_apply] at h
  exact absurd h (by simp [Fin.lt_def])

/-- The inversion with the given (unordered) endpoints. -/
def edge (x y : Fin m) : Fin m × Fin m := (min x y, max x y)

lemma edge_mem {π : Equiv.Perm (Fin m)} {x y : Fin m} (h : Adj π x y) :
    edge x y ∈ inversions π := by
  unfold inversions edge
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases h with h | h
  · simpa [min_eq_left h.1.le, max_eq_right h.1.le] using h
  · simpa [min_eq_right h.1.le, max_eq_left h.1.le] using h

/-- Counting: a dominating set `D` with a set `I` of inversions inside it. -/
lemma count {π : Equiv.Perm (Fin m)} {γ : ℕ} (D : Finset (Fin m)) (I : Finset (Fin m × Fin m))
    (hI : I ⊆ inversions π) (hID : ∀ p ∈ I, p.1 ∈ D ∧ p.2 ∈ D) (hcard : D.card ≤ I.card + 1)
    (hdom : ∀ z, z ∉ D → ∃ x ∈ D, Adj π z x) (hm : 1 ≤ m)
    (hinv : (inversions π).card = m - 1 + γ) :
    ((inversions π).filter fun p => p.1 ∉ D ∧ p.2 ∉ D).card ≤ γ := by
  classical
  let O := (inversions π).filter fun p => (p.1 ∈ D ∧ p.2 ∉ D) ∨ (p.1 ∉ D ∧ p.2 ∈ D)
  let L := (inversions π).filter fun p => p.1 ∉ D ∧ p.2 ∉ D
  have hO : Dᶜ.card ≤ O.card := by
    refine Finset.card_le_card_of_surjOn (fun p => if p.1 ∈ D then p.2 else p.1) ?_
    intro z hz
    have hz' : z ∉ D := by simpa using hz
    obtain ⟨x, hx, hzx⟩ := hdom z hz'
    refine ⟨edge z x, ?_, ?_⟩
    · have hmem := edge_mem hzx
      simp only [O, Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨hmem, ?_⟩
      rcases hzx with h | h
      · right; simpa [edge, min_eq_left h.1.le, max_eq_right h.1.le] using ⟨hz', hx⟩
      · left; simpa [edge, min_eq_right h.1.le, max_eq_left h.1.le] using ⟨hx, hz'⟩
    · rcases hzx with h | h
      · simp [edge, min_eq_left h.1.le, max_eq_right h.1.le, hz']
      · simp [edge, min_eq_right h.1.le, max_eq_left h.1.le, hx]
  have d1 : Disjoint I O := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have := hID p hp
    have := (Finset.mem_filter.1 hq).2
    tauto
  have d2 : Disjoint (I ∪ O) L := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := (Finset.mem_filter.1 hq).2
    rcases Finset.mem_union.1 hp with h | h
    · exact h1.1 (hID p h).1
    · have := (Finset.mem_filter.1 h).2
      tauto
  have hsub : (I ∪ O) ∪ L ⊆ inversions π :=
    Finset.union_subset (Finset.union_subset hI (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at hc
  have hD : Dᶜ.card = m - D.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hDm : D.card ≤ m := by simpa using Finset.card_le_univ D
  change L.card ≤ γ
  omega

/-- Enlarging a set of at most three entries to exactly `min 3 m` entries. -/
lemma enlarge {π : Equiv.Perm (Fin m)} {γ : ℕ} (D : Finset (Fin m)) (hD : D.card ≤ 3)
    (h : ((inversions π).filter fun p => p.1 ∉ D ∧ p.2 ∉ D).card ≤ γ) :
    ∃ T : Finset (Fin m), T.card = min 3 m ∧
      ((inversions π).filter fun p => p.1 ∉ T ∧ p.2 ∉ T).card ≤ γ := by
  have hDm : D.card ≤ m := by simpa using Finset.card_le_univ D
  obtain ⟨T, hDT, hT⟩ := Finset.exists_superset_card_eq (s := D) (n := min 3 m)
    (le_min hD hDm) (by simp)
  refine ⟨T, hT, le_trans (Finset.card_le_card ?_) h⟩
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, fun q => hp.2.1 (hDT q), fun q => hp.2.2 (hDT q)⟩

theorem solution : Statement := by
  classical
  intro m γ π hm hav hind hinv
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · refine ⟨Finset.univ, ?_, by simp⟩
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  rcases dominating hav hind h2 with ⟨x, y, hxy, hdom⟩ | ⟨x, y, w, hxy, hyw, hxw, hdom⟩
  · refine enlarge {x, y} (Finset.card_le_two.trans (by norm_num)) ?_
    refine count {x, y} {edge x y} ?_ ?_ ?_ ?_ hm hinv
    · simpa using edge_mem hxy
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      rcases le_total x y with h | h <;> simp [edge, h]
    · simpa using Finset.card_le_two
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases hdom z with h | h | h | h
      · exact absurd h hz.1
      · exact absurd h hz.2
      · exact ⟨x, by simp, h⟩
      · exact ⟨y, by simp, h⟩
  · have hne : edge x y ≠ edge y w := by
      intro e
      unfold edge at e
      rw [Prod.mk.injEq] at e
      have e1 := congrArg Fin.val e.1
      have e2 := congrArg Fin.val e.2
      have := hxy.ne
      have := hyw.ne
      apply hxw
      apply Fin.ext
      simp only [Fin.val_min, Fin.val_max] at e1 e2
      omega
    refine enlarge {x, y, w} Finset.card_le_three ?_
    refine count {x, y, w} {edge x y, edge y w} ?_ ?_ ?_ ?_ hm hinv
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact edge_mem hxy
      · exact edge_mem hyw
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rcases le_total x y with h | h <;> simp [edge, h]
      · rcases le_total y w with h | h <;> simp [edge, h]
    · rw [Finset.card_pair hne]
      exact Finset.card_le_three
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases hdom z with h | h | h | h | h | h
      · exact absurd h hz.1
      · exact absurd h hz.2.1
      · exact absurd h hz.2.2
      · exact ⟨x, by simp, h⟩
      · exact ⟨y, by simp, h⟩
      · exact ⟨w, by simp, h⟩

end Swarm
