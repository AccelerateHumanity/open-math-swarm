import Mathlib

namespace Swarm

open Finset

/-- Definition 1.3 of arXiv:2512.15461: the edges `xy` and `uv` (with `x < y`, `u < v`) are
separated if the intervals `[x,y]` and `[u,v]` are disjoint. -/
def Separated {n : ℕ} (x y u v : Fin n) : Prop := Disjoint (Set.Icc x y) (Set.Icc u v)

/-- Definition 1.3: `xy` and `uv` are nested if one of the intervals `[x,y]`, `[u,v]`
contains the other. -/
def Nested {n : ℕ} (x y u v : Fin n) : Prop :=
  Set.Icc u v ⊆ Set.Icc x y ∨ Set.Icc x y ⊆ Set.Icc u v

/-- Definition 1.3: `xy` and `uv` are crossing if they are neither separated nor nested. -/
def Crossing {n : ℕ} (x y u v : Fin n) : Prop := ¬ Separated x y u v ∧ ¬ Nested x y u v

/-- `G` contains a `k`-matching (`k` pairwise vertex-disjoint edges `x i < y i`) all of whose
pairs of edges are in the relation `R`. For `R` one of `Nested`, `Crossing`, `Separated` this says
that `G` contains an ordered copy of `Nest-M_k`, `Cross-M_k`, `Sep-M_k` respectively. -/
def HasMatching {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (R : Fin n → Fin n → Fin n → Fin n → Prop) : Prop :=
  ∃ x y : Fin k → Fin n, (∀ i, x i < y i ∧ G.Adj (x i) (y i)) ∧
    ∀ i j, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j ∧ R (x i) (y i) (x j) (y j)

/-- `ex_<(n, {Nest-M_k, Cross-M_k, Sep-M_k})`: the maximum number of edges of a graph on the
ordered vertex set of size `n` containing none of the three matchings. -/
noncomputable def exAll (n k : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n), ¬ HasMatching G k Nested ∧ ¬ HasMatching G k Crossing ∧
    ¬ HasMatching G k Separated ∧ G.edgeSet.ncard = m}

/-- Question 4.2 of "Matchings avoiding ordered patterns" (arXiv:2512.15461), read as a
conjecture: for all `k ≥ 3` and `n ≥ 2k`,
`ex_<(n, {Nest-M_k, Cross-M_k, Sep-M_k}) = (k-1) n`. -/
def Statement : Prop := ∀ k n : ℕ, 3 ≤ k → 2 * k ≤ n → exAll n k = (k - 1) * n

/-- The piercing points `v 1 < ... < v (k-1)`. -/
def pt (n k j : ℕ) : ℕ :=
  if n + 1 ≤ k * k then j * (n + 1) / k else if j = k - 1 then n + 1 - k else j * k

/-- Edges `u < w` of the construction, on the vertex set `{1, ..., n}`: they contain a piercing
point, long edges use one of the first `k/2` or last `k-1-k/2` vertices, and (for `k ≥ 4`)
the edges `{u,u+1}` with `k ≤ u ≤ n-k` are removed. -/
def Ed (n k u w : ℕ) : Prop :=
  1 ≤ u ∧ u < w ∧ w ≤ n ∧ (∃ j, 1 ≤ j ∧ j ≤ k - 1 ∧ u ≤ pt n k j ∧ pt n k j ≤ w) ∧
  (u + k ≤ w → u ≤ k / 2 ∨ n - (k - 1 - k / 2) < w) ∧
  (4 ≤ k → w = u + 1 → ¬ (k ≤ u ∧ u + k ≤ n))

/-- The graph of the construction. -/
def Gr (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := Ed n k (i + 1) (j + 1) ∨ Ed n k (j + 1) (i + 1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> exact absurd h.2.1 (lt_irrefl _)⟩

lemma no_sep {n k : ℕ} (hk : 3 ≤ k) (x y : Fin k → ℕ) (h : ∀ i, Ed n k (x i) (y i))
    (hs : ∀ i j, i ≠ j → y i < x j ∨ y j < x i) : False := by
  choose f hf using fun i => (h i).2.2.2.1
  have : (univ : Finset (Fin k)).card ≤ (Icc 1 (k - 1)).card := by
    apply card_le_card_of_injOn f
    · intro i _; simp only [coe_Icc, Set.mem_Icc]; exact ⟨(hf i).1, (hf i).2.1⟩
    · intro i _ j _ hij
      by_contra hne
      have a := hf i
      have b := hf j
      rw [← hij] at b
      rcases hs i j hne with c | c <;> omega
  simp at this
  omega

lemma no_cross {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) (x y : Fin k → ℕ)
    (h : ∀ i, Ed n k (x i) (y i))
    (hd : ∀ i j, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j)
    (hs : ∀ i j, i ≠ j → (x i < x j ∧ x j < y i ∧ y i < y j) ∨
      (x j < x i ∧ x i < y j ∧ y j < y i)) : False := by
  have long : ∀ i, x i + k ≤ y i := by
    intro i
    have : (univ.erase i).card ≤ (Ioo (x i) (y i)).card := by
      apply card_le_card_of_injOn (fun j => if x i < x j then x j else y j)
      · intro j hj
        have hj : i ≠ j := by
          intro e; subst e; simp at hj
        simp only [coe_Ioo, Set.mem_Ioo]
        have := hs i j hj
        split_ifs <;> omega
      · intro j _ j' _ e
        by_contra hne
        have := hd j j' hne
        simp only at e
        split_ifs at e <;> omega
    rw [card_erase_of_mem (mem_univ _), Nat.card_Ioo] at this
    simp at this
    have := (h i).2.1
    omega
  have : (univ : Finset (Fin k)).card ≤
      (Icc 1 (k / 2) ∪ Icc (n - (k - 1 - k / 2) + 1) n).card := by
    apply card_le_card_of_injOn (fun j => if x j ≤ k / 2 then x j else y j)
    · intro j _
      have a := h j
      have b := a.2.2.2.2.1 (long j)
      have c := a.1
      have d := a.2.2.1
      simp only [coe_union, coe_Icc, Set.mem_union, Set.mem_Icc]
      split_ifs <;> omega
    · intro j _ j' _ e
      by_contra hne
      have := hd j j' hne
      simp only at e
      split_ifs at e <;> omega
  have h2 := this.trans (card_union_le _ _)
  simp at h2
  omega

lemma no_nest {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) (x y : Fin k → ℕ)
    (h : ∀ i, Ed n k (x i) (y i))
    (hd : ∀ i j, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j)
    (hs : ∀ i j, i ≠ j → (x i < x j ∧ y j < y i) ∨ (x j < x i ∧ y i < y j)) : False := by
  have hxy : ∀ i, x i < y i := fun i => (h i).2.1
  have hx1 : ∀ i, 1 ≤ x i := fun i => (h i).1
  have hyn : ∀ i, y i ≤ n := fun i => (h i).2.2.1
  have hxinj : Function.Injective x := fun i j e => by
    by_contra hne; exact (hd i j hne).1 e
  have hyinj : Function.Injective y := fun i j e => by
    by_contra hne; exact (hd i j hne).2.2.2 e
  have hdis : ∀ i j, x i ≠ y j := fun i j => by
    by_cases e : i = j
    · subst e; exact (hxy i).ne
    · exact (hd i j e).2.1
  -- long edges
  have hL : (univ.filter fun i => x i + k ≤ y i).card ≤ k / 2 := by
    by_cases hc : ∀ i, x i + k ≤ y i → x i ≤ k / 2
    · calc _ ≤ (Icc 1 (k / 2)).card := by
            apply card_le_card_of_injOn x
            · intro i hi
              simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
              simp only [coe_Icc, Set.mem_Icc]
              exact ⟨hx1 i, hc i hi⟩
            · exact hxinj.injOn
        _ = k / 2 := by simp
    · push Not at hc
      obtain ⟨i, hi, hi2⟩ := hc
      have hiy := ((h i).2.2.2.2.1 hi).resolve_left (by omega)
      calc _ ≤ (Icc (n - (k - 1 - k / 2) + 1) n).card := by
            apply card_le_card_of_injOn y
            · intro j hj
              simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
              simp only [coe_Icc, Set.mem_Icc]
              refine ⟨?_, hyn j⟩
              have := (h j).2.2.2.2.1 hj
              by_cases e : i = j
              · subst e; omega
              · have := hs i j e
                omega
            · exact hyinj.injOn
        _ ≤ k / 2 := by simp; omega
  -- short edges
  have hS : (univ.filter fun i => ¬ x i + k ≤ y i).card ≤ (k - 1) / 2 := by
    set S := univ.filter fun i => ¬ x i + k ≤ y i with hSdef
    rcases S.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨o, hoS, ho⟩ := S.exists_min_image x hne
    obtain ⟨m, hmS, hm⟩ := S.exists_max_image x hne
    have ho' : ∀ i ∈ S, y i ≤ y o := by
      intro i hi
      by_cases e : i = o
      · subst e; exact le_rfl
      · have := hs i o e
        have := ho i hi
        omega
    have hm' : ∀ i ∈ S, y m ≤ y i := by
      intro i hi
      by_cases e : i = m
      · subst e; exact le_rfl
      · have := hs i m e
        have := hm i hi
        omega
    have hos : y o < x o + k := by
      have := (mem_filter.1 hoS).2
      omega
    have hdisj : Disjoint (S.image x) (S.image y) := by
      rw [disjoint_left]
      intro a ha hb
      obtain ⟨i, _, rfl⟩ := mem_image.1 ha
      obtain ⟨j, _, e⟩ := mem_image.1 hb
      exact hdis i j e.symm
    have hcard : (S.image x ∪ S.image y).card = 2 * S.card := by
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ hxinj,
        card_image_of_injective _ hyinj]
      omega
    have hsub : S.image x ∪ S.image y ⊆ Icc (x o) (y o) := by
      intro a ha
      rw [mem_Icc]
      rcases mem_union.1 ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        have := ho i hi
        have := ho' i hi
        have := hxy i
        omega
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        have := ho i hi
        have := ho' i hi
        have := hxy i
        omega
    by_cases hk4 : 4 ≤ k
    · have hm1 : y m ≠ x m + 1 := by
        intro e
        apply (h m).2.2.2.2.2 hk4 e
        have hout : ∀ j, j ≠ m → x j < x m ∧ y m < y j := by
          intro j hj
          have := hs j m hj
          have := hxy j
          omega
        have c1 : (univ.erase m).card ≤ (Ico 1 (x m)).card := by
          apply card_le_card_of_injOn x
          · intro j hj
            have hj : j ≠ m := by simpa using hj
            simp only [coe_Ico, Set.mem_Ico]
            exact ⟨hx1 j, (hout j hj).1⟩
          · exact hxinj.injOn
        have c2 : (univ.erase m).card ≤ (Ioc (y m) n).card := by
          apply card_le_card_of_injOn y
          · intro j hj
            have hj : j ≠ m := by simpa using hj
            simp only [coe_Ioc, Set.mem_Ioc]
            exact ⟨(hout j hj).2, hyn j⟩
          · exact hyinj.injOn
        rw [card_erase_of_mem (mem_univ _)] at c1 c2
        simp at c1 c2
        have := hx1 m
        omega
      have hnot : x m + 1 ∉ S.image x ∪ S.image y := by
        intro ha
        have := hxy m
        rcases mem_union.1 ha with ha | ha
        · obtain ⟨i, hi, e⟩ := mem_image.1 ha
          have := hm i hi
          omega
        · obtain ⟨i, hi, e⟩ := mem_image.1 ha
          have := hm' i hi
          omega
      have hsub2 : insert (x m + 1) (S.image x ∪ S.image y) ⊆ Icc (x o) (y o) := by
        apply insert_subset _ hsub
        rw [mem_Icc]
        have := ho m hmS
        have := ho' m hmS
        have := hxy m
        omega
      have := card_le_card hsub2
      rw [card_insert_of_notMem hnot, hcard, Nat.card_Icc] at this
      omega
    · have := card_le_card hsub
      rw [hcard, Nat.card_Icc] at this
      omega
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun i => x i + k ≤ y i)
  simp only [card_univ, Fintype.card_fin] at this
  omega

/-- If the piercing points are dense compared with `l`, every interval of length `l` is pierced. -/
lemma hit {n k l x : ℕ} (hk : 3 ≤ k) (h1 : n + 1 ≤ k * k) (h2 : n + 1 < (l + 1) * k)
    (hx : 1 ≤ x) (hxl : x + l ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ k - 1 ∧ x ≤ pt n k j ∧ pt n k j ≤ x + l := by
  have hM : 0 < n + 1 := by omega
  have hk0 : 0 < k := by omega
  set j := (x * k + n) / (n + 1) with hj
  have e := Nat.div_add_mod (x * k + n) (n + 1)
  have e2 := Nat.mod_lt (x * k + n) hM
  rw [← hj] at e
  clear_value j
  have a1 : x * k ≤ j * (n + 1) := by nlinarith
  have a2 : j * (n + 1) ≤ x * k + n := by rw [mul_comm]; omega
  have a3 : 1 ≤ x * k := Nat.mul_pos hx hk0
  have a4 : (x + l + 1) * k ≤ (n + 1) * k := Nat.mul_le_mul_right _ (by omega)
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    have : j = 0 := by omega
    rw [this] at a1
    omega
  · have : j * (n + 1) < k * (n + 1) := by nlinarith
    have := lt_of_mul_lt_mul_right this (Nat.zero_le _)
    omega
  · rw [pt, ite_eq_left h1, Nat.le_div_iff_mul_le hk0]
    exact a1
  · rw [pt, ite_eq_left h1]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hk0]
    nlinarith

/-- If the piercing points are sparse, they are at distance more than `l`. -/
lemma sparse {n k l : ℕ} (hk : 3 ≤ k) (hl : l < k)
    (h : ¬ (n + 1 ≤ k * k ∧ n + 1 < (l + 1) * k)) :
    (∀ j j', 1 ≤ j → j < j' → j' ≤ k - 1 → pt n k j + l + 1 ≤ pt n k j') ∧
    ∀ j, 1 ≤ j → j ≤ k - 1 → l + 1 ≤ pt n k j ∧ pt n k j + l ≤ n := by
  have hk0 : 0 < k := by omega
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  by_cases h1 : n + 1 ≤ (c + 1) * (c + 1)
  · have h2 : (l + 1) * (c + 1) ≤ n + 1 := by
      by_contra hc; exact h ⟨h1, by omega⟩
    refine ⟨fun j j' _ hjj _ => ?_, fun j hj hj2 => ⟨?_, ?_⟩⟩
    · simp only [pt, ite_eq_left h1]
      rw [Nat.le_div_iff_mul_le hk0]
      have := Nat.div_mul_le_self (j * (n + 1)) (c + 1)
      have : (j + 1) * (n + 1) ≤ j' * (n + 1) := Nat.mul_le_mul_right _ hjj
      nlinarith
    · simp only [pt, ite_eq_left h1]
      rw [Nat.le_div_iff_mul_le hk0]
      have : 1 * (n + 1) ≤ j * (n + 1) := Nat.mul_le_mul_right _ hj
      omega
    · simp only [pt, ite_eq_left h1]
      have a := Nat.div_mul_le_self (j * (n + 1)) (c + 1)
      have b : j * (n + 1) ≤ c * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      have : (j * (n + 1) / (c + 1) + l + 1) * (c + 1) ≤ (n + 1) * (c + 1) := by nlinarith
      have := Nat.le_of_mul_le_mul_right this hk0
      omega
  · refine ⟨fun j j' _ hjj hj' => ?_, fun j hj hj2 => ?_⟩
    · simp only [pt, ite_eq_right h1]
      rw [ite_eq_right (by omega)]
      split_ifs
      · have : (j + 1) * (c + 1) ≤ c * (c + 1) := Nat.mul_le_mul_right _ (by omega)
        have : n + 1 - (c + 1) + (c + 1) = n + 1 := by
          have : (c + 1) ≤ (c + 1) * (c + 1) := Nat.le_mul_of_pos_left _ hk0
          omega
        nlinarith
      · have : (j + 1) * (c + 1) ≤ j' * (c + 1) := Nat.mul_le_mul_right _ hjj
        nlinarith
    · have h3 : 3 * (c + 1) ≤ (c + 1) * (c + 1) := Nat.mul_le_mul_right _ hk
      simp only [pt, ite_eq_right h1]
      split_ifs with e
      · omega
      · have : (j + 1) * (c + 1) ≤ c * (c + 1) := Nat.mul_le_mul_right _ (by omega)
        have : 1 * (c + 1) ≤ j * (c + 1) := Nat.mul_le_mul_right _ hj
        constructor
        · omega
        · nlinarith

open Classical in
/-- Left endpoints of the pierced intervals of length `l`. -/
noncomputable def P (n k l : ℕ) : Finset ℕ :=
  (Icc 1 (n - l)).filter fun x => ∃ j, 1 ≤ j ∧ j ≤ k - 1 ∧ x ≤ pt n k j ∧ pt n k j ≤ x + l

lemma card_P {n k l : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) (hl : l < k) :
    min (n - l) ((k - 1) * (l + 1)) ≤ (P n k l).card := by
  by_cases h : n + 1 ≤ k * k ∧ n + 1 < (l + 1) * k
  · have : P n k l = Icc 1 (n - l) := by
      ext x
      simp only [P, mem_filter, mem_Icc, and_iff_left_iff_imp]
      intro hx
      exact hit hk h.1 h.2 hx.1 (by omega)
    rw [this]
    simp
  · obtain ⟨s1, s2⟩ := sparse hk hl h
    apply (min_le_right _ _).trans
    have : (Icc 1 (k - 1) ×ˢ range (l + 1)).card ≤ (P n k l).card := by
      apply card_le_card_of_injOn (fun p => pt n k p.1 - p.2)
      · rintro ⟨j, t⟩ hp
        simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc, mem_range] at hp
        have := s2 j hp.1.1 hp.1.2
        simp only [P, coe_filter, mem_Icc, Set.mem_ofPred_eq]
        exact ⟨by omega, j, hp.1.1, hp.1.2, by omega, by omega⟩
      · rintro ⟨j, t⟩ hp ⟨j', t'⟩ hp' e
        simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc, mem_range] at hp hp'
        simp only at e
        have a := s2 j hp.1.1 hp.1.2
        have a' := s2 j' hp'.1.1 hp'.1.2
        rcases lt_trichotomy j j' with c | c | c
        · have := s1 j j' hp.1.1 c hp'.1.2
          omega
        · subst c
          have : t = t' := by omega
          rw [this]
        · have := s1 j' j hp'.1.1 c hp.1.2
          omega
    simpa using this

open Classical in
/-- Left endpoints of the edges of length `l` in the construction. -/
noncomputable def X (n k l : ℕ) : Finset ℕ := (Icc 1 (n - l)).filter fun x => Ed n k x (x + l)

lemma card_X_short {n k l : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) (hl : l < k)
    (hl1 : 1 ≤ l) (h : l ≠ 1 ∨ k = 3) :
    min (n - l) ((k - 1) * (l + 1)) ≤ (X n k l).card := by
  apply (card_P hk hn hl).trans
  apply card_le_card
  intro x hx
  simp only [P, X, mem_filter, mem_Icc] at hx ⊢
  refine ⟨hx.1, hx.1.1, by omega, by omega, hx.2, by omega, by omega⟩

lemma card_X_one {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    2 * (k - 1) ≤ (X n k 1).card + (n + 1 - 2 * k) := by
  have h1 := card_P (l := 1) hk hn (by omega)
  have h2 : P n k 1 ⊆ X n k 1 ∪ Icc k (n - k) := by
    intro x hx
    simp only [P, X, mem_union, mem_filter, mem_Icc] at hx ⊢
    by_cases hc : k ≤ x ∧ x ≤ n - k
    · exact Or.inr hc
    · exact Or.inl ⟨hx.1, hx.1.1, by omega, by omega, hx.2, by omega, by omega⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [Nat.card_Icc] at h3
  have h4 : 2 * (k - 1) ≤ min (n - 1) ((k - 1) * (1 + 1)) := by
    apply le_min <;> omega
  omega

lemma card_X_long {n k l : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) (hl : k ≤ l) (hln : l < n) :
    min (n - l) (k - 1) ≤ (X n k l).card := by
  have hpt : ∀ x, 1 ≤ x → x + l ≤ n → (x ≤ k / 2 ∨ n - (k - 1 - k / 2) < x + l) →
      ∃ j, 1 ≤ j ∧ j ≤ k - 1 ∧ x ≤ pt n k j ∧ pt n k j ≤ x + l := by
    intro x hx hxl hor
    by_cases h1 : n + 1 ≤ k * k
    · refine hit hk h1 ?_ hx hxl
      have : (k + 1) * k ≤ (l + 1) * k := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · rcases hor with c | c
      · refine ⟨1, le_rfl, by omega, ?_⟩
        rw [pt, ite_eq_right h1, ite_eq_right (by omega)]
        omega
      · refine ⟨k - 1, by omega, le_rfl, ?_⟩
        rw [pt, ite_eq_right h1, ite_eq_left rfl]
        omega
  have hsub : (Icc 1 (n - l)) \ (Icc (k / 2 + 1) (n - l - (k - 1 - k / 2))) ⊆ X n k l := by
    intro x hx
    simp only [X, mem_sdiff, mem_filter, mem_Icc] at hx ⊢
    have hor : x ≤ k / 2 ∨ n - (k - 1 - k / 2) < x + l := by omega
    exact ⟨hx.1, hx.1.1, by omega, by omega, hpt x hx.1.1 (by omega) hor, fun _ => hor, by omega⟩
  have h1 := card_le_card hsub
  have h2 := le_card_sdiff (Icc (k / 2 + 1) (n - l - (k - 1 - k / 2))) (Icc 1 (n - l))
  rw [Nat.card_Icc, Nat.card_Icc] at h2
  omega

lemma sum_long (c : ℕ) : ∀ N, c ≤ N →
    2 * ∑ m ∈ range N, min (m + 1) c = c * (c + 1) + 2 * (N - c) * c := by
  have h0 : ∀ N, N ≤ c → 2 * ∑ m ∈ range N, min (m + 1) c = N * (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro h
      rw [sum_range_succ, mul_add, ih (by omega), min_eq_left h]
      ring
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => rw [h0 c le_rfl]; simp
  | succ N hN ih =>
    rw [sum_range_succ, mul_add, ih, min_eq_right (by omega), Nat.succ_sub hN]
    simp only [Nat.succ_eq_add_one]
    ring

lemma sum_g (k : ℕ) : ∀ m, m ≤ k → 
    2 * ∑ l ∈ range m, (2 * k - (l + 1)) + m * (m + 1) = 4 * k * m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    have := ih (by omega)
    rw [sum_range_succ]
    obtain ⟨r, hr⟩ : ∃ r, 2 * k = r + (m + 1) := ⟨2 * k - (m + 1), by omega⟩
    have e : 2 * k - (m + 1) = r := by omega
    rw [e]
    nlinarith

lemma sum_short {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    ∑ l ∈ range (k - 1), (2 * k - (l + 1)) <
      ∑ l ∈ range (k - 1), (X n k (l + 1)).card + (k - 1) := by
  have hge : ∀ l, 2 ≤ l → l < k → 2 * k - l ≤ (X n k l).card := by
    intro l h1 h2
    refine le_trans (le_min (by omega) ?_) (card_X_short hk hn h2 (by omega) (by omega))
    have : (k - 1) * 3 ≤ (k - 1) * (l + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  by_cases h3 : k = 3
  · subst h3
    have a := card_X_short (l := 1) hk hn (by omega) le_rfl (Or.inr rfl)
    have b := hge 2 le_rfl (by omega)
    have : 4 ≤ min (n - 1) ((3 - 1) * (1 + 1)) := by apply le_min <;> omega
    simp only [Nat.reduceSub, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd]
    omega
  · obtain ⟨c, rfl⟩ : ∃ c, k = c + 4 := ⟨k - 4, by omega⟩
    have a := card_X_one hk hn
    have b := hge 2 le_rfl (by omega)
    have d := card_X_short (l := 3) hk hn (by omega) (by omega) (by omega)
    have t : ∑ l ∈ range c, (2 * (c + 4) - (l + 3 + 1)) ≤
        ∑ l ∈ range c, (X n (c + 4) (l + 3 + 1)).card := by
      apply sum_le_sum
      intro l hl
      rw [mem_range] at hl
      exact hge _ (by omega) (by omega)
    have e : c + 4 - 1 = c + 3 := by omega
    have e1 : (c + 4 - 1) * (3 + 1) = 4 * c + 12 := by omega
    rw [e1] at d
    rw [e, add_comm c 3, sum_range_add, sum_range_add]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd]
    have t' : ∑ l ∈ range c, (2 * (c + 4) - (3 + l + 1)) ≤
        ∑ l ∈ range c, (X n (c + 4) (3 + l + 1)).card := by
      simpa only [add_comm 3] using t
    rcases min_le_iff.1 d with d | d <;> omega

lemma sum_X {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    (k - 1) * n < ∑ l ∈ range (n - 1), (X n k (l + 1)).card := by
  have hsplit : n - 1 = (k - 1) + (n - k) := by omega
  rw [hsplit, sum_range_add]
  have hs := sum_short hk hn
  have hg := sum_g k (k - 1) (by omega)
  have hlong : ∑ m ∈ range (n - k), min (m + 1) (k - 1) ≤
      ∑ l ∈ range (n - k), (X n k (k - 1 + l + 1)).card := by
    rw [← sum_range_reflect]
    apply sum_le_sum
    intro l hl
    rw [mem_range] at hl
    refine le_trans (le_of_eq ?_) (card_X_long hk hn (by omega) (by omega))
    congr 1
    omega
  have hL := sum_long (k - 1) (n - k) (by omega)
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = 2 * (c + 1) + r := ⟨n - 2 * (c + 1), by omega⟩
  have e1 : c + 1 - 1 = c := by omega
  have e2 : 2 * (c + 1) + r - (c + 1) - c = r + 1 := by omega
  rw [e1] at hs hg hlong hL ⊢
  rw [e2] at hL
  nlinarith

lemma edges_ge (n k : ℕ) :
    ∑ l ∈ range (n - 1), (X n k (l + 1)).card ≤ (Gr n k).edgeSet.ncard := by
  classical
  rw [← card_sigma, ← Set.ncard_coe_finset]
  by_cases h0 : n = 0
  · subst h0; simp
  have : NeZero n := ⟨h0⟩
  apply Set.ncard_le_ncard_of_injOn
    (fun p : (_ : ℕ) × ℕ => s(Fin.ofNat n (p.2 - 1), Fin.ofNat n (p.2 + p.1)))
  · rintro ⟨l, x⟩ hp
    simp only [X, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_filter, mem_Icc] at hp
    simp only [SimpleGraph.mem_edgeSet, Gr]
    left
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (show x - 1 < n by omega),
      Nat.mod_eq_of_lt (show x + l < n by omega)]
    rw [show x - 1 + 1 = x by omega]
    exact hp.2.2
  · rintro ⟨l, x⟩ hp ⟨l', x'⟩ hp' e
    simp only [X, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_filter, mem_Icc] at hp hp'
    simp only [Sym2.eq_iff, Fin.ofNat, Fin.mk.injEq, Nat.mod_eq_of_lt (show x - 1 < n by omega),
      Nat.mod_eq_of_lt (show x + l < n by omega), Nat.mod_eq_of_lt (show x' - 1 < n by omega),
      Nat.mod_eq_of_lt (show x' + l' < n by omega)] at e
    have h1 : x = x' := by omega
    have h2 : l = l' := by omega
    rw [h1, h2]
  · exact Set.toFinite _

lemma sep_iff {n : ℕ} {x y u v : Fin n} (h1 : x < y) (h2 : u < v) (h : Separated x y u v) :
    y < u ∨ v < x := by
  by_contra hc
  push Not at hc
  rw [Separated, Set.disjoint_left] at h
  rcases le_total x u with c | c
  · exact h (a := u) ⟨c, hc.1⟩ ⟨le_rfl, h2.le⟩
  · exact h (a := x) ⟨le_rfl, h1.le⟩ ⟨c, hc.2⟩

lemma nest_iff {n : ℕ} {x y u v : Fin n} (h1 : x < y) (h2 : u < v) :
    Nested x y u v ↔ (x ≤ u ∧ v ≤ y) ∨ (u ≤ x ∧ y ≤ v) := by
  rw [Nested, Set.Icc_subset_Icc_iff h2.le, Set.Icc_subset_Icc_iff h1.le]

lemma Gr_ed {n k : ℕ} {i j : Fin n} (h : i < j) (ha : (Gr n k).Adj i j) :
    Ed n k (i + 1) (j + 1) := by
  rcases ha with ha | ha
  · exact ha
  · have := ha.2.1
    have : (i : ℕ) < j := h
    omega

/-- The constructed graph contains none of the three forbidden matchings. -/
theorem Gr_avoids {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    ¬ HasMatching (Gr n k) k Nested ∧ ¬ HasMatching (Gr n k) k Crossing ∧
    ¬ HasMatching (Gr n k) k Separated := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, h1, h2⟩
    refine no_nest hk hn (fun i => x i + 1) (fun i => y i + 1)
      (fun i => Gr_ed (h1 i).1 (h1 i).2) ?_ ?_
    · intro i j hij
      have := h2 i j hij
      simp only [ne_eq, Fin.ext_iff] at this
      omega
    · intro i j hij
      have := h2 i j hij
      rw [nest_iff (h1 i).1 (h1 j).1] at this
      simp only [ne_eq, Fin.ext_iff, Fin.le_def] at this
      omega
  · rintro ⟨x, y, h1, h2⟩
    refine no_cross hk hn (fun i => x i + 1) (fun i => y i + 1)
      (fun i => Gr_ed (h1 i).1 (h1 i).2) ?_ ?_
    · intro i j hij
      have := h2 i j hij
      simp only [ne_eq, Fin.ext_iff] at this
      omega
    · intro i j hij
      obtain ⟨a, b, c, d, e, f⟩ := h2 i j hij
      rw [nest_iff (h1 i).1 (h1 j).1] at f
      have e1 : ¬ (y i < x j) := by
        intro hlt
        apply e
        rw [Separated, Set.disjoint_left]
        intro z hz hz'
        exact absurd (hz'.1.trans hz.2) (not_le.2 hlt)
      have e2 : ¬ (y j < x i) := by
        intro hlt
        apply e
        rw [Separated, Set.disjoint_left]
        intro z hz hz'
        exact absurd (hz.1.trans hz'.2) (not_le.2 hlt)
      simp only [ne_eq, Fin.ext_iff, Fin.le_def, Fin.lt_def] at a b c d e1 e2 f
      omega
  · rintro ⟨x, y, h1, h2⟩
    refine no_sep hk (fun i => x i + 1) (fun i => y i + 1)
      (fun i => Gr_ed (h1 i).1 (h1 i).2) ?_
    intro i j hij
    have := sep_iff (h1 i).1 (h1 j).1 (h2 i j hij).2.2.2.2
    simp only [Fin.lt_def] at this
    omega

/-- The proposed equality fails for every single pair `(k, n)` in the range: the extremal number
is always strictly larger than `(k-1) n`. -/
theorem always_larger {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n) : (k - 1) * n < exAll n k := by
  refine lt_of_lt_of_le ((sum_X hk hn).trans_le (edges_ge n k)) ?_
  apply le_csSup
  · refine ⟨(Set.univ : Set (Sym2 (Fin n))).ncard, ?_⟩
    rintro m ⟨G, -, -, -, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  · obtain ⟨a, b, c⟩ := Gr_avoids hk hn
    exact ⟨Gr n k, a, b, c, rfl⟩

/-- The answer to Question 4.2 is negative (see `always_larger` for the strong form). -/
theorem solution : ¬ Statement := by
  intro h
  exact absurd (h 3 6 le_rfl le_rfl) (always_larger le_rfl le_rfl).ne'

end Swarm
