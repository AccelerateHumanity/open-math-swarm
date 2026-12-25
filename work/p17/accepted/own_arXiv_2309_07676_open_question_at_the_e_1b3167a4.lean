import Mathlib

namespace Swarm

/-- A simplicial complex `(V, H)` as in Section 2 of arXiv:2309.07676: a family `H` of subsets of
the finite set `V` which contains all subsets with at most one element (`P_{≤ 1}(V) ⊆ H`) and is
closed under taking subsets. -/
structure Complex (V : Type) where
  /-- The faces. -/
  faces : Set (Finset V)
  /-- `P_{≤ 1}(V) ⊆ H`. -/
  small_mem : ∀ X : Finset V, X.card ≤ 1 → X ∈ faces
  /-- If `X ⊆ I ∈ H` then `X ∈ H`. -/
  down_closed : ∀ X I : Finset V, X ⊆ I → I ∈ faces → X ∈ faces

/-- The up operator: `H^up = H ∪ {I ∪ {p} | I ∈ H, p ∈ V \ I}`. -/
def Complex.up {V : Type} [DecidableEq V] (H : Complex V) : Complex V where
  faces := H.faces ∪ {X | ∃ I ∈ H.faces, ∃ p, p ∉ I ∧ X = I ∪ {p}}
  small_mem X hX := Or.inl (H.small_mem X hX)
  down_closed X Y hXY hY := by
    rcases hY with hY | ⟨I, hI, p, hp, rfl⟩
    · exact Or.inl (H.down_closed X Y hXY hY)
    · by_cases h : p ∈ X
      · refine Or.inr ⟨X.erase p, H.down_closed _ I ?_ hI, p, by simp, ?_⟩
        · intro x hx
          have h1 := hXY (Finset.mem_of_mem_erase hx)
          have h2 := Finset.ne_of_mem_erase hx
          simpa [h2] using h1
        · ext x
          by_cases hx : x = p <;> simp [hx, h]
      · refine Or.inl (H.down_closed _ I ?_ hI)
        intro x hx
        have h1 := hXY hx
        have h2 : x ≠ p := fun e => h (e ▸ hx)
        simpa [h2] using h1

/-- The counting function `α_H : ℕ → ℕ`: `α_H(n)` is the number of faces with `n` elements. -/
noncomputable def Complex.count {V : Type} (H : Complex V) (n : ℕ) : ℕ :=
  {X : Finset V | X ∈ H.faces ∧ X.card = n}.ncard

/-- `α : ℕ → ℕ` is unimodal if for some `m` it is weakly increasing up to `m` and weakly
decreasing from `m` on. -/
def Unimodal (α : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, (∀ i j, i < j → j ≤ m → α i ≤ α j) ∧ (∀ i j, m ≤ i → i < j → α j ≤ α i)

/-- The question left open at the end of Section 3.1 of S. Margolis, J. Rhodes, P. V. Silva,
*Topics in Boolean Representable Simplicial Complexes*, arXiv:2309.07676, read as an assertion:
for every simplicial complex `H` on a finite nonempty set, if `α_H` is unimodal then `α_{H^up}`
is unimodal. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (H : Complex V),
    Unimodal H.count → Unimodal H.up.count

/-! ### Complexes on `Fin m ⊕ Fin N` whose faces depend only on `X ∩ Fin m` and `|X ∩ Fin N|` -/

/-- `H` is described by `P`: `X` is a face iff `P (X ∩ Fin m) |X ∩ Fin N|`. -/
def Desc {m N : ℕ} (H : Complex (Fin m ⊕ Fin N)) (P : Finset (Fin m) → ℕ → Bool) : Prop :=
  ∀ X : Finset (Fin m ⊕ Fin N), X ∈ H.faces ↔ P X.toLeft X.toRight.card = true

/-- The description of `H^up` in terms of that of `H`. -/
def upP {m : ℕ} (P : Finset (Fin m) → ℕ → Bool) (A : Finset (Fin m)) (b : ℕ) : Bool :=
  P A b || (decide (∃ a ∈ A, P (A.erase a) b = true) || (decide (1 ≤ b) && P A (b - 1)))

lemma mem_up {V : Type} [DecidableEq V] (H : Complex V) (X : Finset V) :
    X ∈ H.up.faces ↔ X ∈ H.faces ∨ ∃ p ∈ X, X.erase p ∈ H.faces := by
  constructor
  · rintro (h | ⟨I, hI, p, hp, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨p, by simp, ?_⟩
      have : (I ∪ {p}).erase p = I := by
        ext x
        by_cases hx : x = p <;> simp [hx, hp]
      rwa [this]
  · rintro (h | ⟨p, hp, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨X.erase p, h, p, by simp, ?_⟩
      ext x
      by_cases hx : x = p <;> simp [hx, hp]

lemma Desc.up {m N : ℕ} {H : Complex (Fin m ⊕ Fin N)} {P} (h : Desc H P) : Desc H.up (upP P) := by
  intro X
  rw [mem_up, h X]
  have hl : ∀ a, (X.erase (Sum.inl a)).toLeft = X.toLeft.erase a := by
    intro a; ext x; simp
  have hl' : ∀ a, (X.erase (Sum.inl a)).toRight = X.toRight := by
    intro a; ext x; simp
  have hr : ∀ b, (X.erase (Sum.inr b)).toLeft = X.toLeft := by
    intro a; ext x; simp
  have hr' : ∀ b, (X.erase (Sum.inr b)).toRight = X.toRight.erase b := by
    intro a; ext x; simp
  simp only [upP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨p | p, hp, hf⟩
    · rw [h, hl, hl'] at hf
      exact Or.inl ⟨p, by simpa using hp, hf⟩
    · rw [h, hr, hr', Finset.card_erase_of_mem (by simpa using hp)] at hf
      exact Or.inr ⟨Finset.card_pos.2 ⟨p, by simpa using hp⟩, hf⟩
  · rintro (⟨a, ha, hf⟩ | ⟨hb, hf⟩)
    · refine ⟨Sum.inl a, by simpa using ha, ?_⟩
      rwa [h, hl, hl']
    · obtain ⟨b, hb⟩ := Finset.card_pos.1 hb
      refine ⟨Sum.inr b, by simpa using hb, ?_⟩
      rwa [h, hr, hr', Finset.card_erase_of_mem hb]

/-- Counting the `k`-element faces by their intersection `A` with `Fin m`. -/
lemma Desc.count_eq {m N : ℕ} {H : Complex (Fin m ⊕ Fin N)} {P} (h : Desc H P) (k : ℕ) :
    H.count k = ∑ A : Finset (Fin m),
      if A.card ≤ k ∧ P A (k - A.card) = true then N.choose (k - A.card) else 0 := by
  classical
  have h1 : {X : Finset (Fin m ⊕ Fin N) | X ∈ H.faces ∧ X.card = k} =
      ((Finset.univ.filter fun X : Finset (Fin m ⊕ Fin N) =>
        P X.toLeft X.toRight.card = true ∧ X.card = k : Finset _) : Set _) := by
    ext X; simp [h X]
  rw [Complex.count, h1, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := Finset.toLeft) (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs with hA
  · have : (Finset.univ.filter fun X : Finset (Fin m ⊕ Fin N) =>
        P X.toLeft X.toRight.card = true ∧ X.card = k).filter (fun X => X.toLeft = A) =
        (Finset.powersetCard (k - A.card) (Finset.univ : Finset (Fin N))).image
          (fun B => A.disjSum B) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨⟨_, hc⟩, rfl⟩
        refine ⟨X.toRight, ?_, Finset.toLeft_disjSum_toRight⟩
        have := X.card_toLeft_add_card_toRight
        omega
      · rintro ⟨B, hB, rfl⟩
        have := hA.1
        simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.card_disjSum, hB]
        exact ⟨⟨hA.2, by omega⟩, trivial⟩
    rw [this, Finset.card_image_of_injective, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    intro B B' hB
    simpa using congrArg Finset.toRight hB
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro X hX rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    have := X.card_toLeft_add_card_toRight
    apply hA
    have e : k - X.toLeft.card = X.toRight.card := by omega
    rw [e]
    exact ⟨by omega, hX.1⟩

/-- The base description: `X` is a face iff `|X| ≤ 1`, or `X ⊆ Fin m` and `X` is a pair or a
triple satisfying `T`. -/
def baseP {m : ℕ} (T : Finset (Fin m) → Bool) (A : Finset (Fin m)) (b : ℕ) : Bool :=
  decide (A.card + b ≤ 1) || (decide (b = 0) && (decide (A.card = 2) ||
    (decide (A.card = 3) && T A)))

/-- All points, all pairs inside `Fin m`, and the triples of `Fin m` satisfying `T`. -/
def base (m N : ℕ) (T : Finset (Fin m) → Bool) : Complex (Fin m ⊕ Fin N) where
  faces := {X | baseP T X.toLeft X.toRight.card = true}
  small_mem X hX := by
    have := X.card_toLeft_add_card_toRight
    simp only [Set.mem_ofPred_eq, baseP, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (by omega)
  down_closed X I hXI hI := by
    have h1 : X.toLeft ⊆ I.toLeft := Finset.toLeft_subset_toLeft hXI
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_le_card (Finset.toRight_subset_toRight hXI)
    simp only [Set.mem_ofPred_eq, baseP, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hI ⊢
    rcases hI with hI | ⟨hb, hI | ⟨hI, hT⟩⟩
    · left; omega
    · by_cases h : X.toLeft.card = 2
      · right; exact ⟨by omega, Or.inl h⟩
      · left; omega
    · by_cases h : X.toLeft.card = 3
      · right
        have : X.toLeft = I.toLeft := Finset.eq_of_subset_of_card_le h1 (by omega)
        exact ⟨by omega, Or.inr ⟨h, by rw [this]; exact hT⟩⟩
      · by_cases h' : X.toLeft.card = 2
        · right; exact ⟨by omega, Or.inl h'⟩
        · left; omega

lemma base_desc (m N : ℕ) (T : Finset (Fin m) → Bool) : Desc (base m N T) (baseP T) :=
  fun _ => Iff.rfl

lemma count_zero_of_bound {V : Type} (H : Complex V) (d : ℕ) (h : ∀ X ∈ H.faces, X.card ≤ d)
    (k : ℕ) (hk : d < k) : H.count k = 0 := by
  have : {X : Finset V | X ∈ H.faces ∧ X.card = k} = ∅ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hX hc
    have := h X hX
    omega
  rw [Complex.count, this, Set.ncard_empty]

lemma base_bound (m N : ℕ) (T : Finset (Fin m) → Bool) : ∀ X ∈ (base m N T).faces, X.card ≤ 3 := by
  intro X hX
  have := X.card_toLeft_add_card_toRight
  simp only [base, Set.mem_ofPred_eq, baseP, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hX
  omega

lemma up_bound {V : Type} [DecidableEq V] (H : Complex V) (d : ℕ) (h : ∀ X ∈ H.faces, X.card ≤ d) :
    ∀ X ∈ H.up.faces, X.card ≤ d + 1 := by
  rintro X (hX | ⟨I, hI, p, hp, rfl⟩)
  · exact (h X hX).trans (Nat.le_succ d)
  · exact (Finset.card_union_le _ _).trans (by simpa using h I hI)

/-- A dip in the values contradicts unimodality. -/
lemma not_unimodal {α : ℕ → ℕ} (k : ℕ) (h1 : α (k + 1) < α k) (h2 : α (k + 1) < α (k + 2)) :
    ¬ Unimodal α := by
  rintro ⟨m, hi, hd⟩
  by_cases h : k + 1 ≤ m
  · exact absurd (hi k (k + 1) (by omega) h) (by omega)
  · exact absurd (hd (k + 1) (k + 2) (by omega) (by omega)) (by omega)

/-! ### The counterexample on `8 + 43 = 51` points -/

/-- A system of 28 triples in `Fin 8` such that each 4-subset of `Fin 8` contains one of them:
the 20 triples of Turán's system and 8 more. -/
def T8 : Finset (Finset (Fin 8)) :=
  {{0, 1, 3}, {0, 1, 6}, {0, 2, 5}, {0, 3, 4}, {0, 3, 6}, {0, 3, 7}, {0, 4, 6}, {0, 6, 7},
   {1, 2, 4}, {1, 2, 7}, {1, 3, 6}, {1, 4, 5}, {1, 4, 7}, {1, 5, 7}, {2, 3, 5}, {2, 4, 7},
   {2, 5, 6}, {3, 4, 6}, {3, 6, 7}, {4, 5, 7}, {0, 1, 2}, {0, 1, 4}, {0, 1, 5}, {0, 1, 7},
   {0, 2, 3}, {0, 2, 4}, {0, 2, 6}, {0, 2, 7}}

/-- The counterexample `H`: 51 points, the 28 pairs in `Fin 8` and the 28 triples of `T8`. -/
def H51 : Complex (Fin 8 ⊕ Fin 43) := base 8 43 fun A => decide (A ∈ T8)

lemma H51_desc : Desc H51 (baseP fun A => decide (A ∈ T8)) := base_desc _ _ _

lemma H51_0 : H51.count 0 = 1 := by rw [H51_desc.count_eq]; decide +kernel
lemma H51_1 : H51.count 1 = 51 := by rw [H51_desc.count_eq]; decide +kernel
lemma H51_2 : H51.count 2 = 28 := by rw [H51_desc.count_eq]; decide +kernel
lemma H51_3 : H51.count 3 = 28 := by rw [H51_desc.count_eq]; decide +kernel
lemma H51_up_2 : H51.up.count 2 = 1275 := by rw [H51_desc.up.count_eq]; decide +kernel
lemma H51_up_3 : H51.up.count 3 = 1260 := by rw [H51_desc.up.count_eq]; decide +kernel
lemma H51_up_4 : H51.up.count 4 = 1274 := by rw [H51_desc.up.count_eq]; decide +kernel

lemma H51_unimodal : Unimodal H51.count := by
  have h0 := H51_0
  have h1 := H51_1
  have h2 := H51_2
  have h3 := H51_3
  have hz := count_zero_of_bound H51 3 (base_bound _ _ _)
  refine ⟨1, fun i j hij hj => ?_, fun i j hi hij => ?_⟩
  · obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    omega
  · rcases Nat.lt_or_ge 3 j with h | h
    · rw [hz j h]; exact Nat.zero_le _
    · interval_cases j <;> interval_cases i <;> omega

/-- The answer to the question is negative. -/
theorem solution : ¬ Statement := by
  intro h
  refine not_unimodal 2 ?_ ?_ (h _ H51 H51_unimodal)
  · rw [H51_up_2, H51_up_3]; norm_num
  · rw [H51_up_3, H51_up_4]; norm_num

/-! ### A counterexample which is itself of the form `K^up`

By Theorem 3.1 of the paper every complex `K^up` is boolean representable, so the implication
fails for boolean representable complexes as well. -/

/-- 44 triples in `Fin 10`: Turán's system for the partition into residue classes mod 3, without
the triple `{0, 1, 3}`. -/
def T10 : Finset (Finset (Fin 10)) :=
  {{0, 1, 6}, {0, 1, 9}, {0, 2, 5}, {0, 2, 8}, {0, 3, 4}, {0, 3, 6}, {0, 3, 7}, {0, 3, 9}, {0, 4, 6}, {0, 4, 9},
   {0, 5, 8}, {0, 6, 7}, {0, 6, 9}, {0, 7, 9}, {1, 2, 4}, {1, 2, 7}, {1, 3, 6}, {1, 3, 9}, {1, 4, 5}, {1, 4, 7},
   {1, 4, 8}, {1, 5, 7}, {1, 6, 9}, {1, 7, 8}, {2, 3, 5}, {2, 3, 8}, {2, 4, 7}, {2, 5, 6}, {2, 5, 8}, {2, 5, 9},
   {2, 6, 8}, {2, 8, 9}, {3, 4, 6}, {3, 4, 9}, {3, 5, 8}, {3, 6, 7}, {3, 6, 9}, {3, 7, 9}, {4, 5, 7}, {4, 6, 9},
   {4, 7, 8}, {5, 6, 8}, {5, 8, 9}, {6, 7, 9}}

/-- 122 points, the 45 pairs in `Fin 10` and the 44 triples of `T10`. -/
def K122 : Complex (Fin 10 ⊕ Fin 112) := base 10 112 fun A => decide (A ∈ T10)

lemma K122_desc : Desc K122 (baseP fun A => decide (A ∈ T10)) := base_desc _ _ _

lemma K122_0 : K122.up.count 0 = 1 := by rw [K122_desc.up.count_eq]; decide +kernel
lemma K122_1 : K122.up.count 1 = 122 := by rw [K122_desc.up.count_eq]; decide +kernel
lemma K122_2 : K122.up.count 2 = 7381 := by rw [K122_desc.up.count_eq]; decide +kernel
lemma K122_3 : K122.up.count 3 = 5160 := by rw [K122_desc.up.count_eq]; decide +kernel
lemma K122_4 : K122.up.count 4 = 5135 := by rw [K122_desc.up.count_eq]; decide +kernel
lemma K122_up_3 : K122.up.up.count 3 = 295240 := by
  rw [K122_desc.up.up.count_eq]; decide +kernel
lemma K122_up_4 : K122.up.up.count 4 = 293370 := by
  rw [K122_desc.up.up.count_eq]; decide +kernel
lemma K122_up_5 : K122.up.up.count 5 = 296940 := by
  rw [K122_desc.up.up.count_eq]; decide +kernel

/-- There is a complex `K` such that `H = K^up` has a unimodal counting function while `H^up`
does not. -/
theorem counterexample_of_form_up : ∃ K : Complex (Fin 10 ⊕ Fin 112),
    Unimodal K.up.count ∧ ¬ Unimodal K.up.up.count := by
  refine ⟨K122, ?_, not_unimodal 3 ?_ ?_⟩
  · have h0 := K122_0
    have h1 := K122_1
    have h2 := K122_2
    have h3 := K122_3
    have h4 := K122_4
    have hz := count_zero_of_bound K122.up 4 (up_bound _ 3 (base_bound _ _ _))
    refine ⟨2, fun i j hij hj => ?_, fun i j hi hij => ?_⟩
    · interval_cases j <;> interval_cases i <;> omega
    · rcases Nat.lt_or_ge 4 j with h | h
      · rw [hz j h]; exact Nat.zero_le _
      · interval_cases j <;> interval_cases i <;> omega
  · rw [K122_up_3, K122_up_4]; norm_num
  · rw [K122_up_4, K122_up_5]; norm_num

end Swarm
