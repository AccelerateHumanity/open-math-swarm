/-! ### Finite geometry of the local model -/

set_option synthInstance.maxSize 4000

/-- Which of the two clusters `C(a,c)`, `C(c,a)` a local cell belongs to. -/
def ori (q : LocCell) : Bool :=
  (decide (q.1.2.1.1 = q.1.1.1 + 1)) ^^ (q.1.1.2 ^^ (q.1.2.1.2 ^^ q.1.2.2.2))

/-- The axis carrying the symbol `c`. -/
def cax (q : LocCell) : Fin 3 := q.1.2.1.1

/-- The half-turn of the right face. -/
def Rsq : Equiv.Perm LocCell := ltw 2 0 true ^ 2

/-- Sign change of the infinite coordinate; it swaps the two clusters. -/
def phi (q : LocCell) : LocCell := ⟨(q.1.1, q.1.2.1, (q.1.2.2.1, !q.1.2.2.2)), q.2⟩

theorem ori_ltw : ∀ (k i : Fin 3) (s : Bool) (q : LocCell), ori (ltw k i s q) = ori q := by
  decide +kernel

theorem cax_ltw_one : ∀ (i : Fin 3) (s : Bool) (q : LocCell), cax (ltw 1 i s q) = cax q := by
  decide +kernel

theorem cax_ltw_sq : ∀ (k i : Fin 3) (s : Bool) (q : LocCell),
    cax ((ltw k i s ^ 2) q) = cax q := by
  decide +kernel

theorem cax_ltw_same : ∀ (k i : Fin 3) (s : Bool) (q : LocCell),
    cax (ltw k i s q) = i ↔ cax q = i := by
  decide +kernel

theorem ori_phi : ∀ q : LocCell, ori (phi q) = !ori q := by decide +kernel

theorem phi_ltw : ∀ (k i : Fin 3) (s : Bool) (q : LocCell), k ≠ 2 →
    phi (ltw k i s q) = ltw k i s (phi q) := by decide +kernel

theorem phi_phi : ∀ q : LocCell, phi (phi q) = q := by decide +kernel

theorem geo_ring : ∀ (x : Fin 3) (s : Bool), ∃ u : LocCell, ori u = true ∧ cax u = x ∧
    [u, ltw 1 x s u, ltw 1 x s (ltw 1 x s u), ltw 1 x s (ltw 1 x s (ltw 1 x s u))].Nodup := by
  decide +kernel

theorem geo_face : ∀ (x : Fin 3) (s : Bool), ∃ u : LocCell, ori u = true ∧ cax u ≠ x ∧
    [u, ltw 2 x s u, ltw 2 x s (ltw 2 x s u), ltw 2 x s (ltw 2 x s (ltw 2 x s u))].Nodup := by
  decide +kernel

theorem geo_c1 : ∀ (x : Fin 3) (s : Bool) (y : Fin 3) (s' : Bool), y ≠ x → ∃ u : LocCell,
    ori u = true ∧ [(ltw 0 x s ^ 2) u, u, ltw 2 y s' u, ltw 2 y s' (ltw 2 y s' u),
      ltw 2 y s' (ltw 2 y s' (ltw 2 y s' u))].Nodup := by
  decide +kernel

theorem geo_c2 : ∀ (x : Fin 3) (s : Bool) (y : Fin 3) (s' : Bool), y ≠ x → ∃ u : LocCell,
    ori u = true ∧ [ltw 1 y s' u, u, ltw 0 x s u, ltw 0 x s (ltw 0 x s u),
      ltw 0 x s (ltw 0 x s (ltw 0 x s u))].Nodup := by
  decide +kernel

theorem geo_t : ∀ (x : Fin 3) (s : Bool) (y : Fin 3) (s' : Bool), y ≠ x → ∃ u : LocCell,
    ori u = true ∧ cax u = x ∧ [u, (ltw 1 x s ^ 2) u, (ltw 2 y s' ^ 2) u].Nodup := by
  decide +kernel

theorem geo_dx : ∀ (x : Fin 3) (s : Bool), ∃ u v : LocCell,
    ori u = true ∧ ori v = true ∧ cax u = x ∧ cax v = x ∧
      [u, (ltw 1 x s ^ 2) u, v, (ltw 1 x s ^ 2) v].Nodup := by
  decide +kernel

theorem geo_dw : ∀ (x : Fin 3) (s : Bool) (w : Fin 3) (s' : Bool), w ≠ x → ∃ u v : LocCell,
    ori u = true ∧ ori v = true ∧ cax u = w ∧ cax v = w ∧
      [u, (ltw 0 x s ^ 2) u, v, (ltw 2 x s' ^ 2) v].Nodup := by
  decide +kernel

theorem geo_p : ∀ (x : Fin 3) (s : Bool) (w : Fin 3), w ≠ x → ∃ u : LocCell,
    ori u = true ∧ cax u = w ∧ u ≠ (ltw 0 x s ^ 2) u := by
  decide +kernel

theorem card_cax : ∀ w : Fin 3,
    (Finset.univ.filter (fun q : LocCell => ori q = true ∧ cax q = w)).card = 8 := by
  decide +kernel

theorem card_ori : ∀ o : Bool, (Finset.univ.filter (fun q : LocCell => ori q = o)).card = 24 := by
  decide +kernel

/-- The two pairs of cells of the cluster `o` exchanged by the half-turn of the right face. -/
theorem exists_pairs : ∀ o : Bool, ∃ p₁ p₂ : LocCell, ori p₁ = o ∧ ori p₂ = o ∧
    [p₁, Rsq p₁, p₂, Rsq p₂].Nodup ∧
    ∀ q : LocCell, ori q = o → Rsq q = q ∨ q = p₁ ∨ q = Rsq p₁ ∨ q = p₂ ∨ q = Rsq p₂ := by
  decide +kernel

theorem Rsq_Rsq : ∀ q : LocCell, Rsq (Rsq q) = q := by decide +kernel

theorem ori_Rsq : ∀ q : LocCell, ori (Rsq q) = ori q := by decide +kernel

theorem solQ_balanced : ∀ (o : Bool) (γ : Color),
    (Finset.univ.filter (fun q : LocCell => ori q = o ∧ solQ q = γ)).card = 4 := by decide +kernel

theorem solQ_Rsq : ∀ q : LocCell, solQ (Rsq q) = solQ q := by decide +kernel

/-! ### Colourings with prescribed colour counts -/

theorem exists_quota {α : Type} [DecidableEq α] (B : Finset α) (n : Color → ℕ)
    (h : ∑ γ, n γ = B.card) : ∃ c : α → Color, ∀ γ, (B.filter (fun q => c q = γ)).card = n γ := by
  have h1 : Fintype.card B = Fintype.card (Σ γ : Color, Fin (n γ)) := by
    simp [h]
  let e := Fintype.equivOfCardEq h1
  refine ⟨fun q => if hq : q ∈ B then (e ⟨q, hq⟩).1 else (0, true), fun γ => ?_⟩
  have h2 : (Finset.univ.filter (fun z : Σ γ : Color, Fin (n γ) => z.1 = γ)).card = n γ := by
    have : (Finset.univ.filter (fun z : Σ γ : Color, Fin (n γ) => z.1 = γ))
        = Finset.univ.image (fun i : Fin (n γ) => (⟨γ, i⟩ : Σ γ : Color, Fin (n γ))) := by
      ext ⟨g, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro rfl; exact ⟨i, rfl⟩
      · rintro ⟨j, hj⟩; exact (congrArg Sigma.fst hj).symm
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  rw [← h2]
  refine Finset.card_bij' (fun q hq => e ⟨q, (Finset.mem_filter.1 hq).1⟩)
    (fun z _ => (e.symm z).1) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
    simpa [h3] using h4
  · intro z hz
    simpa using hz
  · intro q hq
    simp
  · intro z hz
    simp

theorem exists_quota_ext {α : Type} [DecidableEq α] (B P : Finset α) (c₀ : α → Color)
    (n : Color → ℕ) (h : ∑ γ, n γ = B.card)
    (h0 : ∀ γ, ((B ∩ P).filter (fun q => c₀ q = γ)).card ≤ n γ) :
    ∃ c : α → Color, (∀ q ∈ B, q ∈ P → c q = c₀ q) ∧
      ∀ γ, (B.filter (fun q => c q = γ)).card = n γ := by
  obtain ⟨c, hc⟩ := exists_quota (B \ P)
    (fun γ => n γ - ((B ∩ P).filter (fun q => c₀ q = γ)).card) (by
      rw [Finset.sum_tsub_distrib _ (fun γ _ => h0 γ), h,
        ← Finset.card_eq_sum_card_fiberwise (f := c₀) (t := Finset.univ) (by simp)]
      have := Finset.card_sdiff_add_card_inter B P
      omega)
  refine ⟨fun q => if q ∈ P then c₀ q else c q, fun q _ h => by simp [h], fun γ => ?_⟩
  have h1 : B.filter (fun q => (if q ∈ P then c₀ q else c q) = γ) =
      ((B ∩ P).filter (fun q => c₀ q = γ)) ∪ ((B \ P).filter (fun q => c q = γ)) := by
    ext q
    by_cases hq : q ∈ P <;> simp [hq]
  rw [h1, Finset.card_union_of_disjoint, hc]
  · have := h0 γ; omega
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at hq hq'
    exact hq'.1.2 hq.1.2

theorem exists_quota_two {α : Type} [DecidableEq α] (A X P : Finset α) (hX : X ⊆ A)
    (c₀ : α → Color) (n m : Color → ℕ) (hn : ∑ γ, n γ = X.card) (hm : ∑ γ, m γ + X.card = A.card)
    (h0 : ∀ γ, ((X ∩ P).filter (fun q => c₀ q = γ)).card ≤ n γ)
    (h1 : ∀ γ, (((A \ X) ∩ P).filter (fun q => c₀ q = γ)).card ≤ m γ) :
    ∃ c : α → Color, (∀ q ∈ A, q ∈ P → c q = c₀ q) ∧
      (∀ γ, (X.filter (fun q => c q = γ)).card = n γ) ∧
      ∀ γ, (A.filter (fun q => c q = γ)).card = n γ + m γ := by
  obtain ⟨c, hc, hc'⟩ := exists_quota_ext X P c₀ n hn h0
  obtain ⟨d, hd, hd'⟩ := exists_quota_ext (A \ X) P c₀ m
    (by have := Finset.card_sdiff_add_card_eq_card hX; omega) h1
  have e1 : ∀ γ, X.filter (fun q => (if q ∈ X then c q else d q) = γ)
      = X.filter (fun q => c q = γ) := fun γ =>
    Finset.filter_congr (fun q hq => by simp [hq])
  refine ⟨fun q => if q ∈ X then c q else d q, ?_, ?_, ?_⟩
  · intro q hq hP
    by_cases h : q ∈ X
    · simp only [h, ite_true]; exact hc q h hP
    · simp only [h, ite_false]; exact hd q (by simp [hq, h]) hP
  · intro γ; rw [e1, hc']
  · intro γ
    have : A.filter (fun q => (if q ∈ X then c q else d q) = γ) =
        X.filter (fun q => c q = γ) ∪ (A \ X).filter (fun q => d q = γ) := by
      ext q
      by_cases hq : q ∈ X
      · simp [hq, hX hq]
      · simp [hq]
    rw [this, Finset.card_union_of_disjoint, hc', hd']
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hq hq'
    exact hq'.1.2 hq.1

/-- Colour counts `(2,2,1,1,1,1)`. -/
def cnt₁ (γ : Color) : ℕ := if γ.1 = 0 then 2 else 1
/-- Colour counts `(2,2,3,3,3,3)`. -/
def cnt₂ (γ : Color) : ℕ := if γ.1 = 0 then 2 else 3
/-- Colour counts `(1,1,3,1,1,1)`. -/
def cnt₃ (γ : Color) : ℕ := if γ = (1, true) then 3 else 1
/-- Colour counts `(3,3,1,3,3,3)`. -/
def cnt₄ (γ : Color) : ℕ := if γ = (1, true) then 1 else 3

theorem coloring_one {α : Type} [DecidableEq α] (A X : Finset α) (hA : A.card = 24)
    (hX : X ⊆ A) (hX8 : X.card = 8) (p₁ p₁' p₂ p₂' : α) (hp₁ : p₁ ∈ A) (hp₁' : p₁' ∈ A)
    (hp₂ : p₂ ∈ A) (hp₂' : p₂' ∈ A) (hd : [p₁, p₁', p₂, p₂'].Nodup) :
    ∃ c : α → Color, (∀ γ, (A.filter (fun q => c q = γ)).card = 4) ∧ c p₁ = c p₁' ∧
      c p₂ = c p₂' ∧ ∀ γ, 1 ≤ (X.filter (fun q => c q = γ)).card ∧
        (X.filter (fun q => c q = γ)).card ≤ 2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hd
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6, -⟩ := hd
  let P : Finset α := {p₁, p₁', p₂, p₂'}
  let c₀ : α → Color := fun q => if q = p₁ ∨ q = p₁' then (0, true) else (0, false)
  have key : ∀ (Y : Finset α) (γ : Color),
      ((Y ∩ P).filter (fun q => c₀ q = γ)).card ≤ if γ.1 = 0 then 2 else 0 := by
    intro Y γ
    have : (Y ∩ P).filter (fun q => c₀ q = γ) ⊆
        if γ = (0, true) then {p₁, p₁'} else if γ = (0, false) then {p₂, p₂'} else ∅ := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_inter, P, Finset.mem_insert,
        Finset.mem_singleton, c₀] at hq
      obtain ⟨⟨-, h1⟩, h2⟩ := hq
      split_ifs at h2 with h3
      · subst h2; simpa using h3
      · subst h2
        simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, ite_false, ite_true]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    refine (Finset.card_le_card this).trans ?_
    split_ifs with h1 h2 h3 h4 <;> first | exact Finset.card_le_two | simp_all
  obtain ⟨c, h1, h2, h3⟩ := exists_quota_two A X P hX c₀ cnt₁ cnt₂ (by rw [hX8]; decide)
    (by rw [hX8, hA]; decide)
    (fun γ => (key X γ).trans (by unfold cnt₁; split_ifs <;> simp))
    (fun γ => (key _ γ).trans (by unfold cnt₂; split_ifs <;> simp))
  refine ⟨c, fun γ => ?_, ?_, ?_, fun γ => ?_⟩
  · rw [h3]; revert γ; decide
  · rw [h1 _ hp₁ (by simp [P]), h1 _ hp₁' (by simp [P])]; simp [c₀]
  · rw [h1 _ hp₂ (by simp [P]), h1 _ hp₂' (by simp [P])]
    simp [c₀, Ne.symm d2, Ne.symm d3, Ne.symm d4, Ne.symm d5]
  · rw [h2]; revert γ; decide

theorem coloring_two {α : Type} [DecidableEq α] (A X V : Finset α) (hA : A.card = 24)
    (hX : X ⊆ A) (hX8 : X.card = 8) (p₁ p₁' p₂ p₂' : α) (hp₁ : p₁ ∈ A) (hp₁' : p₁' ∈ A)
    (hp₂ : p₂ ∈ A) (hp₂' : p₂' ∈ A) (hd : [p₁, p₁', p₂, p₂'].Nodup) (h₁ : p₁ ∉ X) (h₂ : p₂ ∉ X)
    (hV : V ⊆ X) (hV3 : V.card = 3) (hV₁ : p₁' ∉ V) (hV₂ : p₂' ∉ V) :
    ∃ c : α → Color, (∀ γ, (A.filter (fun q => c q = γ)).card = 4) ∧ c p₁ = c p₁' ∧
      c p₂ = c p₂' ∧ ∀ q ∈ X, ∀ q' ∈ X, q ≠ q' → c q = c q' → q ∈ V ∧ q' ∈ V := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hd
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6, -⟩ := hd
  have v1 : p₁ ∉ V := fun h => h₁ (hV h)
  have v2 : p₂ ∉ V := fun h => h₂ (hV h)
  let P : Finset α := {p₁, p₁', p₂, p₂'} ∪ V
  let c₀ : α → Color := fun q => if q ∈ V then (1, true) else
    if q = p₁ ∨ q = p₁' then (0, true) else (0, false)
  have sub : ∀ (Y : Finset α) (γ : Color), (Y ∩ P).filter (fun q => c₀ q = γ) ⊆
      if γ = (1, true) then Y ∩ V else if γ = (0, true) then Y ∩ {p₁, p₁'} else
        if γ = (0, false) then Y ∩ {p₂, p₂'} else ∅ := by
    intro Y γ q hq
    simp only [Finset.mem_filter, Finset.mem_inter, P, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton, c₀] at hq
    obtain ⟨⟨h0, h1⟩, h2⟩ := hq
    split_ifs at h2 with h3 h4
    · subst h2; simp [h0, h3]
    · subst h2; simpa [h0] using h4
    · subst h2
      simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, ite_false, ite_true, zero_ne_one,
        false_and, Finset.mem_inter, h0, Finset.mem_insert, Finset.mem_singleton]
      tauto
  obtain ⟨c, h1, h2, h3⟩ := exists_quota_two A X P hX c₀ cnt₃ cnt₄ (by rw [hX8]; decide)
    (by rw [hX8, hA]; decide)
    (fun γ => by
      refine (Finset.card_le_card (sub X γ)).trans ?_
      unfold cnt₃
      split_ifs with g1 g2 g3
      · exact (Finset.card_le_card Finset.inter_subset_right).trans hV3.le
      · refine (Finset.card_le_card (t := {p₁'}) ?_).trans (by simp)
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with ⟨hq, rfl | rfl⟩
        · exact absurd hq h₁
        · rfl
      · refine (Finset.card_le_card (t := {p₂'}) ?_).trans (by simp)
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with ⟨hq, rfl | rfl⟩
        · exact absurd hq h₂
        · rfl
      · simp)
    (fun γ => by
      refine (Finset.card_le_card (sub _ γ)).trans ?_
      unfold cnt₄
      split_ifs with g1 g2 g3
      · have : (A \ X) ∩ V = ∅ := by
          ext q
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, h⟩, h'⟩
          exact h (hV h')
        simp [this]
      · exact (Finset.card_le_card Finset.inter_subset_right).trans
          (Finset.card_le_two.trans (by norm_num))
      · exact (Finset.card_le_card Finset.inter_subset_right).trans
          (Finset.card_le_two.trans (by norm_num))
      · simp)
  have hVc : ∀ q ∈ V, c q = (1, true) := fun q hq => by
    rw [h1 q (hX (hV hq)) (by simp [P, hq])]; simp [c₀, hq]
  refine ⟨c, fun γ => ?_, ?_, ?_, ?_⟩
  · rw [h3]; revert γ; decide
  · rw [h1 _ hp₁ (by simp [P]), h1 _ hp₁' (by simp [P])]; simp [c₀, v1, hV₁]
  · rw [h1 _ hp₂ (by simp [P]), h1 _ hp₂' (by simp [P])]
    simp [c₀, v2, hV₂, Ne.symm d2, Ne.symm d3, Ne.symm d4, Ne.symm d5]
  · intro q hq q' hq' hne heq
    by_cases hγ : c q = (1, true)
    · have hVe : V = X.filter (fun q => c q = (1, true)) := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp [hV hz, hVc z hz]
        · rw [h2, hV3]; decide
      rw [hVe]
      simp [hq, hq', hγ, ← heq]
    · exfalso
      have h4 := h2 (c q)
      have h5 : cnt₃ (c q) = 1 := by simp [cnt₃, hγ]
      rw [h5, Finset.card_eq_one] at h4
      obtain ⟨z, hz⟩ := h4
      have a1 : q ∈ ({z} : Finset α) := by rw [← hz]; simp [hq]
      have a2 : q' ∈ ({z} : Finset α) := by rw [← hz]; simp [hq', heq]
      rw [Finset.mem_singleton] at a1 a2
      exact hne (a1.trans a2.symm)

theorem exists_three {α : Type} [DecidableEq α] (B : Finset α) (f : α → Color) (hB : 5 ≤ B.card)
    (h : ∀ γ, (B.filter (fun q => f q = γ)).card ≤ 2) :
    ∃ V ⊆ B, V.card = 3 ∧ ∀ q ∈ V, ∀ q' ∈ V, f q = f q' → q = q' := by
  have h1 : B.card ≤ 2 * (B.image f).card :=
    Finset.card_le_mul_card_image B 2 (fun γ _ => h γ)
  obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (B.image f).card by omega)
  have h2 : ∀ γ : T, ∃ q ∈ B, f q = γ := fun γ => by simpa using hT γ.2
  choose g hg hg' using h2
  have ginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg', hab, hg'])
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hq
    exact hg γ
  · rw [Finset.card_image_of_injective _ ginj]; simp [hT3]
  · intro q hq q' hq' he
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨γ', -, rfl⟩ := Finset.mem_image.1 hq'
    rw [hg', hg'] at he
    rw [Subtype.ext he]

end Swarm
