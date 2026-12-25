/-! ### The planar graph: a path on `2s` vertices and two hubs -/

section Zigzag

variable {s : ℕ}

/-- Adjacency: the path `0, 1, …, 2s-1`; the hub `false` is joined to the even vertices and to
`2s-1`; the hub `true` is joined to the odd vertices and to `0`. -/
def zadj (s : ℕ) : Fin (2 * s) ⊕ Bool → Fin (2 * s) ⊕ Bool → Prop
  | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | Sum.inl i, Sum.inr false => i.val % 2 = 0 ∨ i.val + 1 = 2 * s
  | Sum.inl i, Sum.inr true => i.val % 2 = 1 ∨ i.val = 0
  | Sum.inr false, Sum.inl i => i.val % 2 = 0 ∨ i.val + 1 = 2 * s
  | Sum.inr true, Sum.inl i => i.val % 2 = 1 ∨ i.val = 0
  | Sum.inr _, Sum.inr _ => False

lemma zadj_symm : Symmetric (zadj s) := by
  rintro (i | (_ | _)) (j | (_ | _)) h <;> simp_all [zadj]
  tauto

lemma zadj_irrefl (x : Fin (2 * s) ⊕ Bool) : ¬ zadj s x x := by
  rcases x with i | b
  · simp [zadj]
  · simp [zadj]

open Classical in
/-- the zigzag graph -/
noncomputable def zig (s : ℕ) : Finset (Sym2 (Fin (2 * s) ⊕ Bool)) :=
  (cliqueFin Finset.univ).filter fun e => ∀ x y, e = s(x, y) → zadj s x y

lemma mem_zig {x y : Fin (2 * s) ⊕ Bool} : s(x, y) ∈ zig s ↔ zadj s x y := by
  simp only [zig, Finset.mem_filter, mem_cliqueFin, mem_clique]
  constructor
  · exact fun h => h.2 x y rfl
  · intro h
    refine ⟨⟨by rintro rfl; exact zadj_irrefl _ h, by simp, by simp⟩, fun u w h' => ?_⟩
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact h
    · rw [← h1, ← h2]; exact zadj_symm h

lemma zig_sub : (zig s : Set _) ⊆ cliqueEdges Finset.univ := by
  intro e he
  exact mem_cliqueFin.1 (Finset.mem_filter.1 he).1

open Classical in
/-- neighbours of a hub on the path -/
noncomputable def hubNb (s : ℕ) (b : Bool) : Finset (Fin (2 * s)) :=
  Finset.univ.filter fun i => zadj s (Sum.inl i) (Sum.inr b)

lemma mem_hubNb {b : Bool} {i : Fin (2 * s)} : i ∈ hubNb s b ↔ zadj s (Sum.inl i) (Sum.inr b) := by
  simp [hubNb]

lemma hubNb_card (hs : 1 ≤ s) (b : Bool) : (hubNb s b).card = s + 1 := by
  cases b
  · have : hubNb s false = insert (⟨2 * s - 1, by omega⟩ : Fin (2 * s))
        (Finset.univ.image fun k : Fin s => (⟨2 * k.val, by omega⟩ : Fin (2 * s))) := by
      ext i
      simp only [mem_hubNb, zadj, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨⟨i.val / 2, by omega⟩, by simp; omega⟩
        · left; omega
      · rintro (h | ⟨k, hk⟩)
        · right; omega
        · left; omega
    rw [this, Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ,
      Fintype.card_fin]
    · intro a b h
      simp only [Fin.mk.injEq] at h
      ext; omega
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, not_exists]
      intro k; omega
  · have : hubNb s true = insert (⟨0, by omega⟩ : Fin (2 * s))
        (Finset.univ.image fun k : Fin s => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * s))) := by
      ext i
      simp only [mem_hubNb, zadj, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨⟨i.val / 2, by omega⟩, by simp; omega⟩
        · left; omega
      · rintro (h | ⟨k, hk⟩)
        · right; omega
        · left; omega
    rw [this, Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ,
      Fintype.card_fin]
    · intro a b h
      simp only [Fin.mk.injEq] at h
      ext; omega
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, not_exists]
      intro k; omega

lemma nb_hub (hs : 1 ≤ s) (b : Bool) : (nb (zig s) (Sum.inr b)).card = s + 1 := by
  rw [← hubNb_card hs b, ← Finset.card_map Function.Embedding.inl]
  congr 1
  ext x
  rw [mem_nb, mem_zig, Finset.mem_map]
  constructor
  · intro h
    rcases x with i | b'
    · exact ⟨i, mem_hubNb.2 (zadj_symm h), rfl⟩
    · simp [zadj] at h
  · rintro ⟨i, hi, rfl⟩
    exact zadj_symm (mem_hubNb.1 hi)

lemma nb_path (hs : 2 ≤ s) (i : Fin (2 * s)) : (nb (zig s) (Sum.inl i)).card = 3 := by
  rw [Finset.card_eq_three]
  have hi := i.2
  by_cases h0 : i.val = 0
  · refine ⟨Sum.inl ⟨1, by omega⟩, Sum.inr false, Sum.inr true, by simp, by simp, by simp, ?_⟩
    ext x
    rw [mem_nb, mem_zig]
    rcases x with j | (_ | _) <;> simp [zadj, h0, Fin.ext_iff] <;> omega
  by_cases h1 : i.val + 1 = 2 * s
  · refine ⟨Sum.inl ⟨2 * s - 2, by omega⟩, Sum.inr false, Sum.inr true, by simp, by simp, by simp,
      ?_⟩
    ext x
    rw [mem_nb, mem_zig]
    rcases x with j | (_ | _) <;> simp [zadj, h1, Fin.ext_iff] <;> omega
  · refine ⟨Sum.inl ⟨i.val - 1, by omega⟩, Sum.inl ⟨i.val + 1, by omega⟩,
      Sum.inr (decide (i.val % 2 = 1)), by simp, by simp, by simp, ?_⟩
    ext x
    rw [mem_nb, mem_zig]
    rcases x with j | (_ | _) <;> simp [zadj, Fin.ext_iff] <;> omega

lemma zig_card (hs : 2 ≤ s) :
    (zig s).card + 3 = 2 * Fintype.card (Fin (2 * s) ⊕ Bool) := by
  have h := handshake (zig s) zig_sub
  rw [Fintype.sum_sum_type] at h
  simp only [nb_path hs, nb_hub (by omega : 1 ≤ s)] at h
  simp at h ⊢
  omega

/-- number of path edges inside `P` -/
def pe (P : Finset (Fin (2 * s))) : Finset (Fin (2 * s)) :=
  P.filter fun i => ∃ j ∈ P, j.val = i.val + 1

lemma pe_sub_erase {P : Finset (Fin (2 * s))} (hP : P.Nonempty) :
    pe P ⊆ P.erase (P.max' hP) := by
  intro i hi
  obtain ⟨h1, j, hj, hij⟩ := Finset.mem_filter.1 hi
  refine Finset.mem_erase.2 ⟨?_, h1⟩
  intro h
  have h2 := P.le_max' j hj
  rw [← h, Fin.le_def] at h2
  omega

lemma pe_card {P : Finset (Fin (2 * s))} (hP : P.Nonempty) : (pe P).card + 1 ≤ P.card := by
  have h1 := Finset.card_le_card (pe_sub_erase hP)
  have h2 := Finset.card_erase_add_one (P.max'_mem hP)
  omega

/-- if both ends are present but not everything, there are at least two runs -/
lemma pe_card_ends {P : Finset (Fin (2 * s))} (hP : P ≠ Finset.univ) {a b : Fin (2 * s)}
    (ha : a ∈ P) (hb : b ∈ P) (ha0 : a.val = 0) (hb1 : b.val + 1 = 2 * s) :
    (pe P).card + 2 ≤ P.card := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
    by_contra h; push Not at h; exact hP (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨i, hi, hij, hi'⟩ : ∃ i ∈ P, i.val < j.val ∧ ∀ k ∈ P, k.val ≠ i.val + 1 := by
    by_contra hcon
    push Not at hcon
    have : ∀ n : ℕ, n ≤ j.val → ∃ k ∈ P, k.val = n := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨a, ha, ha0⟩
      | succ n ih =>
        intro hn
        obtain ⟨k, hk, hkn⟩ := ih (by omega)
        obtain ⟨k', hk', h⟩ := hcon k hk (by omega)
        exact ⟨k', hk', by omega⟩
    obtain ⟨k, hk, hkj⟩ := this j.val le_rfl
    exact hj (Fin.ext hkj ▸ hk)
  have hjb : j ≠ b := by rintro rfl; exact hj hb
  have hjb' : j.val ≠ b.val := fun h => hjb (Fin.ext h)
  have hj2 := j.2
  have hib : i ≠ b := by rintro rfl; omega
  have hsub : pe P ⊆ (P.erase b).erase i := by
    intro k hk
    obtain ⟨h1, l, hl, hkl⟩ := Finset.mem_filter.1 hk
    have hl2 := l.2
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, h1⟩⟩
    · rintro rfl; exact hi' l hl hkl
    · rintro rfl; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one hb
  have h3 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hib, hi⟩)
  omega

lemma one_hub {P : Finset (Fin (2 * s))} (h3 : 3 ≤ P.card) (b : Bool) :
    (pe P).card + (P ∩ hubNb s b).card + 2 ≤ 2 * P.card := by
  have hne : P.Nonempty := Finset.card_pos.1 (by omega)
  have h1 := pe_card hne
  by_cases hsub : P ⊆ hubNb s b
  · have h2 : (pe P).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨hi1, i', hi', hii'⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj1, j', hj', hjj'⟩ := Finset.mem_filter.1 hj
      have a1 := mem_hubNb.1 (hsub hi1)
      have a2 := mem_hubNb.1 (hsub hi')
      have a3 := mem_hubNb.1 (hsub hj1)
      have a4 := mem_hubNb.1 (hsub hj')
      have := i'.2
      have := j'.2
      ext
      cases b <;> simp only [zadj] at a1 a2 a3 a4 <;> omega
    have h4 := Finset.card_le_card (Finset.inter_subset_left : P ∩ hubNb s b ⊆ P)
    omega
  · have h4 : (P ∩ hubNb s b).card < P.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.inter_subset_left, fun h => hsub fun x hx => ?_⟩
      exact (Finset.mem_inter.1 (h hx)).2
    omega

open Classical in
lemma two_hubs {P : Finset (Fin (2 * s))} (hs : 1 ≤ s) (hP : P ≠ Finset.univ) :
    (pe P).card + (P ∩ hubNb s false).card + (P ∩ hubNb s true).card ≤ 2 * P.card := by
  by_cases hne : P.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp [pe]
  let a : Fin (2 * s) := ⟨0, by omega⟩
  let b : Fin (2 * s) := ⟨2 * s - 1, by omega⟩
  have h1 : (P ∩ hubNb s false).card + (P ∩ hubNb s true).card ≤ P.card + (P ∩ {a, b}).card := by
    rw [← Finset.card_union_add_card_inter]
    apply add_le_add
    · apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx; tauto
    · apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_inter, mem_hubNb, zadj] at hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
      refine ⟨hx.1.1, ?_⟩
      omega
  have h2 := pe_card hne
  by_cases hab : a ∈ P ∧ b ∈ P
  · have h3 := pe_card_ends hP hab.1 hab.2 rfl (by simp only [b]; omega)
    have h4 : (P ∩ {a, b}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  · have h4 : (P ∩ {a, b}).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
      obtain ⟨hx, rfl | rfl⟩ := hx <;> obtain ⟨hy, rfl | rfl⟩ := hy <;> tauto
    omega

lemma zig_strong (hs : 1 ≤ s) : Strong (zig s) := by
  classical
  intro Y hY hYu
  let P : Finset (Fin (2 * s)) := Finset.univ.filter fun i => Sum.inl i ∈ Y
  have hmemP : ∀ i, i ∈ P ↔ Sum.inl i ∈ Y := fun i => by simp [P]
  let W : Finset Bool := Finset.univ.filter fun b => Sum.inr b ∈ Y
  have hYc : Y.card = P.card + W.card := by
    have : Y = P.map Function.Embedding.inl ∪ W.map Function.Embedding.inr := by
      ext x
      rcases x with i | b <;> simp [P, W]
    rw [this, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]
    rintro (i | b) <;> simp
  -- bound the number of induced edges
  have hsub : zig s ∩ cliqueFin Y ⊆
      ((pe P).image fun i => s((Sum.inl i : Fin (2 * s) ⊕ Bool),
        Sum.inl (if h : i.val + 1 < 2 * s then ⟨i.val + 1, h⟩ else i))) ∪
      W.biUnion fun b => (P ∩ hubNb s b).image fun i => s((Sum.inl i : Fin (2 * s) ⊕ Bool),
        Sum.inr b) := by
    rintro ⟨x, y⟩ he
    change s(x, y) ∈ _ at he
    change s(x, y) ∈ _
    rw [Finset.mem_inter, mem_zig, mem_cliqueFin, mem_clique] at he
    obtain ⟨hadj, -, hx, hy⟩ := he
    have hub : ∀ (i : Fin (2 * s)) (b : Bool), Sum.inl i ∈ Y → Sum.inr b ∈ Y →
        zadj s (Sum.inl i) (Sum.inr b) → s((Sum.inl i : Fin (2 * s) ⊕ Bool), Sum.inr b) ∈
        W.biUnion fun b => (P ∩ hubNb s b).image fun i => s((Sum.inl i : Fin (2 * s) ⊕ Bool),
          Sum.inr b) := by
      intro i b hi hb h
      exact Finset.mem_biUnion.2 ⟨b, by simp [W, hb], Finset.mem_image.2
        ⟨i, Finset.mem_inter.2 ⟨(hmemP i).2 hi, mem_hubNb.2 h⟩, rfl⟩⟩
    have path : ∀ i j : Fin (2 * s), Sum.inl i ∈ Y → Sum.inl j ∈ Y → i.val + 1 = j.val →
        s((Sum.inl i : Fin (2 * s) ⊕ Bool), Sum.inl j) ∈
        ((pe P).image fun i => s((Sum.inl i : Fin (2 * s) ⊕ Bool),
          Sum.inl (if h : i.val + 1 < 2 * s then ⟨i.val + 1, h⟩ else i))) := by
      intro i j hi hj hij
      refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨(hmemP i).2 hi, j, (hmemP j).2 hj,
        hij.symm⟩, ?_⟩
      have h : i.val + 1 < 2 * s := by have := j.2; omega
      have h2 : (⟨i.val + 1, h⟩ : Fin (2 * s)) = j := Fin.ext hij
      simp only [h, dite_true, h2]
    rcases x with i | b <;> rcases y with j | b'
    · refine Finset.mem_union_left _ ?_
      rcases hadj with h | h
      · exact path i j hx hy h
      · rw [Sym2.eq_swap]; exact path j i hy hx h
    · exact Finset.mem_union_right _ (hub i b' hx hy hadj)
    · rw [Sym2.eq_swap]; exact Finset.mem_union_right _ (hub j b hy hx (zadj_symm hadj))
    · simp [zadj] at hadj
  have hle : ind (zig s) Y ≤ (pe P).card + ∑ b ∈ W, (P ∩ hubNb s b).card := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun b _ => Finset.card_image_le
  have hW : W = ∅ ∨ (∃ b, W = {b}) ∨ W = Finset.univ := by
    revert W; intro W _ _ _; revert W; decide
  rcases hW with h | ⟨b, h⟩ | h
  · rw [h] at hle hYc
    simp at hle hYc
    have := pe_card (P := P) (Finset.card_pos.1 (by omega))
    omega
  · rw [h] at hle hYc
    simp at hle hYc
    have := one_hub (P := P) (by omega) b
    omega
  · rw [h] at hle hYc
    simp at hle hYc
    have hPu : P ≠ Finset.univ := by
      intro hP
      apply hYu
      rw [Finset.eq_univ_iff_forall]
      rintro (i | b)
      · exact (hmemP i).1 (by rw [hP]; simp)
      · have : b ∈ W := by rw [h]; simp
        simpa [W] using this
    have := two_hubs hs hPu
    omega

end Zigzag

