
lemma len_base (n : ℕ → ℕ) (c p q : ℕ) (h : ∀ r, p ≤ r → r < q → c ≤ n r + n (r + 2)) :
    c * (q - p) ≤ 2 * ∑ i ∈ Ico p (q + 2), n i := by
  have h1 : c * (q - p) ≤ ∑ r ∈ Ico p q, (n r + n (r + 2)) := by
    have := Finset.card_nsmul_le_sum (Ico p q) (fun r => n r + n (r + 2)) c
      (fun r hr => by rw [mem_Ico] at hr; exact h r hr.1 hr.2)
    simpa [mul_comm] using this
  have h2 : ∑ r ∈ Ico p q, n r ≤ ∑ i ∈ Ico p (q + 2), n i :=
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
  have h3 : ∑ r ∈ Ico p q, n (r + 2) ≤ ∑ i ∈ Ico p (q + 2), n i := by
    rw [Finset.sum_Ico_add' n p q 2]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
  rw [Finset.sum_add_distrib] at h1
  omega

lemma sum_split (n : ℕ → ℕ) (p q s : ℕ) (h1 : p ≤ q) (h2 : q ≤ s) :
    ∑ i ∈ Ico p q, n i + ∑ i ∈ Ico q s, n i = ∑ i ∈ Ico p s, n i :=
  Finset.sum_Ico_consecutive n h1 h2

lemma len_arith (δ : ℕ) (hδ : 3 ≤ δ) (m1 m2 m a x y L : ℕ) (hx : (δ + 1) * x ≤ 2 * m1)
    (hy : δ * y ≤ 2 * m2) (hm : m1 + m2 ≤ m) (ha : m2 ≤ a) (hL : L ≤ x + y + 3) :
    3 * (δ + 1) * L ≤ 6 * m + 2 * min a m + 9 * (δ + 1) := by
  have h1 : 3 * (δ + 1) * y ≤ 4 * (δ * y) := by nlinarith
  have h2 : 3 * (δ + 1) * L ≤ 3 * (δ + 1) * (x + y + 3) := Nat.mul_le_mul_left _ hL
  have h3 : m2 ≤ min a m := le_min ha (by omega)
  nlinarith

lemma len_late (δ : ℕ) (hδ : 3 ≤ δ) (n : ℕ → ℕ) (lo hi a m : ℕ)
    (h1 : ∀ r, lo ≤ r → r < hi → δ ≤ n r + n (r + 2))
    (h2 : ∀ r, lo ≤ r → r < hi → n r + n (r + 2) = δ → ∑ i ∈ Ico (r + 2) (hi + 1), n i ≤ a)
    (hm : ∑ i ∈ Ico lo (hi + 2), n i ≤ m) :
    3 * (δ + 1) * (hi - lo) ≤ 6 * m + 2 * min a m + 9 * (δ + 1) := by
  by_cases hT : ∃ r, lo ≤ r ∧ r < hi ∧ n r + n (r + 2) = δ
  · have hs := Nat.find_spec hT
    have hmin := fun k => @Nat.find_min _ _ hT k
    set r1 := Nat.find hT
    have b1 := len_base n (δ + 1) lo r1 (fun r hr hr' => by
      have := h1 r hr (by omega)
      have h3 := hmin r hr'
      by_contra hc
      exact h3 ⟨hr, by omega, by omega⟩)
    have b2 := len_base n δ (r1 + 2) (hi - 1) (fun r hr hr' => h1 r (by omega) (by omega))
    have b3 := h2 r1 hs.1 hs.2.1 hs.2.2
    have e : hi - 1 + 2 = hi + 1 := by omega
    rw [e] at b2
    have b4 := sum_split n lo (r1 + 2) (hi + 1) (by omega) (by omega)
    have b5 : ∑ i ∈ Ico lo (hi + 1), n i ≤ ∑ i ∈ Ico lo (hi + 2), n i :=
      Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
    exact len_arith δ hδ _ _ m a _ _ _ b1 b2 (by omega) b3 (by omega)
  · have b1 := len_base n (δ + 1) lo hi (fun r hr hr' => by
      have := h1 r hr hr'
      by_contra hc
      exact hT ⟨r, hr, hr', by omega⟩)
    exact len_arith δ hδ _ 0 m a _ 0 _ b1 (by simp) (by omega) (by omega) (by omega)

lemma len_early (δ : ℕ) (hδ : 3 ≤ δ) (n : ℕ → ℕ) (hi a m : ℕ)
    (h1 : ∀ r, r < hi → δ ≤ n r + n (r + 2))
    (h2 : ∀ r, r < hi → n r + n (r + 2) = δ → ∑ i ∈ Ico 0 (r + 1), n i ≤ a)
    (hm : ∑ i ∈ Ico 0 (hi + 2), n i ≤ m) :
    3 * (δ + 1) * hi ≤ 6 * m + 2 * min a m + 9 * (δ + 1) := by
  by_cases hT : ∃ r, r < hi ∧ n r + n (r + 2) = δ
  · obtain ⟨r0, hr0⟩ := hT
    let P := fun r => r < hi ∧ n r + n (r + 2) = δ
    have hs : P (Nat.findGreatest P hi) := Nat.findGreatest_spec (P := P) (le_of_lt hr0.1) hr0
    have hmax : ∀ k, Nat.findGreatest P hi < k → k ≤ hi → ¬ P k :=
      fun k h h' => Nat.findGreatest_is_greatest h h'
    set r1 := Nat.findGreatest P hi
    have b1 := len_base n (δ + 1) (r1 + 1) hi (fun r hr hr' => by
      have := h1 r (by omega)
      have h3 := hmax r (by omega) (by omega)
      by_contra hc
      exact h3 ⟨hr', by omega⟩)
    have hs1 : r1 < hi := hs.1
    have b2 := len_base n δ 0 (r1 - 1) (fun r hr hr' => h1 r (by omega))
    have b3 := h2 r1 hs.1 hs.2
    have b6 : ∑ i ∈ Ico 0 (r1 - 1 + 2), n i ≤ ∑ i ∈ Ico 0 (r1 + 1), n i ∨ r1 = 0 := by
      by_cases h0 : r1 = 0
      · right; exact h0
      · left; rw [show r1 - 1 + 2 = r1 + 1 by omega]
    have b4 := sum_split n 0 (r1 + 1) (hi + 2) (by omega) (by omega)
    have b7 : δ * (r1 - 1) ≤ 2 * ∑ i ∈ Ico 0 (r1 + 1), n i := by
      rcases b6 with h | h
      · simp only [Nat.sub_zero] at b2; omega
      · rw [h]; simp
    exact len_arith δ hδ _ _ m a _ _ _ b1 b7 (by omega) b3 (by omega)
  · have b1 := len_base n (δ + 1) 0 hi (fun r hr hr' => by
      have := h1 r hr'
      by_contra hc
      exact hT ⟨r, hr', by omega⟩)
    exact len_arith δ hδ _ 0 m a _ 0 _ b1 (by simp) (by omega) (by omega) (by omega)

lemma sum_lv (Y : Finset V) (l : V → ℕ) (p q : ℕ) :
    ∑ i ∈ Ico p q, (lv Y l i).card = (Y.filter fun y => p ≤ l y ∧ l y < q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := l) (t := Ico p q)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mem_Ico] at hi
    congr 1
    ext x
    simp only [lv, mem_filter]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨⟨a, hi⟩, rfl⟩
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  · intro x hx
    simp only [coe_filter, Set.mem_setOf_eq] at hx
    simp only [coe_Ico, Set.mem_Ico]
    exact hx.2

/-- abstract properties of the distance function -/
structure IsDist (G : V → V → Prop) (d : V → V → ℕ) (c : V → Prop) : Prop where
  self : ∀ w, d w w = 0
  zero : ∀ w x, d w x = 0 → w = x
  step : ∀ w u v, G u v → d w v ≤ d w u + 1
  stepL : ∀ x y s, G x y → d x s ≤ d y s + 1
  pred : ∀ w v r, d w v = r + 1 → ∃ u, G u v ∧ d w u = r
  par : ∀ w x, (Even (d w x) ↔ (c w ↔ c x))
  col : ∀ x y, G x y → (c x ↔ ¬ c y)

/-- distance to the set `S` -/
noncomputable def dS (d : V → V → ℕ) (S : Finset V) (x : V) : ℕ := sInf {k | ∃ s ∈ S, d x s = k}

lemma dS_mem (d : V → V → ℕ) {S : Finset V} (hS : S.Nonempty) (x : V) :
    ∃ s ∈ S, d x s = dS d S x := by
  obtain ⟨s, hs⟩ := hS
  exact Nat.sInf_mem (s := {k | ∃ s ∈ S, d x s = k}) ⟨d x s, s, hs, rfl⟩

lemma dS_le (d : V → V → ℕ) {S : Finset V} {s : V} (hs : s ∈ S) (x : V) : dS d S x ≤ d x s :=
  Nat.sInf_le ⟨s, hs, rfl⟩

/-- a tight cut in one of the two directions -/
def Cut (G : V → V → Prop) (X Y : Finset V) : Prop := Tight G X Y ∨ Tight G Y X

/-- every tight cut with one side inside `Y` and `Yᶜ` in the other side has small first side -/
def Hs (G : V → V → Prop) (Y : Finset V) (a : ℕ) : Prop :=
  ∀ X' Y' : Finset V, Cut G X' Y' → Y' ⊆ Y → Yᶜ ⊆ X' → Y'.card ≤ a

lemma Cut.symm {G : V → V → Prop} {X Y : Finset V} (h : Cut G X Y) : Cut G Y X := Or.symm h

lemma Cut.neS {G : V → V → Prop} {X Y : Finset V} (h : Cut G X Y) : (sep X Y).Nonempty := by
  rcases h with h | h
  · exact h.neS
  · rw [sep_comm]; exact h.neS

lemma Cut.no {G : V → V → Prop} {X Y : Finset V} (h : Cut G X Y) :
    ∀ x ∈ X, ∀ y ∈ Y, ¬ G x y ∧ ¬ G y x := by
  intro x hx y hy
  rcases h with h | h
  · exact ⟨h.noXY x hx y hy, h.noYX x hx y hy⟩
  · exact ⟨h.noYX y hy x hx, h.noXY y hy x hx⟩

lemma Cut.disj {G : V → V → Prop} {X Y : Finset V} (h : Cut G X Y) : Disjoint X Y := by
  rcases h with h | h
  · exact h.disj
  · exact h.disj.symm

lemma par_level {G : V → V → Prop} {d : V → V → ℕ} {c : V → Prop} (hd : IsDist G d c)
    {w x y : V} (h : d w x = d w y) : ¬ G x y := by
  intro hg
  have h1 := hd.par w x
  have h2 := hd.par w y
  have h3 := hd.col x y hg
  rw [h] at h1
  tauto

variable {G : V → V → Prop} {δ : ℕ} {d : V → V → ℕ} {c : V → Prop}

/-- levels inside `Y` after the last entrance into `Y` -/
lemma late (hG : Good G δ) (hδ : 3 ≤ δ) (hd : IsDist G d c) {Y : Finset V} {a b : ℕ}
    (hY : Hs G Y a) (hne : Yᶜ.Nonempty) (w z : V) (hz : z ∈ Y)
    (hb : ∀ x y, G x y → y ∈ Y → x ∉ Y → d w y ≤ b) :
    3 * (δ + 1) * (d w z) ≤ 3 * (δ + 1) * b
      + 6 * (Y.filter fun y => b ≤ d w y).card
      + 2 * min a (Y.filter fun y => b ≤ d w y).card + 12 * (δ + 1) := by
  obtain ⟨o, ho⟩ := hne
  rw [mem_compl] at ho
  have L : ∀ r, b ≤ r → r < d w z - 1 → _ := fun r hr hr' =>
    level hG Y (d w) r
      (fun x y hg hy hl => by
        by_cases hx : x ∈ Y
        · have := hd.step w x y hg
          rcases Nat.lt_or_ge (d w x) (r + 1) with h | h
          · right; exact ⟨hx, by omega, by omega⟩
          · left; exact ⟨hx, h⟩
        · have := hb x y hg hy hx
          omega)
      (fun x _ y _ hg hl => by have := hd.step w x y hg; omega)
      (fun x _ y _ h1 h2 => par_level hd (h1.trans h2.symm))
      ⟨z, hz, by omega⟩ ⟨o, fun h => ho h.1⟩
  have := len_late δ hδ (fun i => (lv Y (d w) i).card) b (d w z - 1) a
    (Y.filter fun y => b ≤ d w y).card (fun r h h' => (L r h h').1)
    (fun r h h' he => by
      have ht := (L r h h').2 he
      have h3 := hY _ _ (Or.inl ht) (Finset.filter_subset _ _) (by
        intro x hx
        rw [mem_compl] at hx ⊢
        exact fun h => hx (Finset.mem_filter.1 h).1)
      rw [sum_lv]
      refine le_trans (Finset.card_le_card ?_) h3
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩)
    (by
      rw [sum_lv]
      apply Finset.card_le_card
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩)
  have h5 : d w z ≤ b + (d w z - 1 - b) + 1 := by omega
  have h6 := Nat.mul_le_mul_left (3 * (δ + 1)) h5
  nlinarith

/-- levels of `Y` before the entrance set of `S` is reached, for a tight cut directed `Y → X` -/
lemma mid (hG : Good G δ) (hd : IsDist G d c) {X Y : Finset V} (hT : Tight G Y X) (w : V)
    (r p : ℕ) (hr : dS d (sep Y X) w + 1 ≤ r) (hrp : r + 2 ≤ p)
    (hp : ∀ y ∈ Y, ∀ s ∈ sep Y X, G y s → p ≤ d w y) :
    δ + 1 ≤ (lv Y (d w) r).card + (lv Y (d w) (r + 2)).card := by
  set S := sep Y X with hS
  set P := lv Y (d w) r with hP
  set F := lv Y (d w) (r + 1) with hF
  set Q := lv Y (d w) (r + 2) with hQ
  set W := Y.filter (fun y => d w y < r + 1) with hW
  set T := Y.filter (fun y => r + 2 ≤ d w y) with hTt
  have mW : ∀ x, x ∈ W ↔ x ∈ Y ∧ d w x < r + 1 := by intro x; simp [hW]
  have mT : ∀ x, x ∈ T ↔ x ∈ Y ∧ r + 2 ≤ d w x := by intro x; simp [hTt]
  have mF : ∀ x, x ∈ F ↔ x ∈ Y ∧ d w x = r + 1 := by intro x; simp [hF, lv]
  have mP : ∀ x, x ∈ P ↔ x ∈ Y ∧ d w x = r := by intro x; simp [hP, lv]
  have mQ : ∀ x, x ∈ Q ↔ x ∈ Y ∧ d w x = r + 2 := by intro x; simp [hQ, lv]
  have dFT : Disjoint F T := by
    rw [Finset.disjoint_left]; intro x h h'; rw [mF] at h; rw [mT] at h'; omega
  have dWU : Disjoint W (F ∪ T) := by
    rw [Finset.disjoint_left]; intro x h h'
    rw [mW] at h; rw [mem_union, mF, mT] at h'; omega
  have hYu : Y = W ∪ (F ∪ T) := by
    ext x; rw [mem_union, mem_union, mW, mF, mT]
    constructor
    · intro h
      rcases Nat.lt_trichotomy (d w x) (r + 1) with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    · tauto
  have dSX : Disjoint S X := by
    rw [Finset.disjoint_left]; intro x h h'; exact (mem_sep.1 h).2 h'
  have hYc : Yᶜ = S ∪ X := by
    ext x; rw [mem_compl, mem_union, hS, mem_sep]
    have := fun h => Finset.disjoint_left.1 hT.disj (a := x) h
    tauto
  have hUc : (F ∪ T)ᶜ = W ∪ (S ∪ X) := by
    ext x
    rw [mem_compl, mem_union (s := W), ← hYc, mem_compl]
    have h1 : x ∈ Y ↔ x ∈ W ∨ x ∈ F ∪ T := by conv_lhs => rw [hYu, mem_union]
    have h2 := fun h => Finset.disjoint_left.1 dWU (a := x) h
    tauto
  have dWSX : Disjoint W (S ∪ X) := by
    rw [← hYc, Finset.disjoint_left]; intro x h h'
    exact (mem_compl.1 h') ((mW x).1 h).1
  -- balance of Y
  have b1 := hG.balance Y
  rw [hYc, ar_union_right _ _ _ _ dSX, ar_union_left _ _ _ _ dSX,
    ar_eq_zero G Y X hT.noXY, ar_eq_zero G X Y (fun x hx y hy => hT.noYX y hy x hx)] at b1
  -- balance of U
  have b2 := hG.balance (F ∪ T)
  rw [hUc, ar_union_left G W _ _ dWSX, ar_union_left G S X _ dSX,
    ar_union_left G F T _ dFT] at b2
  have z1 : ar G X (F ∪ T) = 0 := ar_eq_zero _ _ _ fun x hx y hy =>
    hT.noYX y (by rw [hYu]; exact mem_union_right _ hy) x hx
  have s1 : ar G Y S = ar G W S + (ar G F S + ar G T S) := by
    conv_lhs => rw [hYu]
    rw [ar_union_left _ _ _ _ dWU, ar_union_left _ _ _ _ dFT]
  have z2 : ar G W S = 0 := ar_eq_zero _ _ _ fun x hx y hy hg => by
    rw [mW] at hx; have := hp x hx.1 y hy hg; omega
  have z3 : ar G F S = 0 := ar_eq_zero _ _ _ fun x hx y hy hg => by
    rw [mF] at hx; have := hp x hx.1 y hy hg; omega
  have s2 : ar G S Y = ar G S W + ar G S (F ∪ T) := by
    conv_lhs => rw [hYu]
    rw [ar_union_right _ _ _ _ dWU]
  have s3 : ar G T (W ∪ (S ∪ X)) = ar G T W + (ar G T S + ar G T X) := by
    rw [ar_union_right _ _ _ _ dWSX, ar_union_right _ _ _ _ dSX]
  have p1 : 1 ≤ ar G S W := by
    obtain ⟨s, hs, hs'⟩ := dS_mem d (S := S) hT.neS w
    obtain ⟨y, hy, hg⟩ := hT.outX s hs
    refine ar_pos G S W hs ((mW y).2 ⟨hy, ?_⟩) hg
    have := hd.step w s y hg
    omega
  have l1 : ar G W (F ∪ T) ≤ P.card * F.card := by
    apply ar_le
    intro x hx y hy hg
    have h1 := hd.step w x y hg
    rw [mW] at hx
    rw [mem_union, mF, mT] at hy
    rw [mP, mF]
    rcases hy with hy | hy
    · exact ⟨⟨hx.1, by omega⟩, hy⟩
    · omega
  have l2 : ar G F T ≤ F.card * Q.card := by
    apply ar_le
    intro x hx y hy hg
    have h1 := hd.step w x y hg
    refine ⟨hx, ?_⟩
    rw [mF] at hx; rw [mT] at hy; rw [mQ]
    exact ⟨hy.1, by omega⟩
  have z4 : ar G F F = 0 := ar_eq_zero _ _ _ fun x hx y hy => by
    rw [mF] at hx hy; exact par_level hd (hx.2.trans hy.2.symm)
  have e1 : ar G F univ = ar G F F + ar G F T + ar G F (W ∪ (S ∪ X)) := by
    rw [← hUc, ← ar_union_right _ _ _ _ dFT, ← ar_union_right _ _ _ _ disjoint_compl_right,
      Finset.union_compl]
  have e6 := hG.deg_sum F
  have key : δ * F.card + 1 ≤ (P.card + Q.card) * F.card := by nlinarith
  by_contra hc
  have : P.card + Q.card ≤ δ := by omega
  have := Nat.mul_le_mul_right F.card this
  omega

/-- crossing a tight cut -/
lemma cross (hG : Good G δ) (hδ : 3 ≤ δ) (hd : IsDist G d c) {X Y : Finset V} {a : ℕ}
    (hC : Cut G X Y) (hY : Hs G Y a) (w z : V) (hz : z ∈ Y) :
    3 * (δ + 1) * d w z ≤ 3 * (δ + 1) * dS d (sep X Y) w + 6 * Y.card + 2 * a
      + 30 * (δ + 1) := by
  obtain ⟨s0, hs0, hs0'⟩ := dS_mem d hC.neS w
  have hne : Yᶜ.Nonempty := ⟨s0, mem_compl.2 (mem_sep.1 hs0).2⟩
  have hxS : ∀ x y, G x y → y ∈ Y → x ∉ Y → x ∈ sep X Y := by
    intro x y hg hy hx
    rw [mem_sep]
    exact ⟨fun h => (hC.no x h y hy).1 hg, hx⟩
  rcases hC with hT | hT
  · have := late hG hδ hd hY hne w z hz (b := dS d (sep X Y) w + 1) (by
      intro x y hg hy hx
      have h1 := hT.cY y hy x (hxS x y hg hy hx) s0 hs0 hg
      have := hd.step w s0 y h1
      omega)
    have h2 : (Y.filter fun y => dS d (sep X Y) w + 1 ≤ d w y).card ≤ Y.card :=
      Finset.card_filter_le _ _
    have h3 := min_le_left a (Y.filter fun y => dS d (sep X Y) w + 1 ≤ d w y).card
    nlinarith
  · have hsc := sep_comm X Y
    rw [hsc] at hs0 hs0' hxS ⊢
    have hex : ∃ k, ∃ y ∈ Y, ∃ s ∈ sep Y X, G y s ∧ d w y = k := by
      obtain ⟨y, hy, hg⟩ := hT.inX s0 hs0
      exact ⟨_, y, hy, s0, hs0, hg, rfl⟩
    obtain ⟨y0, hy0, s1, hs1, hg0, hp0⟩ := Nat.find_spec hex
    have hmin : ∀ y ∈ Y, ∀ s ∈ sep Y X, G y s → Nat.find hex ≤ d w y := fun y hy s hs hg =>
      Nat.find_min' hex ⟨y, hy, s, hs, hg, rfl⟩
    set p := Nat.find hex
    set h := dS d (sep Y X) w
    have h1 := late hG hδ hd hY hne w z hz (b := p + 2) (by
      intro x y hg hy hx
      have h1 := hT.cX y0 hy0 s1 hs1 x (hxS x y hg hy hx) hg0
      have h2 := hd.step w y0 x h1
      have h3 := hd.step w x y hg
      omega)
    have h2 := len_base (fun i => (lv Y (d w) i).card) (δ + 1) (h + 1) (p - 1) (fun r hr hr' =>
      mid hG hd hT w r p hr (by omega) hmin)
    rw [sum_lv] at h2
    have h3 : (Y.filter fun y => h + 1 ≤ d w y ∧ d w y < p - 1 + 2).card
        + (Y.filter fun y => p + 2 ≤ d w y).card ≤ Y.card := by
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro x hx
        rw [mem_union, mem_filter, mem_filter] at hx
        tauto
      · rw [Finset.disjoint_left]; intro x hx hx'
        rw [mem_filter] at hx hx'
        omega
    have h4 := min_le_left a (Y.filter fun y => p + 2 ≤ d w y).card
    have h5 : p ≤ h + (p - 1 - (h + 1)) + 2 := by omega
    have h6 := Nat.mul_le_mul_left (3 * (δ + 1)) h5
    nlinarith

/-- staying on one side of a tight cut -/
lemma stay (hG : Good G δ) (hδ : 3 ≤ δ) (hd : IsDist G d c) {X Y : Finset V} {a : ℕ}
    (hC : Cut G X Y) (hY : Hs G Y a) (w z : V) (hw : w ∈ Y) (hz : z ∈ Y) :
    3 * (δ + 1) * d w z ≤ 6 * Y.card + 2 * min (2 * a) Y.card + 40 * (δ + 1) := by
  obtain ⟨s0, hs0, hs0'⟩ := dS_mem d hC.neS w
  have hle : ∀ s ∈ sep X Y, dS d (sep X Y) w ≤ d w s := fun s hs => dS_le d hs w
  set ρ := dS d (sep X Y) w with hρ
  have hne : Yᶜ.Nonempty := ⟨s0, mem_compl.2 (mem_sep.1 hs0).2⟩
  have hin : ∀ k x, d w x = k → k < ρ → x ∈ Y := by
    intro k
    induction k with
    | zero => intro x hx _; exact hd.zero w x hx ▸ hw
    | succ k ih =>
      intro x hx hk
      obtain ⟨u, hg, hu⟩ := hd.pred w x k hx
      have huY := ih u hu (by omega)
      by_contra hc
      have hxX : x ∉ X := fun h => (hC.no x h u huY).2 hg
      have := hle x (mem_sep.2 ⟨hxX, hc⟩)
      omega
  have hρ0 : 0 < ρ := by
    by_contra h
    have := hd.zero w s0 (by omega)
    exact (mem_sep.1 hs0).2 (this ▸ hw)
  have hbd : ∀ x y, G x y → y ∈ Y → x ∉ Y → d w y ≤ ρ + 1 := by
    intro x y hg hy hx
    have hxS : x ∈ sep X Y := mem_sep.2 ⟨fun h => (hC.no x h y hy).1 hg, hx⟩
    rcases hC with hT | hT
    · have h1 := hT.cY y hy x hxS s0 hs0 hg
      have := hd.step w s0 y h1
      omega
    · obtain ⟨u, hg', hu⟩ := hd.pred w s0 (ρ - 1) (by omega)
      have huY := hin _ u hu (by omega)
      rw [sep_comm] at hxS hs0
      have h1 := hT.cX u huY s0 hs0 x hxS hg'
      have h2 := hd.step w u x h1
      have h3 := hd.step w x y hg
      omega
  have h1 := late hG hδ hd hY hne w z hz hbd
  have L : ∀ r, r < ρ - 2 → _ := fun r hr =>
    level hG univ (d w) r
      (fun x y hg _ hl => by
        have := hd.step w x y hg
        rcases Nat.lt_or_ge (d w x) (r + 1) with h | h
        · right; exact ⟨mem_univ _, by omega, by omega⟩
        · left; exact ⟨mem_univ _, h⟩)
      (fun x _ y _ hg hl => by have := hd.step w x y hg; omega)
      (fun x _ y _ h1 h2 => par_level hd (h1.trans h2.symm))
      ⟨s0, mem_univ _, by omega⟩ ⟨w, fun h => by have := hd.self w; omega⟩
  have hsub : (univ.filter fun y => 0 ≤ d w y ∧ d w y < ρ) ⊆ Y := by
    intro x hx
    rw [mem_filter] at hx
    exact hin _ x rfl hx.2.2
  have h2 := len_early δ hδ (fun i => (lv univ (d w) i).card) (ρ - 2) a
    ((univ.filter fun y => 0 ≤ d w y ∧ d w y < ρ).card + if ρ < 2 then Y.card else 0)
    (fun r h => (L r h).1)
    (fun r h he => by
      have ht := (L r h).2 he
      have h3 := hY _ _ (Or.inr ht) (by
          intro x hx
          rw [mem_compl, mem_filter] at hx
          refine hin _ x rfl ?_
          by_contra hc
          exact hx ⟨mem_univ _, by omega⟩) (by
        intro x hx
        rw [mem_compl] at hx
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        by_contra hc
        exact hx (hin _ x rfl (by omega)))
      rw [sum_lv]
      refine le_trans (Finset.card_le_card ?_) h3
      intro x hx
      rw [mem_compl, mem_filter]
      rw [mem_filter] at hx
      omega)
    (by
      rw [sum_lv]
      split_ifs with h
      · sorry
      · rw [show ρ - 2 + 2 = ρ by omega]; omega)
  sorry
