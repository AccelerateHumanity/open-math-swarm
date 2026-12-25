
/-! ### A common cut exists -/

lemma DD.connEmpty (h : DD r d N) : ∀ n x y, d x y = n → C r ∅ x y := by
  intro n
  induction n with
  | zero => intro x y e; rw [h.eq0 _ _ e]; exact .refl
  | succ n ih =>
    intro x y e
    obtain ⟨z, h1, h2⟩ := h.pred _ _ _ e
    exact (ih x z h1).trans (C.one (Or.inl h2) (by simp) (by simp))

lemma piece_comp {K : Finset V} (hc : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') {x : V} (hx : x ∉ K) :
    Piece r K (comp r K x) := by
  refine ⟨hc, fun y hy => (mem_comp.1 hy).notMem hx, fun y z hy hz hr => ?_⟩
  rw [mem_comp] at hy hz
  by_contra hzK
  exact hz (hy.trans (C.one hr (hy.notMem hx) hzK))

/-- Branches used in the argument. -/
def IsB (r Bad : V → V → Prop) (p : Finset V × Finset V) : Prop :=
  p = (∅, ∅) ∨ ∃ K x, MaxCut r Bad K ∧ x ∈ Sm r Bad K ∧ p = (K, comp r K x)

/-- Depth of a branch. -/
noncomputable def al (d : V → V → ℕ) (p : Finset V × Finset V) : ℕ :=
  (p.1 ×ˢ p.2).sup (fun q => max (d q.1 q.2) (d q.2 q.1))

lemma IsB.br {Bad : V → V → Prop} (ho : Ori r Bad) {p : Finset V × Finset V} (h : IsB r Bad p) :
    Br r Bad p.1 p.2 := by
  rcases h with rfl | ⟨K, x, h1, h2, rfl⟩
  · exact br_empty Bad
  · exact br_comp ho h1 h2

lemma IsB.disj {Bad : V → V → Prop} (ho : Ori r Bad) {p q : Finset V × Finset V} (h : IsB r Bad p)
    (h' : IsB r Bad q) (hne : p ≠ q ∨ p = (∅, ∅) ∨ q = (∅, ∅)) : Disjoint p.2 q.2 := by
  rcases h with rfl | ⟨K, x, h1, h2, rfl⟩
  · simp
  rcases h' with rfl | ⟨K', x', h1', h2', rfl⟩
  · simp
  have aux : ∀ K x, x ∈ Sm r Bad K → ∀ y, C r K x y → y ∈ Sm r Bad K := by
    intro K x hx y hy
    rw [mem_Sm] at hx ⊢
    exact ⟨hy.notMem hx.1, fun hb => hx.2 (hb.conn hy)⟩
  rw [disjoint_left]
  intro y hy hy'
  rw [mem_comp] at hy hy'
  have e := h1.uniq ho h1' (aux _ _ h2 _ hy) (aux _ _ h2' _ hy')
  subst e
  have hc : comp r K x = comp r K x' := by
    ext z; rw [mem_comp, mem_comp]
    exact ⟨fun h => (hy'.trans hy.symm).trans h, fun h => (hy.trans hy'.symm).trans h⟩
  rcases hne with hne | hne | hne
  · exact hne (by rw [hc])
  · have : y ∈ comp r K x := mem_comp.2 hy
    rw [(Prod.mk.inj hne).2] at this; simp at this
  · have : y ∈ comp r K x' := mem_comp.2 hy'
    rw [(Prod.mk.inj hne).2] at this; simp at this

lemma DD.mass_al (h : DD r d N) {p : Finset V × Finset V} (hp : Piece r p.1 p.2) :
    (al d p - 3) * N ≤ 3 * #p.2 := by
  rcases (p.1 ×ˢ p.2).eq_empty_or_nonempty with e | hne
  · simp [al, e]
  · obtain ⟨q, hq, e⟩ := exists_mem_eq_sup (p.1 ×ˢ p.2) hne (fun q => max (d q.1 q.2) (d q.2 q.1))
    rw [mem_product] at hq
    unfold al
    rw [e]
    rcases le_total (d q.1 q.2) (d q.2 q.1) with c | c
    · rw [max_eq_right c]
      have := h.flip.mass_side hp.flip hq.1 hq.2 (le_refl _)
      have := card_filter_le p.2 (fun x => d x q.1 ≤ d q.2 q.1)
      omega
    · rw [max_eq_left c]
      have := h.mass_side hp hq.1 hq.2 (le_refl _)
      have := card_filter_le p.2 (fun x => d q.1 x ≤ d q.1 q.2)
      omega

lemma le_al {p : Finset V × Finset V} {u x : V} (hu : u ∈ p.1) (hx : x ∈ p.2) :
    d u x ≤ al d p ∧ d x u ≤ al d p := by
  have : max (d u x) (d x u) ≤ al d p :=
    le_sup (f := fun q : V × V => max (d q.1 q.2) (d q.2 q.1)) (mem_product.2 ⟨hu, hx⟩ : (u, x) ∈ _)
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

lemma DD.decomp (h : DD r d N) {Bad : V → V → Prop} (ho : Ori r Bad) (w : V) :
    ∃ p, IsB r Bad p ∧ (∃ u, Mid r Bad u ∧ d w u ≤ al d p ∧ d u w ≤ al d p) ∧
      (p = (∅, ∅) ∨ w ∈ p.2) := by
  by_cases hw : Mid r Bad w
  · exact ⟨(∅, ∅), Or.inl rfl, ⟨w, hw, by simp [h.self], by simp [h.self]⟩, Or.inl rfl⟩
  · unfold Mid at hw
    push Not at hw
    obtain ⟨K1, h1, h2⟩ := hw
    obtain ⟨K, h3, h4⟩ := exists_max h1 h2
    have hwc : w ∈ comp r K w := mem_comp.2 .refl
    have hK : K.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      obtain ⟨⟨a, b, hab⟩, -⟩ := ho _ h3.1
      exact (mem_Sm.1 h4).2 ⟨a, b, hab, h.connEmpty _ _ _ rfl⟩
    obtain ⟨u, hu⟩ := hK
    have := le_al (d := d) (p := (K, comp r K w)) hu hwc
    exact ⟨(K, comp r K w), Or.inr ⟨K, w, h3, h4, rfl⟩, ⟨u, h3.sub_mid ho hu, this.2, this.1⟩,
      Or.inr hwc⟩

lemma DD.basic (h : DD r d N) {k : ℕ} {v y : V} (hv : d v y = k) :
    (k - 5) * N ≤ 3 * Fintype.card V := by
  have := h.mass_chain (K := ∅) (X := univ) ⟨by simp, by simp, by simp⟩ (mem_univ v) (mem_univ y) hv.ge
  rwa [card_univ] at this

/-- Some clique crosses all pairs at distance more than `k - t`. -/
lemma DD.common (h : DD r d N) (hN : 2 ≤ N) {k t : ℕ} {v y : V} (hv : d v y = k)
    (ht : 1 ≤ t) (hD : (2 * t : ℤ) ≤ (k * (N + 1) - 3 * Fintype.card V) - 24 * N) :
    ∃ K, IsCut r K ∧ ∀ w z, ¬ Unc r (fun w z => k < d w z + t) K w z := by
  set Bad : V → V → Prop := fun w z => k < d w z + t with hBad
  by_contra hcon
  push Not at hcon
  have hbas := h.basic hv
  have hbas' : ((k:ℤ) - 5) * N ≤ 3 * Fintype.card V := by
    rcases Nat.lt_or_ge k 5 with c | c
    · have : ((k:ℤ) - 5) * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · zify [c] at hbas; exact hbas
  have hN' : (2:ℤ) ≤ N := by exact_mod_cast hN
  have ho : Ori r Bad := by
    intro K hK
    refine ⟨hcon K hK, fun w z w' z' h1 h2 => ?_⟩
    by_contra hn
    have m1 := h.mass_chain (piece_comp hK.1 h1.1) (mem_comp.2 .refl) (mem_comp.2 h1.2.2.1) (le_refl _)
    have m2 := h.mass_chain (piece_comp hK.1 h2.1) (mem_comp.2 .refl) (mem_comp.2 h2.2.2.1) (le_refl _)
    have hd : Disjoint (comp r K w) (comp r K w') := by
      rw [disjoint_left]; intro x hx hx'
      rw [mem_comp] at hx hx'
      exact hn (hx.trans hx'.symm)
    have hc := card_union_of_disjoint hd
    have hc' := card_le_univ (comp r K w ∪ comp r K w')
    have b1 : k < d w z + t := h1.2.2.2
    have b2 : k < d w' z' + t := h2.2.2.2
    have g : ∀ a X : ℕ, (a - 5) * N ≤ 3 * X → k < a + t → ((k:ℤ) - t - 4) * N ≤ 3 * X := by
      intro a X ha hk
      have : ((k:ℤ) - t - 4) * N ≤ ((a - 5 : ℕ):ℤ) * N :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have : ((a - 5 : ℕ):ℤ) * N ≤ 3 * X := by exact_mod_cast ha
      omega
    have g1 := g _ _ m1 b1
    have g2 := g _ _ m2 b2
    have hn3 : (3 * #(comp r K w) + 3 * #(comp r K w') : ℤ) ≤ 3 * Fintype.card V := by
      have := hc ▸ hc'; push_cast [← this]; omega
    nlinarith
  -- the branches
  have he : IsB r Bad (∅, ∅) := Or.inl rfl
  have a0 : al d ((∅, ∅) : Finset V × Finset V) = 0 := by simp [al]
  obtain ⟨p1, hp1, hm1⟩ := exists_max_image ({p | IsB r Bad p} : Finset (Finset V × Finset V))
    (al d) ⟨_, by simpa using he⟩
  obtain ⟨p2, hp2, hm2⟩ := exists_max_image
    ({p | IsB r Bad p ∧ (p ≠ p1 ∨ p = (∅, ∅))} : Finset (Finset V × Finset V))
    (al d) ⟨(∅, ∅), by simpa using he⟩
  obtain ⟨p3, hp3, hm3⟩ := exists_max_image
    ({p | IsB r Bad p ∧ (p ≠ p1 ∨ p = (∅, ∅)) ∧ (p ≠ p2 ∨ p = (∅, ∅))} :
      Finset (Finset V × Finset V)) (al d) ⟨(∅, ∅), by simpa using he⟩
  simp only [mem_filter, mem_univ, true_and] at hp1 hm1 hp2 hm2 hp3 hm3
  have hsum1 : ∀ p q, IsB r Bad p → IsB r Bad q → (p ≠ q ∨ p = (∅, ∅)) →
      al d p + al d q ≤ al d p1 + al d p2 := by
    intro p q hp hq hpq
    by_cases c : p = (∅, ∅)
    · rw [c, a0]; have := hm1 q hq; omega
    by_cases c1 : p = p1
    · have := hm2 q ⟨hq, Or.inl (fun e => (hpq.resolve_right c) (c1.trans e.symm))⟩
      rw [c1]; omega
    · have := hm2 p ⟨hp, Or.inl c1⟩; have := hm1 q hq; omega
  have hsum2 : ∀ p q, IsB r Bad p → IsB r Bad q → (p ≠ q ∨ p = (∅, ∅)) →
      (p ≠ p1 ∨ p = (∅, ∅)) → (q ≠ p1 ∨ q = (∅, ∅)) →
      al d p + al d q ≤ al d p2 + al d p3 := by
    intro p q hp hq hpq h1 h2
    by_cases c : p = (∅, ∅)
    · rw [c, a0]; have := hm2 q ⟨hq, h2⟩; omega
    by_cases c1 : p = p2
    · have := hm3 q ⟨hq, h2, Or.inl (fun e => (hpq.resolve_right c) (c1.trans e.symm))⟩
      rw [c1]; omega
    · have := hm3 p ⟨hp, h1, Or.inl c1⟩; have := hm2 q ⟨hq, h2⟩; omega
  -- bad pairs are not inside one branch
  have sep : ∀ p w z, IsB r Bad p → Bad w z → (p = (∅, ∅) ∨ w ∈ p.2) →
      (p = (∅, ∅) ∨ z ∈ p.2) → p = (∅, ∅) := by
    intro p w z hp hb hw hz
    by_contra c
    replace hw := hw.resolve_left c
    replace hz := hz.resolve_left c
    rcases hp with hp | ⟨K, x, h1, h2, rfl⟩
    · exact c hp
    · rw [mem_comp] at hw hz
      have h2' := mem_Sm.1 h2
      exact h2'.2 ⟨w, z, ⟨hw.notMem h2'.1, hz.notMem h2'.1, hw.symm.trans hz, hb⟩, hw⟩
  -- the middle
  obtain ⟨-, -, ⟨u0, hu0, -, -⟩, -⟩ := h.decomp ho v
  obtain ⟨⟨x, x'⟩, hxx, hmu⟩ := exists_max_image
    ({q | Mid r Bad q.1 ∧ Mid r Bad q.2} : Finset (V × V)) (fun q => d q.1 q.2)
    ⟨(u0, u0), by simpa using hu0⟩
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hxx hmu
  have dist : ∀ w z, Bad w z → ∃ p q, IsB r Bad p ∧ IsB r Bad q ∧ (p ≠ q ∨ p = (∅, ∅)) ∧
      d w z ≤ al d p + al d q + d x x' ∧ (p = (∅, ∅) ∨ w ∈ p.2) ∧ (q = (∅, ∅) ∨ z ∈ q.2) := by
    intro w z hb
    obtain ⟨p, hp, ⟨u, hu, hu1, hu2⟩, hwp⟩ := h.decomp ho w
    obtain ⟨q, hq, ⟨u', hu', hu1', hu2'⟩, hzq⟩ := h.decomp ho z
    refine ⟨p, q, hp, hq, ?_, ?_, hwp, hzq⟩
    · by_cases e : p = q
      · subst e; exact Or.inr (sep p w z hp hb hwp hzq)
      · exact Or.inl e
    · have := hmu u u' ⟨hu, hu'⟩
      have := h.tri w u z; have := h.tri u u' z; omega
  have hvb : Bad v y := by show k < d v y + t; omega
  have ineq1 : k ≤ al d p1 + al d p2 + d x x' := by
    obtain ⟨p, q, hp, hq, hpq, hd, -, -⟩ := dist v y hvb
    have := hsum1 p q hp hq hpq; omega
  have ineq2 : k + 1 ≤ t + al d p2 + al d p3 + d x x' := by
    have : ∃ w z, Bad w z ∧ (p1 = (∅, ∅) ∨ (w ∉ p1.2 ∧ z ∉ p1.2)) := by
      rcases hp1 with hp1 | ⟨K, x, h1, h2, e⟩
      · exact ⟨v, y, hvb, Or.inl hp1⟩
      · obtain ⟨⟨w, z, hw⟩, -⟩ := ho K h1.1
        have h2' := mem_Sm.1 h2
        refine ⟨w, z, hw.2.2.2, Or.inr ?_⟩
        rw [e]
        simp only [mem_comp]
        exact ⟨fun c => h2'.2 ⟨w, z, hw, c⟩, fun c => h2'.2 ⟨w, z, hw, c.trans hw.2.2.1.symm⟩⟩
    obtain ⟨w, z, hb, hav⟩ := this
    obtain ⟨p, q, hp, hq, hpq, hd, hwp, hzq⟩ := dist w z hb
    have q1 : p ≠ p1 ∨ p = (∅, ∅) := by
      by_cases e : p = p1
      · right; rcases hwp with a | a
        · exact a
        · rcases hav with b | b
          · exact e.trans b
          · exact absurd (e ▸ a) b.1
      · exact Or.inl e
    have q2 : q ≠ p1 ∨ q = (∅, ∅) := by
      by_cases e : q = p1
      · right; rcases hzq with a | a
        · exact a
        · rcases hav with b | b
          · exact e.trans b
          · exact absurd (e ▸ a) b.2
      · exact Or.inl e
    have := hsum2 p q hp hq hpq q1 q2
    have hb' : k < d w z + t := hb
    omega
  have a21 : al d p2 ≤ al d p1 := hm1 p2 hp2.1
  -- masses
  have b1 := hp1.br ho
  have b2 := hp2.1.br ho
  have b3 := hp3.1.br ho
  have mm := h.mass_mid ho b1 b2 b3 hxx.1 hxx.2
  have m1 := h.mass_al b1.piece
  have m2 := h.mass_al b2.piece
  have m3 := h.mass_al b3.piece
  have d12 := hp1.disj ho hp2.1 (by rcases hp2.2 with a | a; exacts [Or.inl a.symm, Or.inr (Or.inr a)])
  have d13 := hp1.disj ho hp3.1 (by rcases hp3.2.1 with a | a; exacts [Or.inl a.symm, Or.inr (Or.inr a)])
  have d23 := hp2.1.disj ho hp3.1 (by rcases hp3.2.2 with a | a; exacts [Or.inl a.symm, Or.inr (Or.inr a)])
  have c1 := card_union_of_disjoint (disjoint_union_left.2 ⟨d13, d23⟩)
  rw [card_union_of_disjoint d12] at c1
  have c2 := card_add_card_compl (p1.2 ∪ p2.2 ∪ p3.2)
  rw [c1] at c2
  have g : ∀ a c M X : ℕ, (a - c) * M ≤ 3 * X → ((a:ℤ) - c) * M ≤ 3 * X := by
    intro a c M X ha
    have : ((a:ℤ) - c) * M ≤ ((a - c : ℕ):ℤ) * M :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have : ((a - c : ℕ):ℤ) * M ≤ 3 * X := by exact_mod_cast ha
    omega
  have g1 := g _ _ _ _ m1
  have g2 := g _ _ _ _ m2
  have g3 := g _ _ _ _ m3
  have g4 := g _ _ _ _ mm
  push_cast at g1 g2 g3 g4
  zify at c2 ineq1 ineq2 a21
  generalize (#(p1.2 ∪ p2.2 ∪ p3.2)ᶜ : ℤ) = zz at *
  generalize (al d p1 : ℤ) = A1 at *
  generalize (al d p2 : ℤ) = A2 at *
  have a3 : (0:ℤ) ≤ al d p3 := by omega
  generalize (al d p3 : ℤ) = A3 at *
  generalize (d x x' : ℤ) = μ at *
  have k1 := mul_le_mul_of_nonneg_left ineq1 (show (0:ℤ) ≤ N - 1 by omega)
  have k2 := mul_nonneg (show (0:ℤ) ≤ N - 2 by omega) a3
  nlinarith
