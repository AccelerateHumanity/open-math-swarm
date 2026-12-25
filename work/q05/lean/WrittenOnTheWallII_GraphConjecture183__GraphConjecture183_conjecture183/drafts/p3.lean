
/-- A hole through `v` and `w` such that no induced path through both has as many vertices. -/
structure Good (G : SimpleGraph α) (v w : α) (c : ℤ → α) (l : ℤ) : Prop where
  hole : Hole G c l
  seven : 7 ≤ l
  np : NP G v w l
  hv : ∃ i, c i = v
  hw : ∃ i, c i = w

lemma Good.shift {G : SimpleGraph α} {v w : α} {c : ℤ → α} {l : ℤ} (h : Good G v w c l) (k : ℤ) :
    Good G v w (fun i => c (i + k)) l := by
  refine ⟨h.hole.shift k, h.seven, h.np, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h.hv
    exact ⟨i - k, by simp [hi]⟩
  · obtain ⟨i, hi⟩ := h.hw
    exact ⟨i - k, by simp [hi]⟩

lemma Good.refl {G : SimpleGraph α} {v w : α} {c : ℤ → α} {l : ℤ} (h : Good G v w c l) (k : ℤ) :
    Good G v w (fun i => c (k - i)) l := by
  refine ⟨h.hole.refl k, h.seven, h.np, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h.hv
    exact ⟨k - i, by simp [hi]⟩
  · obtain ⟨i, hi⟩ := h.hw
    exact ⟨k - i, by simp [hi]⟩

/-- The standing assumptions on `G`, `v`, `w`. -/
structure Base (G : SimpleGraph α) (v w : α) : Prop where
  conn : Cn G univ
  tight : Tight G
  far : ∀ y, G.Adj y v → G.Adj y w → False
  nadj : ¬ G.Adj v w
  ne : v ≠ w

lemma step1 {G : SimpleGraph α} {v w : α} (B : Base G v w) {c : ℤ → α} {l : ℤ}
    (g : Good G v w c l) {u : α} {j : ℤ} (hj : 4 ≤ j) (hj' : j ≤ l - 2)
    (hu : Sees G c l u 0 (fun i => i = 1 ∨ i = 2 ∨ i = j ∨ i = j + 1)) :
    ∃ t, Sees G c l t 0 (fun i => i ≤ 3) := by
  have h := g.hole
  have hl := g.seven
  have huX : u ∉ Arc c 4 (l - 1) := by
    intro hh
    obtain ⟨i, h1, h2, h3⟩ := mem_Arc.mp hh
    exact (hu i (by omega) (by omega)).1 h3.symm
  have hX : ∀ i, 4 ≤ i → i ≤ l - 1 → c i ∈ insert u (Arc c 4 (l - 1)) := fun i h1 h2 =>
    mem_insert_of_mem (mem_Arc.mpr ⟨i, h1, h2, rfl⟩)
  obtain ⟨z, hz, r, hr, hzr, -⟩ := key B.conn B.tight (X := insert u (Arc c 4 (l - 1)))
    (W := Arc c 1 (l - 1)) (insert_nonempty _ _) (by
      have h1 : Cn G (Arc c 4 (l - 1)) :=
        cn_Arc fun i a b => (h.adj i (i + 1) (by omega) (by omega)).mpr (by omega)
      refine cn_extend h1 (subset_insert _ _) ?_
      intro x hx hx'
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨c j, mem_Arc.mpr ⟨j, by omega, by omega, rfl⟩,
          (hu j (by omega) (by omega)).2.mpr (by omega)⟩
      · exact (hx' hx).elim) (by
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
      by_cases hi : 4 ≤ i
      · exact Or.inl (hX i hi h2)
      · right
        by_cases hi3 : i = 3
        · subst hi3
          exact ⟨c 4, hX 4 (by omega) (by omega), (h.adj 3 4 (by omega) (by omega)).mpr (by omega)⟩
        · exact ⟨u, mem_insert_self _ _, ((hu i (by omega) (by omega)).2.mpr (by omega)).symm⟩)
    (bip_Arc fun i j a1 a2 a3 => ⟨h.ne i j a2 (by omega), fun ha => by
      have := (h.adj i j a2 (by omega)).mp ha
      omega⟩) (by
      rw [card_insert_of_notMem huX, card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega),
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)]
      omega) v
  have hzu : ¬ G.Adj z u := hz.2 u (mem_insert_self _ _)
  have hzu' : z ≠ u := fun e => hz.1 (e ▸ mem_insert_self _ _)
  have hn : ∀ i, 4 ≤ i → i ≤ l - 1 → ¬ G.Adj z (c i) := fun i a b => hz.2 _ (hX i a b)
  have hne : ∀ i, 0 ≤ i → i < 0 + l → z ≠ c i := by
    intro i a b e
    subst e
    by_cases hi : 4 ≤ i
    · exact hz.1 (hX i hi (by omega))
    by_cases h3 : i = 3
    · exact hn 4 (by omega) (by omega) ((h.adj i 4 (by omega) (by omega)).mpr (by omega))
    by_cases h0 : i = 0
    · exact hn (l - 1) (by omega) (by omega) ((h.adj i (l - 1) (by omega) (by omega)).mpr (by omega))
    · exact hzu ((hu i (by omega) (by omega)).2.mpr (by omega)).symm
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have nad : ∀ i j, i < j → j < i + l → ¬ (j = i + 1 ∨ j = i + l - 1) → ¬ G.Adj (c i) (c j) :=
    fun i j a b e e' => e ((h.adj i j a b).mp e')
  have u1 : G.Adj (c 1) u := ((hu 1 (by omega) (by omega)).2.mpr (by omega)).symm
  have u2 : G.Adj (c 2) u := ((hu 2 (by omega) (by omega)).2.mpr (by omega)).symm
  have u0 : ¬ G.Adj (c 0) u := fun e => by
    have := (hu 0 (by omega) (by omega)).2.mp e.symm; omega
  have u3 : ¬ G.Adj (c 3) u := fun e => by
    have := (hu 3 (by omega) (by omega)).2.mp e.symm; omega
  have ne0 := (hu 0 (by omega) (by omega)).1
  have ne3 := (hu 3 (by omega) (by omega)).1
  have z0 := hne 0 (by omega) (by omega)
  have z1 := hne 1 (by omega) (by omega)
  have z2 := hne 2 (by omega) (by omega)
  have z3 := hne 3 (by omega) (by omega)
  have A1 : G.Adj z (c 1) → G.Adj z (c 0) := by
    intro ha
    rcases claw B.conn B.tight (ad 0 1 (by omega) (by omega) (by omega)).symm u1 ha.symm
      ne0.symm z0.symm hzu'.symm with e | e | e
    · exact (u0 e).elim
    · exact e.symm
    · exact (hzu e.symm).elim
  have A2 : G.Adj z (c 2) → G.Adj z (c 3) := by
    intro ha
    rcases claw B.conn B.tight (ad 2 3 (by omega) (by omega) (by omega)) u2 ha.symm
      ne3.symm z3.symm hzu'.symm with e | e | e
    · exact (u3 e).elim
    · exact e.symm
    · exact (hzu e.symm).elim
  have A0 : G.Adj z (c 0) → G.Adj z (c 1) := by
    intro ha
    rcases claw B.conn B.tight (ad 0 1 (by omega) (by omega) (by omega))
      (ad 0 (l - 1) (by omega) (by omega) (by omega)) ha.symm
      (h.ne 1 (l - 1) (by omega) (by omega)) z1.symm (hne (l - 1) (by omega) (by omega)).symm
      with e | e | e
    · exact (nad 1 (l - 1) (by omega) (by omega) (by omega) e).elim
    · exact e.symm
    · exact (hn (l - 1) (by omega) (by omega) e.symm).elim
  have A3 : G.Adj z (c 3) → G.Adj z (c 2) := by
    intro ha
    rcases claw B.conn B.tight (ad 2 3 (by omega) (by omega) (by omega)).symm
      (ad 3 4 (by omega) (by omega) (by omega)) ha.symm
      (h.ne 2 4 (by omega) (by omega)) z2.symm (hne 4 (by omega) (by omega)).symm
      with e | e | e
    · exact (nad 2 4 (by omega) (by omega) (by omega) e).elim
    · exact e.symm
    · exact (hn 4 (by omega) (by omega) e.symm).elim
  by_cases p : G.Adj z (c 1) <;> by_cases q : G.Adj z (c 2)
  · refine ⟨z, fun i a b => ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩⟩
    · by_contra hc
      exact hn i (by omega) (by omega) e
    · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      exacts [A1 p, p, q, A2 q]
  · exfalso
    refine no_two h (by omega) g.np g.hv g.hw B.far B.nadj B.ne (z := z) (k := 0) ?_
    intro i a b
    refine ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩
    · by_contra hc
      by_cases hi : 4 ≤ i
      · exact hn i hi (by omega) e
      obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
      exacts [q e, q (A3 e)]
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [A1 p, p]
  · exfalso
    refine no_two h (by omega) g.np g.hv g.hw B.far B.nadj B.ne (z := z) (k := 2) ?_
    have hh : ∀ i, 0 ≤ i → i < 0 + l → (G.Adj z (c i) ↔ i = 2 ∨ i = 3) := by
      intro i a b
      refine ⟨fun e => ?_, fun e => ?_⟩
      · by_contra hc
        by_cases hi : 4 ≤ i
        · exact hn i hi (by omega) e
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        exacts [p (A0 e), p e]
      · obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
        exacts [q, A2 q]
    intro i a b
    by_cases hi : i < l
    · refine ⟨hne i (by omega) (by omega), ?_⟩
      rw [hh i (by omega) (by omega)]; omega
    · have e : c (i - l) = c i := by rw [← h.per (i - l)]; congr 1; ring
      rw [← e]
      refine ⟨hne (i - l) (by omega) (by omega), ?_⟩
      rw [hh (i - l) (by omega) (by omega)]; omega
  · exfalso
    obtain ⟨i, a, b, rfl⟩ := mem_Arc.mp hr
    by_cases hi : 4 ≤ i
    · exact hn i hi (by omega) hzr
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    exacts [p hzr, q hzr, q (A3 hzr)]

lemma step2 {G : SimpleGraph α} {v w : α} (B : Base G v w) {c : ℤ → α} {l : ℤ}
    (g : Good G v w c l) {t : α} (ht : Sees G c l t 0 (fun i => i ≤ 3))
    {k : ℤ} (hk : 4 ≤ k) (hk' : k ≤ l - 2) :
    ∃ u, Sees G c l u 0 (fun i => i = 1 ∨ i = 2 ∨ i = k ∨ i = k + 1) := by
  have h := g.hole
  have hl := g.seven
  have hcl : c l = c 0 := by have := h.per 0; rwa [zero_add] at this
  set X := insert t (Arc c 3 (k - 1) ∪ Arc c (k + 2) l) with hXdef
  have hX : ∀ i, 3 ≤ i → i ≤ l → i ≠ k → i ≠ k + 1 → c i ∈ X := by
    intro i h1 h2 h3 h4
    refine mem_insert_of_mem (mem_union.mpr ?_)
    by_cases hi : i < k
    · exact Or.inl (mem_Arc.mpr ⟨i, h1, by omega, rfl⟩)
    · exact Or.inr (mem_Arc.mpr ⟨i, by omega, h2, rfl⟩)
  have hX0 : c 0 ∈ X := hcl ▸ hX l (by omega) le_rfl (by omega) (by omega)
  have htX : t ∈ X := mem_insert_self _ _
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have nad : ∀ i j, i < j → j < i + l → ¬ (j = i + 1 ∨ j = i + l - 1) → ¬ G.Adj (c i) (c j) :=
    fun i j a b e e' => e ((h.adj i j a b).mp e')
  have t3 : G.Adj t (c 3) := (ht 3 (by omega) (by omega)).2.mpr (by omega)
  have t0 : G.Adj t (c l) := hcl ▸ (ht 0 (by omega) (by omega)).2.mpr (by omega)
  obtain ⟨z, hz, r, hr, hzr, -⟩ := key B.conn B.tight (X := X)
    (W := Arc c 2 l) (insert_nonempty _ _) (by
      have h1 : Cn G (Arc c 3 (k - 1)) := cn_Arc fun i a b => ad i (i + 1) (by omega) (by omega) (by omega)
      have h2 : Cn G (Arc c (k + 2) l) := cn_Arc fun i a b => ad i (i + 1) (by omega) (by omega) (by omega)
      intro f hf
      have hh : ∀ x ∈ X, f x = f t := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · rfl
        rcases mem_union.mp hx with hx | hx
        · rw [h1 f (fun a ha b hb => hf a (mem_insert_of_mem (mem_union_left _ ha)) b
            (mem_insert_of_mem (mem_union_left _ hb))) x hx (c 3)
            (mem_Arc.mpr ⟨3, by omega, by omega, rfl⟩)]
          exact (hf t htX (c 3) (hX 3 (by omega) (by omega) (by omega) (by omega)) t3).symm
        · rw [h2 f (fun a ha b hb => hf a (mem_insert_of_mem (mem_union_right _ ha)) b
            (mem_insert_of_mem (mem_union_right _ hb))) x hx (c l)
            (mem_Arc.mpr ⟨l, by omega, by omega, rfl⟩)]
          exact (hf t htX (c l) (hX l (by omega) (by omega) (by omega) (by omega)) t0).symm
      intro x hx y hy
      rw [hh x hx, hh y hy]) (by
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
      by_cases hi2 : i = 2
      · subst hi2
        exact Or.inr ⟨t, htX, ((ht 2 (by omega) (by omega)).2.mpr (by omega)).symm⟩
      by_cases hik : i = k
      · subst hik
        exact Or.inr ⟨c (i - 1), hX _ (by omega) (by omega) (by omega) (by omega),
          (ad (i - 1) i (by omega) (by omega) (by omega)).symm⟩
      by_cases hik' : i = k + 1
      · subst hik'
        exact Or.inr ⟨c (k + 2), hX _ (by omega) (by omega) (by omega) (by omega),
          ad (k + 1) (k + 2) (by omega) (by omega) (by omega)⟩
      exact Or.inl (hX i (by omega) h2 hik hik'))
    (bip_Arc fun i j a1 a2 a3 => ⟨h.ne i j a2 (by omega), fun ha => by
      have := (h.adj i j a2 (by omega)).mp ha
      omega⟩) (by
      have e1 : X.card ≤ (Arc c 3 (k - 1) ∪ Arc c (k + 2) l).card + 1 := card_insert_le _ _
      have e2 := card_union_le (Arc c 3 (k - 1)) (Arc c (k + 2) l)
      have e3 : (Arc c 3 (k - 1)).card = (k - 1 + 1 - 3).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      have e4 : (Arc c (k + 2) l).card = (l + 1 - (k + 2)).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      have e5 : (Arc c 2 l).card = (l + 1 - 2).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      omega) v
  have hn : ∀ i, 0 ≤ i → i < 0 + l → i ≠ 1 → i ≠ 2 → i ≠ k → i ≠ k + 1 → ¬ G.Adj z (c i) := by
    intro i a b e1 e2 e3 e4
    by_cases hi : i = 0
    · subst hi; exact hz.2 _ hX0
    · exact hz.2 _ (hX i (by omega) (by omega) e3 e4)
  have hzt : ¬ G.Adj z t := hz.2 t htX
  have hne : ∀ i, 0 ≤ i → i < 0 + l → z ≠ c i := by
    intro i a b e
    subst e
    by_cases h1 : i ≤ 3
    · exact hzt ((ht i a b).2.mpr h1).symm
    by_cases h2 : i = k
    · subst h2
      exact hn (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ad (i - 1) i (by omega) (by omega) (by omega)).symm
    by_cases h3 : i = k + 1
    · subst h3
      exact hz.2 _ (hX (k + 2) (by omega) (by omega) (by omega) (by omega))
        (ad (k + 1) (k + 2) (by omega) (by omega) (by omega))
    · exact hz.1 (hX i (by omega) (by omega) h2 h3)
  have hn' : ¬ G.Adj z (c (k + 2)) :=
    hz.2 _ (hX (k + 2) (by omega) (by omega) (by omega) (by omega))
  have hne' : z ≠ c (k + 2) := fun e =>
    hz.1 (e ▸ hX (k + 2) (by omega) (by omega) (by omega) (by omega))
  have pr : ∀ a, ¬ G.Adj z (c (a - 1)) → z ≠ c (a - 1) → z ≠ c (a + 1) →
      G.Adj z (c a) → G.Adj z (c (a + 1)) := by
    intro a h1 h2 h3 ha
    rcases claw B.conn B.tight (ad (a - 1) a (by omega) (by omega) (by omega)).symm
      (ad a (a + 1) (by omega) (by omega) (by omega)) ha.symm
      (h.ne (a - 1) (a + 1) (by omega) (by omega)) h2.symm h3.symm with e | e | e
    · exact (nad (a - 1) (a + 1) (by omega) (by omega) (by omega) e).elim
    · exact (h1 e.symm).elim
    · exact e.symm
  have pl : ∀ a, ¬ G.Adj z (c (a + 1)) → z ≠ c (a - 1) → z ≠ c (a + 1) →
      G.Adj z (c a) → G.Adj z (c (a - 1)) := by
    intro a h1 h2 h3 ha
    rcases claw B.conn B.tight (ad (a - 1) a (by omega) (by omega) (by omega)).symm
      (ad a (a + 1) (by omega) (by omega) (by omega)) ha.symm
      (h.ne (a - 1) (a + 1) (by omega) (by omega)) h2.symm h3.symm with e | e | e
    · exact (nad (a - 1) (a + 1) (by omega) (by omega) (by omega) e).elim
    · exact e.symm
    · exact (h1 e.symm).elim
  have B1 : G.Adj z (c 1) → G.Adj z (c 2) := pr 1
    (hn 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (hne 0 (by omega) (by omega)) (hne 2 (by omega) (by omega))
  have B2 : G.Adj z (c 2) → G.Adj z (c 1) := pl 2
    (hn 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (hne 1 (by omega) (by omega)) (hne 3 (by omega) (by omega))
  have B3 : G.Adj z (c k) → G.Adj z (c (k + 1)) := pr k
    (hn (k - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (hne (k - 1) (by omega) (by omega)) (hne (k + 1) (by omega) (by omega))
  have B4 : G.Adj z (c (k + 1)) → G.Adj z (c k) := by
    intro ha
    have := pl (k + 1) (by rwa [show k + 1 + 1 = k + 2 by ring])
      (by rw [show k + 1 - 1 = k by ring]; exact hne k (by omega) (by omega))
      (by rwa [show k + 1 + 1 = k + 2 by ring]) ha
    rwa [show k + 1 - 1 = k by ring] at this
  by_cases p : G.Adj z (c 1) <;> by_cases q : G.Adj z (c k)
  · refine ⟨z, fun i a b => ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩⟩
    · by_contra hc
      exact hn i a b (by omega) (by omega) (by omega) (by omega) e
    · rcases e with rfl | rfl | rfl | rfl
      exacts [p, B1 p, q, B3 q]
  · exfalso
    refine no_two h (by omega) g.np g.hv g.hw B.far B.nadj B.ne (z := z) (k := 1) ?_
    intro i a b
    by_cases hi : i = l
    · subst hi
      rw [hcl]
      refine ⟨hne 0 (by omega) (by omega), ⟨fun e => ?_, fun e => by omega⟩⟩
      exact (hn 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e).elim
    refine ⟨hne i (by omega) (by omega), ⟨fun e => ?_, fun e => ?_⟩⟩
    · by_contra hc
      by_cases h1 : i = k
      · subst h1; exact q e
      by_cases h2 : i = k + 1
      · subst h2; exact q (B4 e)
      exact hn i (by omega) (by omega) (by omega) (by omega) h1 h2 e
    · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      exacts [p, B1 p]
  · exfalso
    refine no_two h (by omega) g.np g.hv g.hw B.far B.nadj B.ne (z := z) (k := k) ?_
    have hh : ∀ i, 0 ≤ i → i < 0 + l → (G.Adj z (c i) ↔ i = k ∨ i = k + 1) := by
      intro i a b
      refine ⟨fun e => ?_, fun e => ?_⟩
      · by_contra hc
        by_cases h1 : i = 1
        · subst h1; exact p e
        by_cases h2 : i = 2
        · subst h2; exact p (B2 e)
        exact hn i (by omega) (by omega) h1 h2 (by omega) (by omega) e
      · rcases e with rfl | rfl
        exacts [q, B3 q]
    intro i a b
    by_cases hi : i < l
    · refine ⟨hne i (by omega) (by omega), ?_⟩
      rw [hh i (by omega) (by omega)]
    · have e : c (i - l) = c i := by rw [← h.per (i - l)]; congr 1; ring
      rw [← e]
      refine ⟨hne (i - l) (by omega) (by omega), ?_⟩
      rw [hh (i - l) (by omega) (by omega)]; omega
  · exfalso
    obtain ⟨i, a, b, rfl⟩ := mem_Arc.mp hr
    by_cases h1 : i = 2
    · subst h1; exact p (B2 hzr)
    by_cases h2 : i = k
    · subst h2; exact q hzr
    by_cases h3 : i = k + 1
    · subst h3; exact q (B4 hzr)
    exact hz.2 _ (hX i (by omega) b h2 h3) hzr

/-- One chord-like vertex at `v = c 1` leads to a common neighbour of `v` and `w`. -/
lemma chord {G : SimpleGraph α} {v w : α} (B : Base G v w) {c : ℤ → α} {l : ℤ}
    (g : Good G v w c l) (h1 : c 1 = v) {b j0 : ℤ} (hb : 4 ≤ b) (hb' : b ≤ l - 2) (hw : c b = w)
    (hj : 4 ≤ j0) (hj' : j0 ≤ l - 2) (hbj : b ≠ j0) {u : α}
    (u1 : G.Adj u (c 1)) (u2 : G.Adj u (c 2)) (uj : G.Adj u (c j0)) : False := by
  have h := g.hole
  have hl := g.seven
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have nad : ∀ i j, i < j → j < i + l → ¬ (j = i + 1 ∨ j = i + l - 1) → ¬ G.Adj (c i) (c j) :=
    fun i j a b e e' => e ((h.adj i j a b).mp e')
  have hne : ∀ i, 0 ≤ i → i < 0 + l → u ≠ c i := by
    intro i a b e
    subst e
    have k1 : i = 0 ∨ i = 2 := by
      by_contra hc
      by_cases hi : i = 1
      · subst hi; exact u1.ne rfl
      · exact nad 1 i (by omega) (by omega) (by omega) u1.symm
    rcases k1 with rfl | rfl
    · exact nad 0 j0 (by omega) (by omega) (by omega) uj
    · exact u2.ne rfl
  have tri : ∀ i j k, i + 1 < j → j + 1 < k → k < i + l - 1 → G.Adj u (c i) → G.Adj u (c j) →
      G.Adj u (c k) → False := by
    intro i j k a1 a2 a3 b1 b2 b3
    rcases claw B.conn B.tight b1 b2 b3 (h.ne i j (by omega) (by omega))
      (h.ne i k (by omega) (by omega)) (h.ne j k (by omega) (by omega)) with e | e | e
    · exact nad i j (by omega) (by omega) (by omega) e
    · exact nad i k (by omega) (by omega) (by omega) e
    · exact nad j k (by omega) (by omega) (by omega) e
  have hside : G.Adj u (c (j0 - 1)) ∨ G.Adj u (c (j0 + 1)) := by
    rcases claw B.conn B.tight (ad (j0 - 1) j0 (by omega) (by omega) (by omega)).symm
      (ad j0 (j0 + 1) (by omega) (by omega) (by omega)) uj.symm
      (h.ne (j0 - 1) (j0 + 1) (by omega) (by omega)) (hne (j0 - 1) (by omega) (by omega)).symm
      (hne (j0 + 1) (by omega) (by omega)).symm with e | e | e
    · exact (nad (j0 - 1) (j0 + 1) (by omega) (by omega) (by omega) e).elim
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  obtain ⟨j, hj1, hj2, a1, a2, hjj⟩ : ∃ j, 3 ≤ j ∧ j ≤ l - 2 ∧ G.Adj u (c j) ∧
      G.Adj u (c (j + 1)) ∧ (j = 3 → j0 = 4) := by
    rcases hside with e | e
    · exact ⟨j0 - 1, by omega, by omega, e, by rwa [sub_add_cancel], by omega⟩
    · exact ⟨j0, by omega, by omega, uj, e, by omega⟩
  by_cases hj3 : 4 ≤ j
  · have hs : Sees G c l u 0 (fun i => i = 1 ∨ i = 2 ∨ i = j ∨ i = j + 1) := by
      intro i a b
      refine ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩
      · by_contra hc
        by_cases i0 : i = 0
        · subst i0; exact tri 0 2 j (by omega) (by omega) (by omega) e u2 a1
        by_cases i3 : i < j
        · exact tri 1 i (j + 1) (by omega) (by omega) (by omega) u1 e a2
        · exact tri 2 j i (by omega) (by omega) (by omega) u2 a1 e
      · rcases e with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨t, ht⟩ := step1 B g hj3 hj2 hs
    obtain ⟨y, hy⟩ := step2 B g ht hb hb'
    exact B.far y (h1 ▸ (hy 1 (by omega) (by omega)).2.mpr (by omega))
      (hw ▸ (hy b (by omega) (by omega)).2.mpr (by omega))
  · obtain rfl : j = 3 := by omega
    have hb5 : 5 ≤ b := by have := hjj rfl; omega
    norm_num at a2
    have hcl : c l = c 0 := by have := h.per 0; rwa [zero_add] at this
    have n0 : ¬ G.Adj u (c 0) := fun e =>
      tri 0 2 4 (by omega) (by omega) (by omega) e u2 a2
    have hs : Sees G (fun i => c (i + 1)) l u 0 (fun i => i ≤ 3) := by
      intro i a b
      by_cases hi : i = l - 1
      · subst hi
        dsimp only
        rw [sub_add_cancel, hcl]
        exact ⟨hne 0 (by omega) (by omega), ⟨fun e => (n0 e).elim, fun e => by omega⟩⟩
      refine ⟨hne (i + 1) (by omega) (by omega), ⟨fun e => ?_, fun e => ?_⟩⟩
      · by_contra hc
        by_cases i4 : i = 4
        · subst i4
          exact tri 1 3 5 (by omega) (by omega) (by omega) u1 a1 (by simpa using e)
        · exact tri 2 4 (i + 1) (by omega) (by omega) (by omega) u2 a2 e
      · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals norm_num; assumption
    obtain ⟨y, hy⟩ := step2 B (g.shift 1) hs (k := b - 1) (by omega) (by omega)
    have g2 := g.shift (b - 1)
    have hs2 : Sees G (fun i => c (i + (b - 1))) l y 0
        (fun i => i = 1 ∨ i = 2 ∨ i = l + 3 - b ∨ i = l + 3 - b + 1) := by
      intro i c1 c2
      dsimp only
      by_cases hi : i + (b - 1) - 1 < l
      · have := hy (i + (b - 1) - 1) (by omega) (by omega)
        dsimp only at this
        rw [sub_add_cancel] at this
        refine ⟨this.1, ?_⟩
        rw [this.2]; omega
      · have := hy (i + (b - 1) - 1 - l) (by omega) (by omega)
        dsimp only at this
        rw [← h.per (i + (b - 1) - 1 - l + 1),
          show i + (b - 1) - 1 - l + 1 + l = i + (b - 1) by ring] at this
        refine ⟨this.1, ?_⟩
        rw [this.2]; omega
    obtain ⟨t, ht⟩ := step1 B g2 (by omega) (by omega) hs2
    obtain ⟨x, hx⟩ := step2 B g2 ht (k := l + 2 - b) (by omega) (by omega)
    have e1 := (hx 1 (by omega) (by omega)).2.mpr (by omega)
    have e2 := (hx (l + 2 - b) (by omega) (by omega)).2.mpr (by omega)
    dsimp only at e1 e2
    rw [show 1 + (b - 1) = b by ring, hw] at e1
    rw [show l + 2 - b + (b - 1) = 1 + l by ring, h.per, h1] at e2
    exact B.far x e2 e1

lemma no_good {G : SimpleGraph α} {v w : α} (B : Base G v w)
    (huniq : ∀ x, x ≠ w → x = v ∨ G.Adj v x ∨ ∃ y, G.Adj y v ∧ G.Adj y x)
    {c : ℤ → α} {l : ℤ} (g : Good G v w c l) : False := by
  obtain ⟨c, h1, g⟩ : ∃ c : ℤ → α, c 1 = v ∧ Good G v w c l := by
    obtain ⟨i, hi⟩ := g.hv
    exact ⟨_, by simp [hi], g.shift (i - 1)⟩
  have h := g.hole
  have hl := g.seven
  have hcl : c l = c 0 := by have := h.per 0; rwa [zero_add] at this
  obtain ⟨i, hi⟩ := g.hw
  obtain ⟨b, b1, b2, b3⟩ := h.window (by omega) 1 i
  rw [hi] at b3
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have nad : ∀ i j, i < j → j < i + l → ¬ (j = i + 1 ∨ j = i + l - 1) → ¬ G.Adj (c i) (c j) :=
    fun i j a b e e' => e ((h.adj i j a b).mp e')
  have c1 : b ≠ 1 := by rintro rfl; exact B.ne (h1.symm.trans b3)
  have c2 : b ≠ 2 := by
    rintro rfl; exact B.nadj (h1 ▸ b3 ▸ ad 1 2 (by omega) (by omega) (by omega))
  have c3 : b ≠ l := by
    rintro rfl; exact B.nadj (h1 ▸ b3 ▸ ad 1 b (by omega) (by omega) (by omega))
  have c4 : b ≠ 3 := by
    rintro rfl
    exact B.far (c 2) (h1 ▸ (ad 1 2 (by omega) (by omega) (by omega)).symm)
      (b3 ▸ ad 2 3 (by omega) (by omega) (by omega))
  have c5 : b ≠ l - 1 := by
    rintro rfl
    exact B.far (c l) (h1 ▸ (ad 1 l (by omega) (by omega) (by omega)).symm)
      (b3 ▸ (ad (l - 1) l (by omega) (by omega) (by omega)).symm)
  obtain ⟨j0, j1, j2, j3⟩ : ∃ j0, 4 ≤ j0 ∧ j0 ≤ l - 2 ∧ b ≠ j0 := by
    by_cases hb : b = 4
    · exact ⟨5, by omega, by omega, by omega⟩
    · exact ⟨4, by omega, by omega, by omega⟩
  have hxw : c j0 ≠ w := by
    rw [← b3]
    rcases lt_or_gt_of_ne j3 with e | e
    · exact (h.ne b j0 (by omega) (by omega)).symm
    · exact h.ne j0 b (by omega) (by omega)
  rcases huniq (c j0) hxw with e | e | ⟨u, u1, uj⟩
  · exact h.ne 1 j0 (by omega) (by omega) (h1.trans e.symm)
  · exact nad 1 j0 (by omega) (by omega) (by omega) (h1 ▸ e)
  · rw [← h1] at u1
    by_cases u2 : G.Adj u (c 2)
    · exact chord B g h1 (by omega) (by omega) b3 j1 j2 j3 u1 u2 uj
    have hn0 : u ≠ c 0 := by
      rintro rfl; exact nad 0 j0 (by omega) (by omega) (by omega) uj
    have hn2 : u ≠ c 2 := by
      rintro rfl; exact nad 2 j0 (by omega) (by omega) (by omega) uj
    have u0 : G.Adj u (c 0) := by
      rcases claw B.conn B.tight (ad 0 1 (by omega) (by omega) (by omega)).symm
        (ad 1 2 (by omega) (by omega) (by omega)) u1.symm (h.ne 0 2 (by omega) (by omega))
        hn0.symm hn2.symm with e | e | e
      · exact (nad 0 2 (by omega) (by omega) (by omega) e).elim
      · exact e.symm
      · exact (u2 e.symm).elim
    have pp : ∀ b, c (2 - (l + 2 - b)) = c b := by
      intro b
      rw [← h.per (2 - (l + 2 - b))]; congr 1; ring
    refine chord B (g.refl 2) (b := l + 2 - b) (j0 := l + 2 - j0) (u := u)
      (by norm_num [h1]) (by omega) (by omega) (by rw [pp, b3]) (by omega) (by omega) (by omega)
      (by norm_num; exact u1) (by norm_num; exact u0) (by rw [pp]; exact uj)
