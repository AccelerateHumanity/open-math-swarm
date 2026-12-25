
/-- On an even hole, every edge has a vertex that sees exactly its two ends. -/
lemma priv {G : SimpleGraph α} {v w : α} (B : Base G v w) {c : ℤ → α} {l : ℤ}
    (h : Hole G c l) (hl : 5 ≤ l) (hev : l % 2 = 0) (hnp : NP G v w l)
    (hv : ∃ i, c i = v) (hw : ∃ i, c i = w) (k : ℤ) :
    ∃ t, Sees G c l t k (fun i => i = k ∨ i = k + 1) := by
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have hX : ∀ i, k + 2 ≤ i → i ≤ k + l - 1 → c i ∈ Arc c (k + 2) (k + l - 1) :=
    fun i a b => mem_Arc.mpr ⟨i, a, b, rfl⟩
  obtain ⟨z, hz, r, hr, hzr, -⟩ := key B.conn B.tight (X := Arc c (k + 2) (k + l - 1))
    (W := Arc c k (k + l - 1)) ⟨_, hX (k + 2) (by omega) (by omega)⟩
    (cn_Arc fun i a b => ad i (i + 1) (by omega) (by omega) (by omega)) (by
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
      by_cases hi : i = k
      · subst hi
        exact Or.inr ⟨_, hX (i + l - 1) (by omega) (by omega),
          ad i (i + l - 1) (by omega) (by omega) (by omega)⟩
      by_cases hi' : i = k + 1
      · subst hi'
        exact Or.inr ⟨_, hX (k + 2) (by omega) (by omega),
          ad (k + 1) (k + 2) (by omega) (by omega) (by omega)⟩
      exact Or.inl (hX i (by omega) h2))
    (bip_Arc fun i j a1 a2 a3 => ⟨h.ne i j a2 (by omega), fun ha => by
      have := (h.adj i j a2 (by omega)).mp ha
      omega⟩) (by
      have e1 : (Arc c (k + 2) (k + l - 1)).card = (k + l - 1 + 1 - (k + 2)).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      have e2 : (Arc c k (k + l - 1)).card = (k + l - 1 + 1 - k).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      omega) v
  have hn : ∀ i, k + 2 ≤ i → i ≤ k + l - 1 → ¬ G.Adj z (c i) := fun i a b => hz.2 _ (hX i a b)
  have hne : ∀ i, k ≤ i → i < k + l → z ≠ c i := by
    intro i a b e
    subst e
    by_cases hi : i = k
    · subst hi
      exact hn (i + l - 1) (by omega) (by omega) (ad i (i + l - 1) (by omega) (by omega) (by omega))
    by_cases hi' : i = k + 1
    · subst hi'
      exact hn (k + 2) (by omega) (by omega) (ad (k + 1) (k + 2) (by omega) (by omega) (by omega))
    exact hz.1 (hX i (by omega) (by omega))
  by_cases p : G.Adj z (c k) <;> by_cases q : G.Adj z (c (k + 1))
  · refine ⟨z, fun i a b => ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩⟩
    · by_contra hc
      exact hn i (by omega) (by omega) e
    · rcases e with rfl | rfl <;> assumption
  · exfalso
    refine no_one h hl hnp hv hw B.far B.ne (z := z) (k := k) ?_
    intro i a b
    by_cases hi : i = k - 1
    · subst hi
      rw [← h.per]
      refine ⟨hne _ (by omega) (by omega), ⟨fun e => ?_, fun e => by omega⟩⟩
      exact (hn _ (by omega) (by omega) e).elim
    refine ⟨hne i (by omega) (by omega), ⟨fun e => ?_, fun e => e ▸ p⟩⟩
    by_contra hc
    by_cases hi' : i = k + 1
    · subst hi'; exact q e
    exact hn i (by omega) (by omega) e
  · exfalso
    refine no_one h hl hnp hv hw B.far B.ne (z := z) (k := k + 1) ?_
    intro i a b
    refine ⟨hne i (by omega) (by omega), ⟨fun e => ?_, fun e => e ▸ q⟩⟩
    by_contra hc
    by_cases hi' : i = k
    · subst hi'; exact p e
    exact hn i (by omega) (by omega) e
  · exfalso
    obtain ⟨i, a, b, rfl⟩ := mem_Arc.mp hr
    by_cases hi : i = k
    · subst hi; exact p hzr
    by_cases hi' : i = k + 1
    · subst hi'; exact q hzr
    exact hn i (by omega) b hzr

/-- An induced path through `v` and `w` with `m` vertices. -/
def HasP (G : SimpleGraph α) (v w : α) (m : ℕ) : Prop :=
  ∃ p, IP G p m ∧ (∃ i, 0 ≤ i ∧ i < (m : ℤ) ∧ p i = v) ∧ (∃ i, 0 ≤ i ∧ i < (m : ℤ) ∧ p i = w)

lemma hasP_le {G : SimpleGraph α} {v w : α} {m : ℕ} (h : HasP G v w m) :
    m ≤ Fintype.card α := by
  obtain ⟨p, hp, -⟩ := h
  have := card_Arc (c := p) (a := 0) (b := m - 1) (fun i j a1 a2 a3 => (hp i j a1 a2 (by omega)).1)
  have h2 := card_le_univ (Arc p 0 (m - 1))
  omega

/-- A longest induced path through `v` and `w` closes up to an odd hole. -/
lemma exists_good {G : SimpleGraph α} {v w : α} (B : Base G v w) (h4 : HasP G v w 4)
    (hlen : ∀ c l, Hole G c l → (∃ i, c i = v) → (∃ i, c i = w) → l % 2 = 1 → 5 ≤ l → 7 ≤ l) :
    ∃ c l, Good G v w c l := by
  classical
  obtain ⟨m, hm4, hm, hmax⟩ : ∃ m, 4 ≤ m ∧ HasP G v w m ∧ ∀ n, m < n → ¬ HasP G v w n := by
    refine ⟨Nat.findGreatest (HasP G v w) (Fintype.card α), Nat.le_findGreatest (hasP_le h4) h4,
      Nat.findGreatest_spec (hasP_le h4) h4, fun n h1 h2 => ?_⟩
    exact Nat.findGreatest_is_greatest h1 (hasP_le h2) h2
  have hNP : ∀ l : ℤ, (m : ℤ) < l → NP G v w l := by
    intro l hl p h1 h2 h3
    have e : ((l.toNat : ℕ) : ℤ) = l := by omega
    exact hmax l.toNat (by omega) ⟨p, by rwa [e], by rwa [e], by rwa [e]⟩
  obtain ⟨p, hp, hv, hw⟩ := hm
  have hX : ∀ i, 1 ≤ i → i ≤ (m : ℤ) - 2 → p i ∈ Arc p 1 (m - 2) :=
    fun i a b => mem_Arc.mpr ⟨i, a, b, rfl⟩
  obtain ⟨z, hz, r, hr, hzr, -⟩ := key B.conn B.tight (X := Arc p 1 (m - 2))
    (W := Arc p 0 (m - 1)) ⟨_, hX 1 (by omega) (by omega)⟩
    (cn_Arc fun i a b => (hp i (i + 1) (by omega) (by omega) (by omega)).2.mpr rfl) (by
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
      by_cases hi : i = 0
      · subst hi
        exact Or.inr ⟨_, hX 1 (by omega) (by omega),
          (hp 0 1 (by omega) (by omega) (by omega)).2.mpr rfl⟩
      by_cases hi' : i = m - 1
      · subst hi'
        exact Or.inr ⟨_, hX (m - 2) (by omega) (by omega),
          ((hp (m - 2) (m - 1) (by omega) (by omega) (by omega)).2.mpr (by ring)).symm⟩
      exact Or.inl (hX i (by omega) (by omega)))
    (bip_Arc fun i j a1 a2 a3 => ⟨(hp i j a1 a2 (by omega)).1, fun ha => by
      have := (hp i j a1 a2 (by omega)).2.mp ha
      omega⟩) (by
      have e1 : (Arc p 1 (m - 2)).card = ((m : ℤ) - 2 + 1 - 1).toNat :=
        card_Arc fun i j a1 a2 a3 => (hp i j (by omega) a2 (by omega)).1
      have e2 : (Arc p 0 (m - 1)).card = ((m : ℤ) - 1 + 1 - 0).toNat :=
        card_Arc fun i j a1 a2 a3 => (hp i j (by omega) a2 (by omega)).1
      omega) v
  have hn : ∀ i, 1 ≤ i → i ≤ (m : ℤ) - 2 → ¬ G.Adj z (p i) := fun i a b => hz.2 _ (hX i a b)
  have hne : ∀ i, 0 ≤ i → i < (m : ℤ) → z ≠ p i := by
    intro i a b e
    subst e
    by_cases hi : i = 0
    · subst hi
      exact hn 1 (by omega) (by omega) ((hp 0 1 (by omega) (by omega) (by omega)).2.mpr rfl)
    by_cases hi' : i = m - 1
    · subst hi'
      exact hn (m - 2) (by omega) (by omega)
        ((hp (m - 2) (m - 1) (by omega) (by omega) (by omega)).2.mpr (by ring)).symm
    exact hz.1 (hX i (by omega) (by omega))
  have hboth : G.Adj z (p 0) ∧ G.Adj z (p (m - 1)) := by
    have hor : G.Adj z (p 0) ∨ G.Adj z (p (m - 1)) := by
      obtain ⟨i, a, b, rfl⟩ := mem_Arc.mp hr
      by_cases hi : i = 0
      · subst hi; exact Or.inl hzr
      by_cases hi' : i = m - 1
      · subst hi'; exact Or.inr hzr
      exact (hn i (by omega) (by omega) hzr).elim
    by_contra hc
    by_cases q : G.Adj z (p 0)
    · have q' : ¬ G.Adj z (p (m - 1)) := fun h => hc ⟨q, h⟩
      refine hNP (m + 1) (by omega) (fun i => if i = 0 then z else p (i - 1)) ?_ ?_ ?_
      · intro i j a1 a2 a3
        by_cases hi : i = 0
        · subst hi
          simp only [ite_true, if_neg (by omega : ¬ j = 0)]
          refine ⟨hne _ (by omega) (by omega), ⟨fun e => ?_, fun e => ?_⟩⟩
          · by_contra hj
            by_cases hj' : j = m
            · subst hj'; exact q' e
            exact hn (j - 1) (by omega) (by omega) e
          · subst e; simpa using q
        · simp only [if_neg hi, if_neg (by omega : ¬ j = 0)]
          have := hp (i - 1) (j - 1) (by omega) (by omega) (by omega)
          refine ⟨this.1, ?_⟩
          rw [this.2]; omega
      · obtain ⟨i, a, b, e⟩ := hv
        exact ⟨i + 1, by omega, by omega, by rw [if_neg (by omega), ← e]; congr 1; ring⟩
      · obtain ⟨i, a, b, e⟩ := hw
        exact ⟨i + 1, by omega, by omega, by rw [if_neg (by omega), ← e]; congr 1; ring⟩
    · have q' := hor.resolve_left q
      refine hNP (m + 1) (by omega) (fun i => if i = m then z else p i) ?_ ?_ ?_
      · intro i j a1 a2 a3
        by_cases hj : j = m
        · simp only [if_pos hj, if_neg (by omega : ¬ i = m)]
          refine ⟨(hne _ (by omega) (by omega)).symm, ⟨fun e => ?_, fun e => ?_⟩⟩
          · by_contra hi
            by_cases hi' : i = 0
            · subst hi'; exact q e.symm
            exact hn i (by omega) (by omega) e.symm
          · have : i = m - 1 := by omega
            subst this; exact q'.symm
        · simp only [if_neg hj, if_neg (by omega : ¬ i = m)]
          exact hp i j (by omega) (by omega) (by omega)
      · obtain ⟨i, a, b, e⟩ := hv
        exact ⟨i, by omega, by omega, by rw [if_neg (by omega), ← e]⟩
      · obtain ⟨i, a, b, e⟩ := hw
        exact ⟨i, by omega, by omega, by rw [if_neg (by omega), ← e]⟩
  obtain ⟨c, hc, hcv, hcw⟩ : ∃ c, Hole G c (m + 1) ∧ (∃ i, c i = v) ∧ (∃ i, c i = w) := by
    refine ⟨_, Hole.mk' (q := fun i => if i = m then z else p i) (l := m + 1) (by omega) ?_, ?_, ?_⟩
    · intro i j a1 a2 a3
      by_cases hj : j = m
      · simp only [if_pos hj, if_neg (by omega : ¬ i = m)]
        refine ⟨(hne _ (by omega) (by omega)).symm, ⟨fun e => ?_, fun e => ?_⟩⟩
        · by_contra hi
          exact hn i (by omega) (by omega) e.symm
        · by_cases hi : i = 0
          · subst hi; exact hboth.1.symm
          · have : i = m - 1 := by omega
            subst this; exact hboth.2.symm
      · simp only [if_neg hj, if_neg (by omega : ¬ i = m)]
        have := hp i j (by omega) (by omega) (by omega)
        refine ⟨this.1, ?_⟩
        rw [this.2]; omega
    · obtain ⟨i, a, b, e⟩ := hv
      refine ⟨i, ?_⟩
      simp only [Int.emod_eq_of_lt a (by omega : i < (m : ℤ) + 1)]
      rw [if_neg (by omega), e]
    · obtain ⟨i, a, b, e⟩ := hw
      refine ⟨i, ?_⟩
      simp only [Int.emod_eq_of_lt a (by omega : i < (m : ℤ) + 1)]
      rw [if_neg (by omega), e]
  by_cases hpar : (m : ℤ) % 2 = 0
  · exact ⟨c, m + 1, hc, hlen c _ hc hcv hcw (by omega) (by omega), hNP _ (by omega), hcv, hcw⟩
  -- the closed path is an even hole
  obtain ⟨c, hc1, hc, hcw⟩ : ∃ c : ℤ → α, c 1 = v ∧ Hole G c (m + 1) ∧ ∃ i, c i = w := by
    obtain ⟨i, hi⟩ := hcv
    obtain ⟨j, hj⟩ := hcw
    exact ⟨_, by simp [hi], hc.shift (i - 1), j - (i - 1), by simp [hj]⟩
  have hcv : ∃ i, c i = v := ⟨1, hc1⟩
  have a12 : G.Adj (c 1) (c 2) := (hc.adj 1 2 (by omega) (by omega)).mpr (by omega)
  have hv2 : c 2 ≠ v := fun e => a12.ne (hc1.trans e.symm)
  have hw2 : c 2 ≠ w := fun e => B.nadj (hc1 ▸ e ▸ a12)
  obtain ⟨t1, ht1⟩ := priv B hc (by omega) (by omega) (hNP _ (by omega)) hcv hcw 1
  obtain ⟨t2, ht2⟩ := priv B hc (by omega) (by omega) (hNP _ (by omega)) hcv hcw 2
  have hS1 : ∀ i, 3 ≤ i → i ≤ (m : ℤ) + 2 → t1 ≠ c i ∧ (G.Adj t1 (c i) ↔ i = m + 2) := by
    intro i a b
    by_cases hi : i = m + 2
    · have := ht1 1 (by omega) (by omega)
      rw [← hc.per 1, show (1 : ℤ) + (m + 1) = m + 2 by ring] at this
      subst hi
      refine ⟨this.1, ?_⟩
      rw [this.2]; omega
    · have := ht1 i (by omega) (by omega)
      refine ⟨this.1, ?_⟩
      rw [this.2]; omega
  have hS2 : ∀ i, 3 ≤ i → i ≤ (m : ℤ) + 2 → t2 ≠ c i ∧ (G.Adj t2 (c i) ↔ i = 3) := by
    intro i a b
    have := ht2 i (by omega) (by omega)
    refine ⟨this.1, ?_⟩
    rw [this.2]; omega
  have h12 : t1 ≠ t2 := by
    rintro rfl
    have := (hS1 3 (by omega) (by omega)).2.mp ((hS2 3 (by omega) (by omega)).2.mpr rfl)
    omega
  -- the sequence t2, c 3, ..., c (m + 2) = c 1, t1
  let q : ℤ → α := fun i => if i = 0 then t2 else if i = m + 1 then t1 else c (i + 2)
  have q0 : q 0 = t2 := by simp [q]
  have q1 : q (m + 1) = t1 := by
    simp only [q]
    rw [if_neg (by omega)]; simp
  have qi : ∀ i, i ≠ 0 → i ≠ (m : ℤ) + 1 → q i = c (i + 2) := by
    intro i a b
    simp only [q]
    rw [if_neg a, if_neg b]
  have hqne : ∀ i j, 0 ≤ i → i < j → j < (m : ℤ) + 2 → q i ≠ q j ∧
      ((i = 0 ∧ j = m + 1) ∨ (G.Adj (q i) (q j) ↔ j = i + 1)) := by
    intro i j a1 a2 a3
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = m + 1
      · subst hj; rw [q0, q1]; exact ⟨h12.symm, Or.inl ⟨rfl, rfl⟩⟩
      · rw [q0, qi j (by omega) hj]
        have := hS2 (j + 2) (by omega) (by omega)
        refine ⟨this.1, Or.inr ?_⟩
        rw [this.2]; omega
    · rw [qi i hi (by omega)]
      by_cases hj : j = m + 1
      · subst hj; rw [q1]
        have := hS1 (i + 2) (by omega) (by omega)
        refine ⟨this.1.symm, Or.inr ?_⟩
        rw [G.adj_comm, this.2]; omega
      · rw [qi j (by omega) hj]
        refine ⟨hc.ne _ _ (by omega) (by omega), Or.inr ?_⟩
        rw [hc.adj _ _ (by omega) (by omega)]; omega
  have hqmem : ∀ x, (∃ i, c i = x) → c 2 ≠ x → ∃ i, 0 ≤ i ∧ i < (m : ℤ) + 2 ∧ q i = x := by
    rintro x ⟨i, rfl⟩ hx
    obtain ⟨j, b1, b2, b3⟩ := hc.window (by omega) 2 i
    have : j ≠ 2 := by rintro rfl; exact hx b3
    refine ⟨j - 2, by omega, by omega, ?_⟩
    rw [qi _ (by omega) (by omega), ← b3]; congr 1; ring
  by_cases ha : G.Adj t2 t1
  · have hH : Hole G (fun i => q (i % (m + 2))) (m + 2) := by
      refine Hole.mk' (by omega) ?_
      intro i j a1 a2 a3
      obtain ⟨e1, e2⟩ := hqne i j a1 a2 a3
      refine ⟨e1, ?_⟩
      rcases e2 with ⟨rfl, rfl⟩ | e2
      · rw [q0, q1]
        exact ⟨fun _ => by omega, fun _ => ha⟩
      · by_cases hh : i = 0 ∧ j = m + 1
        · obtain ⟨rfl, rfl⟩ := hh
          rw [q0, q1]
          exact ⟨fun _ => by omega, fun _ => ha⟩
        rw [e2]; omega
    have mm : ∀ x, (∃ i, c i = x) → c 2 ≠ x → ∃ i, q (i % ((m : ℤ) + 2)) = x := by
      intro x h1 h2
      obtain ⟨i, a, b, e⟩ := hqmem x h1 h2
      exact ⟨i, by rw [Int.emod_eq_of_lt a b, e]⟩
    have m1 := mm v hcv hv2
    have m2 := mm w hcw hw2
    exact ⟨_, _, hH, hlen _ _ hH m1 m2 (by omega) (by omega), hNP _ (by omega), m1, m2⟩
  · exfalso
    refine hNP (m + 2) (by omega) q ?_ (hqmem v hcv hv2) (hqmem w hcw hw2)
    intro i j a1 a2 a3
    obtain ⟨e1, e2⟩ := hqne i j a1 a2 a3
    refine ⟨e1, ?_⟩
    rcases e2 with ⟨rfl, rfl⟩ | e2
    · rw [q0, q1]
      exact ⟨fun h => (ha h).elim, fun _ => by omega⟩
    · exact e2

/-- Main case: `w` is the only vertex at distance at least three from `v`. -/
lemma unique_far {G : SimpleGraph α} {v w : α} (B : Base G v w)
    (huniq : ∀ x, x ≠ w → x = v ∨ G.Adj v x ∨ ∃ y, G.Adj y v ∧ G.Adj y x) : False := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, G.Adj w s := by
    by_contra hc
    push Not at hc
    have := B.conn (fun x => if x = w then 1 else 0) (by
      intro x _ y _ hxy
      have h1 : x ≠ w := fun e => hc y (e ▸ hxy)
      have h2 : y ≠ w := fun e => hc x (e ▸ hxy.symm)
      simp [h1, h2]) v (mem_univ _) w (mem_univ _)
    simp [B.ne] at this
  have hsv : s ≠ v := fun e => B.nadj (e ▸ hs.symm)
  have hsv' : ¬ G.Adj v s := fun e => B.far s e.symm hs.symm
  obtain ⟨a, a1, a2⟩ := ((huniq s hs.ne').resolve_left hsv).resolve_left hsv'
  have haw : ¬ G.Adj a w := fun e => B.far a a1 e
  have haw' : a ≠ w := fun e => B.nadj (e ▸ a1.symm)
  have h4 : HasP G v w 4 := by
    refine ⟨fun i => if i = 0 then v else if i = 1 then a else if i = 2 then s else w, ?_,
      ⟨0, by omega, by norm_num, by simp⟩, ⟨3, by omega, by norm_num, by simp⟩⟩
    intro i j b1 b2 b3
    norm_num at b3
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · simp [a1.symm, a1.ne']
      · simp [hsv', hsv.symm]
      · simp [B.nadj, B.ne]
    · obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
      · simp [a2, a2.ne]
      · simp [haw, haw']
    · obtain rfl : j = 3 := by omega
      simp [hs.symm, hs.ne']
  obtain ⟨c, l, g⟩ := exists_good B h4 (by
    intro c l h hv hw hodd hl
    by_contra hc
    obtain rfl : l = 5 := by omega
    obtain ⟨i, hi⟩ := hv
    obtain ⟨i', hi'⟩ := hw
    obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) i i'
    rw [hi'] at b3
    have ad : ∀ i j, i < j → j < i + 5 → (j = i + 1 ∨ j = i + 5 - 1) → G.Adj (c i) (c j) :=
      fun i j a b e => (h.adj i j a b).mpr e
    obtain e | e | e | e | e : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by omega
    · subst e; exact B.ne (hi.symm.trans b3)
    · subst e; exact B.nadj (hi ▸ b3 ▸ ad _ _ (by omega) (by omega) (by omega))
    · subst e
      exact B.far (c (i + 1)) (hi ▸ (ad i (i + 1) (by omega) (by omega) (by omega)).symm)
        (b3 ▸ ad (i + 1) (i + 2) (by omega) (by omega) (by omega))
    · subst e
      exact B.far (c (i + 4)) (hi ▸ (ad i (i + 4) (by omega) (by omega) (by omega)).symm)
        (b3 ▸ (ad (i + 3) (i + 4) (by omega) (by omega) (by omega)).symm)
    · subst e; exact B.nadj (hi ▸ b3 ▸ ad _ _ (by omega) (by omega) (by omega)))
  exact no_good B huniq g

/-- A leaf at the end of an induced path `y, q, p, w` is impossible in a tight graph. -/
lemma leaf {G : SimpleGraph α} (hG : Cn G univ) (hT : Tight G) {y q p w : α}
    (h1 : G.Adj y q) (h2 : G.Adj q p) (h3 : G.Adj p w) (n1 : ¬ G.Adj y p) (n2 : ¬ G.Adj y w)
    (n3 : ¬ G.Adj q w) (hyp : y ≠ p) (hyw : y ≠ w) (hqw : q ≠ w)
    (hw : ∀ z, G.Adj w z → z = p) : False := by
  classical
  obtain ⟨z, hz, r, hr, hzr, hry⟩ := key hG hT (X := {q, p}) (W := {y, q, p, w}) ⟨q, by simp⟩ (by
      intro f hf a ha b hb
      have e := hf q (by simp) p (by simp) h2
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [e]) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨q, by simp, h1⟩
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p, by simp, h3.symm⟩) (by
      have n1' : ¬ G.Adj p y := fun h => n1 h.symm
      have n2' : ¬ G.Adj w y := fun h => n2 h.symm
      have n3' : ¬ G.Adj w q := fun h => n3 h.symm
      refine ⟨fun x => decide (x = y ∨ x = p), ?_⟩
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first
        | exact (hab.ne rfl).elim
        | exact (n1 hab).elim
        | exact (n2 hab).elim
        | exact (n3 hab).elim
        | exact (n1' hab).elim
        | exact (n2' hab).elim
        | exact (n3' hab).elim
        | simp [h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne', hyw.symm, hqw]) (by
      rw [card_pair h2.ne, card_insert_of_notMem (by simp [h1.ne, hyp, hyw]),
        card_insert_of_notMem (by simp [h2.ne, hqw]), card_pair h3.ne]) y
  have z1 : ¬ G.Adj z q := hz.2 q (by simp)
  have z2 : ¬ G.Adj z p := hz.2 p (by simp)
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hry rfl
  · exact z1 hzr
  · exact z2 hzr
  · exact hz.1 (by rw [hw z hzr.symm]; simp)
