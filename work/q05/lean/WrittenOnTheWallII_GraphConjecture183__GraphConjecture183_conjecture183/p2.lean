
/-- `c` runs around an induced cycle of length `l`. -/
structure Hole (G : SimpleGraph α) (c : ℤ → α) (l : ℤ) : Prop where
  per : ∀ i, c (i + l) = c i
  ne : ∀ i j, i < j → j < i + l → c i ≠ c j
  adj : ∀ i j, i < j → j < i + l → (G.Adj (c i) (c j) ↔ j = i + 1 ∨ j = i + l - 1)

/-- `p 0, ..., p (m - 1)` is an induced path. -/
def IP (G : SimpleGraph α) (p : ℤ → α) (m : ℤ) : Prop :=
  ∀ i j, 0 ≤ i → i < j → j < m → p i ≠ p j ∧ (G.Adj (p i) (p j) ↔ j = i + 1)

/-- No induced path with `m` vertices contains both `v` and `w`. -/
def NP (G : SimpleGraph α) (v w : α) (m : ℤ) : Prop :=
  ∀ p, IP G p m → (∃ i, 0 ≤ i ∧ i < m ∧ p i = v) → (∃ i, 0 ≤ i ∧ i < m ∧ p i = w) → False

lemma Hole.shift {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} (h : Hole G c l) (k : ℤ) :
    Hole G (fun i => c (i + k)) l := by
  refine ⟨fun i => ?_, fun i j h1 h2 => h.ne _ _ (by omega) (by omega), fun i j h1 h2 => ?_⟩
  · have := h.per (i + k)
    rw [← this]; congr 1; ring
  · have := h.adj (i + k) (j + k) (by omega) (by omega)
    dsimp only
    rw [this]; omega

lemma Hole.refl {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} (h : Hole G c l) (k : ℤ) :
    Hole G (fun i => c (k - i)) l := by
  refine ⟨fun i => ?_, fun i j h1 h2 => (h.ne _ _ (by omega) (by omega)).symm, fun i j h1 h2 => ?_⟩
  · have := h.per (k - (i + l))
    rw [← this]; congr 1; ring
  · have := h.adj (k - j) (k - i) (by omega) (by omega)
    dsimp only
    rw [G.adj_comm, this]; omega

lemma Hole.per_mul {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} (h : Hole G c l) (i : ℤ) (n : ℕ) :
    c (i + l * n) = c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h.per (i + l * n)
    rw [← ih, ← this]; congr 1; push_cast; ring

lemma Hole.window {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} (h : Hole G c l) (hl : 0 < l)
    (k i : ℤ) : ∃ j, k ≤ j ∧ j < k + l ∧ c j = c i := by
  have h1 := Int.emod_nonneg (i - k) hl.ne'
  have h2 := Int.emod_lt_of_pos (i - k) hl
  have h3 := Int.emod_add_mul_ediv (i - k) l
  refine ⟨k + (i - k) % l, by omega, by omega, ?_⟩
  rcases le_total 0 ((i - k) / l) with h0 | h0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    have := h.per_mul (k + (i - k) % l) n
    rw [← this]; congr 1; rw [hn] at h3; linarith
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -((i - k) / l))
    have := h.per_mul i n
    rw [← this]; congr 1
    have : (i - k) / l = -(n : ℤ) := by omega
    rw [this] at h3; linarith

lemma Hole.mk' {G : SimpleGraph α} {q : ℤ → α} {l : ℤ} (hl : 0 < l)
    (h : ∀ i j, 0 ≤ i → i < j → j < l → q i ≠ q j ∧ (G.Adj (q i) (q j) ↔ j = i + 1 ∨ j = i + l - 1)) :
    Hole G (fun i => q (i % l)) l := by
  have main : ∀ i j, i < j → j < i + l → (0 ≤ i % l ∧ i % l < l ∧ 0 ≤ j % l ∧ j % l < l) ∧
      (j % l - i % l = j - i ∨ j % l - i % l = j - i - l) := by
    intro i j h1 h2
    have a1 := Int.emod_nonneg i hl.ne'
    have a2 := Int.emod_lt_of_pos i hl
    have b1 := Int.emod_nonneg j hl.ne'
    have b2 := Int.emod_lt_of_pos j hl
    refine ⟨⟨a1, a2, b1, b2⟩, ?_⟩
    by_cases hc : i % l + (j - i) < l
    · left
      have : j % l = i % l + (j - i) := by
        have e : j = i % l + (j - i) + l * (i / l) := by
          have := Int.emod_add_mul_ediv i l; linarith
        have e2 : j % l = (i % l + (j - i) + l * (i / l)) % l := by rw [← e]
        rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hc]
      omega
    · right
      have : j % l = i % l + (j - i) - l := by
        have e : j = i % l + (j - i) - l + l * (i / l + 1) := by
          have := Int.emod_add_mul_ediv i l; linarith
        have e2 : j % l = (i % l + (j - i) - l + l * (i / l + 1)) % l := by rw [← e]
        rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  refine ⟨fun i => by simp, fun i j h1 h2 => ?_, fun i j h1 h2 => ?_⟩
  · obtain ⟨⟨a1, a2, b1, b2⟩, h3⟩ := main i j h1 h2
    rcases h3 with h3 | h3
    · exact (h _ _ a1 (by omega) b2).1
    · exact (h _ _ b1 (by omega) a2).1.symm
  · obtain ⟨⟨a1, a2, b1, b2⟩, h3⟩ := main i j h1 h2
    dsimp only
    rcases h3 with h3 | h3
    · rw [(h _ _ a1 (by omega) b2).2]; omega
    · rw [G.adj_comm, (h _ _ b1 (by omega) a2).2]; omega

/-- `z` sees exactly the vertices `c i` with `P i`, for `i` in the window from `k` of length `l`. -/
def Sees (G : SimpleGraph α) (c : ℤ → α) (l : ℤ) (z : α) (k : ℤ) (P : ℤ → Prop) : Prop :=
  ∀ i, k ≤ i → i < k + l → z ≠ c i ∧ (G.Adj z (c i) ↔ P i)

/-- A vertex with exactly one neighbour on a hole gives a long path. -/
lemma pend {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} {v w z : α} (h : Hole G c l) (hl : 5 ≤ l)
    (hnp : NP G v w l) (hv : ∃ i, c i = v) (hw : ∃ i, c i = w)
    (hvw : ∀ y, G.Adj y v → G.Adj y w → False) (hne : v ≠ w)
    {k m : ℤ} (hm : m = k - 1 ∨ m = k + 1)
    (hz : ∀ i, k - 1 ≤ i → i < k - 1 + l → z ≠ c i ∧ (i ≠ m → (G.Adj z (c i) ↔ i = k)))
    (h1 : c m ≠ v) (h2 : c m ≠ w) : False := by
  have hz' : ∀ i, k + 1 - l < i → i ≤ k + 1 → z ≠ c i ∧
      (i ≠ m → i ≠ m - l → (G.Adj z (c i) ↔ i = k)) := by
    intro i a b
    by_cases hi : k - 1 ≤ i
    · have := hz i hi (by omega)
      exact ⟨this.1, fun h _ => this.2 h⟩
    · have := hz (i + l) (by omega) (by omega)
      rw [h.per] at this
      refine ⟨this.1, fun _ h => ?_⟩
      rw [this.2 (by omega)]; omega
  rcases hm with rfl | rfl
  · refine hnp (fun i => if i = 0 then z else c (k - 1 + i)) ?_ ?_ ?_
    · intro i j a1 a2 a3
      by_cases hi : i = 0
      · subst hi
        have := hz (k - 1 + j) (by omega) (by omega)
        simp only [if_true, if_neg (by omega : ¬ j = 0)]
        refine ⟨this.1, ?_⟩
        rw [this.2 (by omega)]; omega
      · simp only [if_neg hi, if_neg (by omega : ¬ j = 0)]
        refine ⟨h.ne _ _ (by omega) (by omega), ?_⟩
        rw [h.adj _ _ (by omega) (by omega)]; omega
    · obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) (k - 1) i
      have : j ≠ k - 1 := by rintro rfl; exact h1 b3
      refine ⟨j - (k - 1), by omega, by omega, ?_⟩
      dsimp only
      rw [if_neg (by omega), ← b3]; congr 1; ring
    · obtain ⟨i, rfl⟩ := hw
      obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) (k - 1) i
      have : j ≠ k - 1 := by rintro rfl; exact h2 b3
      refine ⟨j - (k - 1), by omega, by omega, ?_⟩
      dsimp only
      rw [if_neg (by omega), ← b3]; congr 1; ring
  · refine hnp (fun i => if i = 0 then z else c (k + 1 - i)) ?_ ?_ ?_
    · intro i j a1 a2 a3
      by_cases hi : i = 0
      · subst hi
        have := hz' (k + 1 - j) (by omega) (by omega)
        simp only [if_true, if_neg (by omega : ¬ j = 0)]
        refine ⟨this.1, ?_⟩
        rw [this.2 (by omega) (by omega)]; omega
      · simp only [if_neg hi, if_neg (by omega : ¬ j = 0)]
        refine ⟨(h.ne _ _ (by omega) (by omega)).symm, ?_⟩
        rw [G.adj_comm, h.adj _ _ (by omega) (by omega)]; omega
    · obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) (k + 2 - l) i
      have : j ≠ k + 1 := by rintro rfl; exact h1 b3
      refine ⟨k + 1 - j, by omega, by omega, ?_⟩
      dsimp only
      rw [if_neg (by omega), ← b3]; congr 1; ring
    · obtain ⟨i, rfl⟩ := hw
      obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) (k + 2 - l) i
      have : j ≠ k + 1 := by rintro rfl; exact h2 b3
      refine ⟨k + 1 - j, by omega, by omega, ?_⟩
      dsimp only
      rw [if_neg (by omega), ← b3]; congr 1; ring

/-- A vertex cannot have exactly one neighbour on a hole that is as long as possible. -/
lemma no_one {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} {v w z : α} (h : Hole G c l) (hl : 5 ≤ l)
    (hnp : NP G v w l) (hv : ∃ i, c i = v) (hw : ∃ i, c i = w)
    (hvw : ∀ y, G.Adj y v → G.Adj y w → False) (hne : v ≠ w)
    {k : ℤ} (hz : ∀ i, k - 1 ≤ i → i < k - 1 + l → z ≠ c i ∧ (G.Adj z (c i) ↔ i = k)) : False := by
  have a1 : G.Adj (c k) (c (k - 1)) :=
    ((h.adj (k - 1) k (by omega) (by omega)).mpr (by omega)).symm
  have a2 : G.Adj (c k) (c (k + 1)) := (h.adj k (k + 1) (by omega) (by omega)).mpr (by omega)
  have a3 := h.ne (k - 1) (k + 1) (by omega) (by omega)
  by_cases hc : c (k - 1) ≠ v ∧ c (k - 1) ≠ w
  · exact pend h hl hnp hv hw hvw hne (k := k) (Or.inl rfl)
      (fun i b1 b2 => ⟨(hz i b1 b2).1, fun _ => (hz i b1 b2).2⟩) hc.1 hc.2
  · refine pend h hl hnp hv hw hvw hne (k := k) (Or.inr rfl)
      (fun i b1 b2 => ⟨(hz i b1 b2).1, fun _ => (hz i b1 b2).2⟩) ?_ ?_
    · intro e
      by_cases e2 : c (k - 1) = w
      · exact hvw _ (e ▸ a2) (e2 ▸ a1)
      · have : c (k - 1) = v := by by_contra h'; exact hc ⟨h', e2⟩
        exact a3 (this.trans e.symm)
    · intro e
      by_cases e2 : c (k - 1) = v
      · exact hvw _ (e2 ▸ a1) (e ▸ a2)
      · have : c (k - 1) = w := by by_contra h'; exact hc ⟨e2, h'⟩
        exact a3 (this.trans e.symm)

/-- A vertex cannot have exactly two consecutive neighbours on such a hole. -/
lemma no_two {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} {v w z : α} (h : Hole G c l) (hl : 5 ≤ l)
    (hnp : NP G v w l) (hv : ∃ i, c i = v) (hw : ∃ i, c i = w)
    (hvw : ∀ y, G.Adj y v → G.Adj y w → False) (hvw' : ¬ G.Adj v w) (hne : v ≠ w)
    {k : ℤ} (hz : Sees G c l z k (fun i => i = k ∨ i = k + 1)) : False := by
  have a1 : G.Adj (c k) (c (k + 1)) := (h.adj k (k + 1) (by omega) (by omega)).mpr (by omega)
  by_cases hc : c k ≠ v ∧ c k ≠ w
  · refine pend h hl hnp hv hw hvw hne (k := k + 1) (m := k) (Or.inl (by ring)) ?_ hc.1 hc.2
    intro i b1 b2
    have := hz i (by omega) (by omega)
    refine ⟨this.1, fun hi => ?_⟩
    rw [this.2]; omega
  · refine pend h hl hnp hv hw hvw hne (k := k) (m := k + 1) (Or.inr rfl) ?_ ?_ ?_
    · intro i b1 b2
      by_cases hi : i = k - 1
      · subst hi
        have := hz (k - 1 + l) (by omega) (by omega)
        rw [h.per] at this
        refine ⟨this.1, fun hi => ?_⟩
        rw [this.2]; omega
      · have := hz i (by omega) (by omega)
        refine ⟨this.1, fun hi => ?_⟩
        rw [this.2]; omega
    · intro e
      by_cases e2 : c k = w
      · exact hvw' (e ▸ e2 ▸ a1.symm)
      · have : c k = v := by by_contra h'; exact hc ⟨h', e2⟩
        exact a1.ne (this.trans e.symm)
    · intro e
      by_cases e2 : c k = v
      · exact hvw' (e2 ▸ e ▸ a1)
      · have : c k = w := by by_contra h'; exact hc ⟨e2, h'⟩
        exact a1.ne (this.trans e.symm)

/-- The vertices `c a, ..., c b`. -/
def Arc (c : ℤ → α) (a b : ℤ) : Finset α := (Finset.Icc a b).image c

lemma mem_Arc {c : ℤ → α} {a b : ℤ} {x : α} : x ∈ Arc c a b ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ c i = x := by
  simp only [Arc, mem_image, Finset.mem_Icc, and_assoc]

lemma card_Arc {c : ℤ → α} {a b : ℤ} (h : ∀ i j, a ≤ i → i < j → j ≤ b → c i ≠ c j) :
    (Arc c a b).card = (b + 1 - a).toNat := by
  rw [Arc, card_image_of_injOn, Int.card_Icc]
  intro i hi j hj e
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (h i j hi.1 h' hj.2 e).elim
  · exact h'
  · exact (h j i hj.1 h' hi.2 e.symm).elim

lemma cn_Arc {G : SimpleGraph α} {c : ℤ → α} {a b : ℤ}
    (h : ∀ i, a ≤ i → i < b → G.Adj (c i) (c (i + 1))) : Cn G (Arc c a b) := by
  intro f hf
  have key : ∀ n : ℕ, a + n ≤ b → f (c (a + n)) = f (c a) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rw [← ih (by omega), ← add_assoc]
      exact (hf _ (mem_Arc.mpr ⟨a + n, by omega, by omega, rfl⟩) _
        (mem_Arc.mpr ⟨a + n + 1, by omega, by omega, rfl⟩) (h _ (by omega) (by omega))).symm
  have key' : ∀ x ∈ Arc c a b, f x = f (c a) := by
    intro x hx
    obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
    have := key (i - a).toNat (by omega)
    rwa [show a + ((i - a).toNat : ℤ) = i by omega] at this
  intro x hx y hy
  rw [key' x hx, key' y hy]

lemma bip_Arc {G : SimpleGraph α} {c : ℤ → α} {a b : ℤ}
    (h : ∀ i j, a ≤ i → i < j → j ≤ b → c i ≠ c j ∧ (G.Adj (c i) (c j) → (j - i) % 2 = 1)) :
    Bip G (Arc c a b) := by
  classical
  have hinj : ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → c i = c j → i = j := by
    intro i j h1 h2 h3 h4 e
    rcases lt_trichotomy i j with h' | h' | h'
    · exact ((h i j h1 h' h4).1 e).elim
    · exact h'
    · exact ((h j i h3 h' h2).1 e.symm).elim
  have hcol : ∀ i, a ≤ i → i ≤ b →
      ((∃ j, a ≤ j ∧ j ≤ b ∧ c j = c i ∧ j % 2 = 0) ↔ i % 2 = 0) := by
    intro i h1 h2
    constructor
    · rintro ⟨j, h3, h4, e, h5⟩
      rwa [← hinj j i h3 h4 h1 h2 e]
    · exact fun h5 => ⟨i, h1, h2, rfl, h5⟩
  refine ⟨fun v => decide (∃ j, a ≤ j ∧ j ≤ b ∧ c j = v ∧ j % 2 = 0), ?_⟩
  intro u hu v hv huv
  obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hu
  obtain ⟨j, h3, h4, rfl⟩ := mem_Arc.mp hv
  simp only [hcol i h1 h2, hcol j h3 h4]
  rcases lt_trichotomy i j with h' | h' | h'
  · have := (h i j h1 h' h4).2 huv
    intro e
    have := decide_eq_decide.mp e
    omega
  · subst h'; exact (huv.ne rfl).elim
  · have := (h j i h3 h' h2).2 huv.symm
    intro e
    have := decide_eq_decide.mp e
    omega
