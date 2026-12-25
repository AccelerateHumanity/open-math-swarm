
/-! ### Edge number `2` modulo `3` -/

theorem win_rev {V : Type} {m : ℕ} {f : ℕ → V} {s t : ℕ} (x u y w : ℕ)
    (hx : f x = f u) (hy : f y = f w) (a b X Y U W : ℕ)
    (h : a < b ∧ b < m ∧ X < m ∧ Y < m ∧ U < m ∧ W < m ∧ (b + m) % 3 = a % 3 ∧
      ((X ≤ a ∧ X % 3 = (a + 1) % 3) ∨ (a < X ∧ X ≤ b ∧ X % 3 = a % 3) ∨ (b < X ∧ X % 3 = (a + 1 + m) % 3)) ∧
      ((Y ≤ a ∧ Y % 3 = (a + m) % 3) ∨ (a < Y ∧ Y ≤ b ∧ Y % 3 = (b + 1) % 3) ∨ (b < Y ∧ Y % 3 = b % 3)) ∧
      (U = a ∨ U = a + 1 ∨ (a + 1 = m ∧ U = 0)) ∧ (W = b ∨ W = b + 1 ∨ (b + 1 = m ∧ W = 0)))
    (h1 : (s ≤ x ∧ x ≤ t ∧ X + x = s + t) ∨ ((x < s ∨ t < x) ∧ X = x))
    (h2 : (s ≤ u ∧ u ≤ t ∧ U + u = s + t) ∨ ((u < s ∨ t < u) ∧ U = u))
    (h3 : (s ≤ y ∧ y ≤ t ∧ Y + y = s + t) ∨ ((y < s ∨ t < y) ∧ Y = y))
    (h4 : (s ≤ w ∧ w ≤ t ∧ W + w = s + t) ∨ ((w < s ∨ t < w) ∧ W = w)) : Win m (rev m s t f) := by
  refine ⟨a, b, X, Y, U, W, h, ?_, ?_⟩
  · rw [rev_at h.2.2.1 h1, rev_at h.2.2.2.2.1 h2, hx]
  · rw [rev_at h.2.2.2.1 h3, rev_at h.2.2.2.2.2.1 h4, hy]

/-- The tour, or the tour with one arc reversed, has a colouring with two reversals. -/
def Win' {V : Type} (m : ℕ) (f : ℕ → V) : Prop :=
  Win m f ∨ ∃ s t, s < t ∧ t < m ∧ f s = f t ∧ Win m (rev m s t f)

/-- `m = 2 mod 3`, `D = 0 mod 3`: the positions `1`, `2` inside the arc `0..D` suffice. -/
theorem core_D0 {V : Type} {m : ℕ} {f : ℕ → V} (hm : m % 3 = 2) (D p1 : ℕ) (hD : D % 3 = 0) (hD3 : 3 ≤ D)
    (h0 : f 0 = f D) (h1 : f 1 = f p1) (d1 : D < p1) (e1 : p1 < m) : Win' m f := by
  have c : p1 % 3 = 0 ∨ p1 % 3 = 1 ∨ p1 % 3 = 2 := by omega
  rcases c with c | c | c
  · exact Or.inl ⟨D - 1, p1, 0, 1, D, p1, by omega, h0, h1⟩
  · exact Or.inl ⟨0, 1, D, p1, 0, 1, by omega, h0.symm, h1.symm⟩
  · exact Or.inr ⟨0, D, by omega, by omega, h0,
      win_rev 0 D 1 p1 h0 h1 0 (p1 - 1) D (D - 1) 0 p1 (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- `m = 2 mod 3`, `D = 1 mod 3`: the positions `1`, `3` inside the arc `0..D` suffice. -/
theorem core_D1 {V : Type} {m : ℕ} {f : ℕ → V} (hm : m % 3 = 2) (D p1 p3 : ℕ) (hD : D % 3 = 1) (hD3 : 4 ≤ D)
    (h0 : f 0 = f D) (h1 : f 1 = f p1) (h3 : f 3 = f p3) (d1 : D < p1) (e1 : p1 < m) (d3 : D < p3) (e3 : p3 < m)
    (hne : p1 ≠ p3) : Win' m f := by
  have c : p1 % 3 = 0 ∨ p1 % 3 = 1 ∨ p1 % 3 = 2 := by omega
  have c' : p3 % 3 = 0 ∨ p3 % 3 = 1 ∨ p3 % 3 = 2 := by omega
  rcases c with c | c | c
  · -- reverse the arc 1..p1
    exact Or.inr ⟨1, p1, by omega, by omega, h1,
      win_rev 0 D p1 1 h0 h1.symm (p1 + 1 - D - 1) p1 0 1 (p1 + 1 - D) p1
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · rcases c' with c' | c' | c'
    · exact Or.inl ⟨1, p3 - 1, p1, 3, 1, p3, by omega, h1.symm, h3⟩
    · rcases Nat.lt_or_gt_of_ne hne with o | o
      · exact Or.inr ⟨1, p1, by omega, by omega, h1,
          win_rev p1 1 3 p3 h1.symm h3 (p1 - 1) p3 1 (p1 + 1 - 3) p1 p3
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inr ⟨3, p3, by omega, by omega, h3,
          win_rev D 0 p1 1 h0.symm h1.symm 0 1 (3 + p3 - D) p1 0 1
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact Or.inl ⟨1, p3, p1, 3, 1, p3, by omega, h1.symm, h3⟩
  · rcases c' with c' | c' | c'
    · exact Or.inr ⟨0, D, by omega, by omega, h0,
        win_rev p1 1 3 p3 h1.symm h3 (D - 1 - 1) p3 p1 (D - 3) (D - 1) p3
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact Or.inr ⟨0, D, by omega, by omega, h0,
        win_rev p3 3 1 p1 h3.symm h1 (D - 3) p1 p3 (D - 1) (D - 3) p1
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · rcases Nat.lt_or_gt_of_ne hne with o | o
      · exact Or.inr ⟨3, p3, by omega, by omega, h3,
          win_rev 3 p3 1 p1 h3 h1 2 (3 + p3 - p1) p3 1 3 (3 + p3 - p1)
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inr ⟨1, p1, by omega, by omega, h1,
          win_rev p3 3 D 0 h3.symm h0.symm (p1 + 1 - 3) (m - 1) (p1 + 1 - p3) (p1 + 1 - D) (p1 + 1 - 3) 0
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- `m = 2 mod 3`, `D = 2 mod 3`: the positions `2`, `3` inside the arc `0..D` suffice. -/
theorem core_D2 {V : Type} {m : ℕ} {f : ℕ → V} (hm : m % 3 = 2) (D p2 p3 : ℕ) (hD : D % 3 = 2) (hD3 : 5 ≤ D)
    (h0 : f 0 = f D) (h2 : f 2 = f p2) (h3 : f 3 = f p3) (d2 : D < p2) (e2 : p2 < m) (d3 : D < p3) (e3 : p3 < m)
    (hne : p2 ≠ p3) : Win' m f := by
  have c : p2 % 3 = 0 ∨ p2 % 3 = 1 ∨ p2 % 3 = 2 := by omega
  have c' : p3 % 3 = 0 ∨ p3 % 3 = 1 ∨ p3 % 3 = 2 := by omega
  rcases c with c | c | c
  · exact Or.inr ⟨0, D, by omega, by omega, h0,
      win_rev p2 2 0 D h2.symm h0 (D - 2) (m - 1) p2 D (D - 2) 0
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · exact Or.inl ⟨1, D, p2, 0, 2, D, by omega, h2.symm, h0⟩
  · rcases c' with c' | c' | c'
    · exact Or.inl ⟨2, 3, p2, p3, 2, 3, by omega, h2.symm, h3.symm⟩
    · exact Or.inr ⟨0, D, by omega, by omega, h0,
        win_rev p3 3 D 0 h3.symm h0.symm (D - 3 - 1) D p3 0 (D - 3) D
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · rcases Nat.lt_or_gt_of_ne hne with o | o
      · exact Or.inl ⟨p2 - 1, p3, 2, 3, p2, p3, by omega, h2, h3⟩
      · exact Or.inr ⟨0, D, by omega, by omega, h0,
          win_rev 3 p3 2 p2 h3 h2 (p3 - 1) p2 (D - 3) (D - 2) p3 p2
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-! ### Arcs -/

/-- `s..s+D` is a closed arc of the tour none of whose inner positions is a single visit. -/
def Arc {V : Type} (m : ℕ) (f : ℕ → V) (s D : ℕ) : Prop :=
  0 < D ∧ D < m ∧ f s = f (s + D) ∧ ∀ j, s < j → j < s + D → ¬ Single m f j

/-- If there is an arc, then after a rotation there is one, `0..D`, all of whose inner positions have
all their other visits, and at least one, outside the arc. -/
theorem exists_min_arc {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (h3 : 3 ≤ m)
    (ha : ∃ s D, Arc m f s D) : ∃ s D, 3 ≤ D ∧ D < m ∧ f (0 + s) = f (D + s) ∧
      (∀ j, 0 < j → j < D → ∃ p, D < p ∧ p < m ∧ f (j + s) = f (p + s)) ∧
      (∀ j x, 0 < j → j < D → 0 ≤ x → x ≤ D → f (j + s) = f (x + s) → x = j) := by
  classical
  have hex : ∃ D, ∃ s, Arc m f s D := by obtain ⟨s, D, h⟩ := ha; exact ⟨D, s, h⟩
  obtain ⟨s, h0, hDm, e, hin⟩ := Nat.find_spec hex
  have hmin : ∀ D' < Nat.find hex, ∀ s', ¬ Arc m f s' D' := fun D' hD' s' h' => Nat.find_min hex hD' ⟨s', h'⟩
  generalize Nat.find hex = D at *
  have hno : ∀ i x, s ≤ i → i < x → x ≤ s + D → x - i < D → f i ≠ f x := by
    intro i x hi hx hxD hlt e'
    refine hmin (x - i) hlt i ⟨by omega, by omega, ?_, fun j hj hj' => hin j (by omega) (by omega)⟩
    have : i + (x - i) = x := by omega
    rw [this, e']
  have hinj : ∀ j x, 0 < j → j < D → 0 ≤ x → x ≤ D → f (j + s) = f (x + s) → x = j := by
    intro j x hj hj' _ hx e'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with o | o
    · exact hno (x + s) (j + s) (by omega) (by omega) (by omega) (by omega) e'.symm
    · exact hno (j + s) (x + s) (by omega) (by omega) (by omega) (by omega) e'
  have hD3 : 3 ≤ D := by
    by_contra hlt
    have : D = 1 ∨ D = 2 := by omega
    rcases this with rfl | rfl
    · exact h.ne1 s e
    · exact h.ne2 s e
  refine ⟨s, D, hD3, hDm, by rw [Nat.zero_add, Nat.add_comm D s, e], ?_, hinj⟩
  intro j hj hj'
  have hs := hin (s + j) (by omega) (by omega)
  unfold Single at hs
  push Not at hs
  obtain ⟨x, hx, hne⟩ := hs
  -- the representative of `x` in `[s, s + m)`
  obtain ⟨p, hp, hp2⟩ := rep h.per (by omega) s x
  refine ⟨p, ?_, hp, by rw [hp2.1, hx, Nat.add_comm]⟩
  by_contra hle
  have := hinj j p hj hj' (by omega) (by omega) (by rw [hp2.1, hx, Nat.add_comm])
  subst this
  exact hne (by rw [← hp2.2, Nat.add_comm])

theorem case_two {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (hm : m % 3 = 2) : ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  have hm3 : 3 ≤ m := by
    have h2 := h.two
    by_contra hlt
    have : m = 2 := by omega
    subst this
    exact h.ne2 0 (h.per 0).symm
  have hsing : ∀ s p, Single m f (p + s) → Single m (fun j => f (j + s)) p := by
    intro s p hp x hx
    exact Nat.ModEq.add_right_cancel' s (hp (x + s) hx)
  by_cases h2 : ∃ q c, 2 ≤ c ∧ c + 2 ≤ m ∧ Single m f q ∧ Single m f (q + c)
  · obtain ⟨q, c, c1, c2, s1, s2⟩ := h2
    exact good_two_single (h.shift q) hm (hsing q 0 (by simpa using s1)) c c1 c2
      (hsing q c (by rwa [Nat.add_comm]))
  · have harc : ∃ s D, Arc m f s D := by
      -- choose `q` such that no position in `q+2, ..., q+m-1` is single
      obtain ⟨q, hq⟩ : ∃ q, ∀ c, 2 ≤ c → c < m → ¬ Single m f (q + c) := by
        by_cases hs : ∃ q, Single m f q
        · obtain ⟨q, hq⟩ := hs
          by_cases hs' : Single m f (q + (m - 1))
          · -- `q - 1` is single as well
            refine ⟨q + (m - 1), fun c c1 c2 hc => ?_⟩
            by_cases c3 : c + 2 ≤ m
            · exact h2 ⟨q + (m - 1), c, c1, c3, hs', hc⟩
            · refine h2 ⟨q, c - 1, by omega, by omega, hq, ?_⟩
              intro x hx
              have e : q + (m - 1) + c = q + (c - 1) + m := by omega
              have := hc x (by rw [hx, e, h.per])
              rw [this, e, Nat.add_mod_right]
          · refine ⟨q, fun c c1 c2 hc => ?_⟩
            by_cases c3 : c + 2 ≤ m
            · exact h2 ⟨q, c, c1, c3, hq, hc⟩
            · have : c = m - 1 := by omega
              subst this; exact hs' hc
        · push Not at hs
          exact ⟨0, fun c _ _ => hs _⟩
      have h1 := hq 2 (by omega) (by omega)
      unfold Single at h1
      push Not at h1
      obtain ⟨x, hx, hne⟩ := h1
      obtain ⟨d, hdl, hf, hr⟩ := rep h.per (by omega) (q + 2) x
      have hd0 : d ≠ 0 := by rintro rfl; rw [Nat.zero_add] at hr; exact hne hr.symm
      -- the partner lies at distance `d`; if the arc met `q + m` or `q + m + 1` we use the other visit order
      by_cases hd : d + 2 ≤ m
      · refine ⟨q + 2, d, by omega, by omega, by rw [Nat.add_comm (q + 2) d, hf, hx], ?_⟩
        intro j j1 j2
        have := hq (j - q) (by omega) (by omega)
        have e : q + (j - q) = j := by omega
        rwa [e] at this
      · exfalso
        have : d = m - 1 := by omega
        subst this
        have e : m - 1 + (q + 2) = q + 1 + m := by omega
        rw [e, h.per] at hf
        exact h.ne1 (q + 1) (by rw [hf, hx])
    obtain ⟨s, D, hD3, hDm, e, hp, hinj⟩ := exists_min_arc h hm3 harc
    have hg := h.shift s
    have hW : Win' m (fun j => f (j + s)) := by
      have c : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
      rcases c with c | c | c
      · obtain ⟨p1, a1, b1, c1⟩ := hp 1 (by omega) (by omega)
        exact core_D0 hm D p1 c hD3 e c1 a1 b1
      · obtain ⟨p1, a1, b1, c1⟩ := hp 1 (by omega) (by omega)
        obtain ⟨p3, a3, b3, c3⟩ := hp 3 (by omega) (by omega)
        refine core_D1 hm D p1 p3 c (by omega) e c1 c3 a1 b1 a3 b3 ?_
        rintro rfl
        have := hinj 1 3 (by omega) (by omega) (by omega) (by omega) (c1.trans c3.symm)
        omega
      · obtain ⟨p2, a2, b2, c2⟩ := hp 2 (by omega) (by omega)
        obtain ⟨p3, a3, b3, c3⟩ := hp 3 (by omega) (by omega)
        refine core_D2 hm D p2 p3 c (by omega) e c2 c3 a2 b2 a3 b3 ?_
        rintro rfl
        have := hinj 2 3 (by omega) (by omega) (by omega) (by omega) (c2.trans c3.symm)
        omega
    rcases hW with hW | ⟨a, b, hab, hbm, e', hW⟩
    · exact good_win hg hW
    · exact good_win (hg.reverse hab hbm e') hW

/-! ### Edge number `1` modulo `3` -/

/-- `Lab m f r p`: the vertex at position `p` is visited again at a distance `≡ r (mod 3)`, less than `m`. -/
def Lab {V : Type} (m : ℕ) (f : ℕ → V) (r p : ℕ) : Prop := ∃ d, 0 < d ∧ d < m ∧ d % 3 = r ∧ f (p + d) = f p

theorem lab_add {V : Type} {m : ℕ} {f : ℕ → V} (h : ∀ j, f (j + m) = f j) (r p : ℕ) :
    Lab m f r (p + m) ↔ Lab m f r p := by
  unfold Lab
  have : ∀ d, f (p + m + d) = f (p + d) := fun d => by rw [Nat.add_right_comm, h]
  simp only [this, h]

/-- A run of two steps `-1`. -/
theorem rule {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (hm : m % 3 = 1) (h4 : 4 ≤ m)
    (hw : ∀ s, ¬ Win m (fun j => f (j + s))) (q : ℕ) :
    ¬ ((Lab m f 2 q ∨ Lab m f 1 (q + 1)) ∧ (Lab m f 0 (q + 2) ∨ Lab m f 2 (q + 3))) := by
  rintro ⟨h1, h2⟩
  -- positions relative to `q`; edges `0` and `2`, steps `-1` at `1` and `2`
  obtain ⟨x, u, hx, hx3, hu, hxu⟩ : ∃ x u, x < m ∧ (3 ≤ x ∧ x % 3 = 2) ∧ u ≤ 1 ∧ f (x + q) = f (u + q) := by
    rcases h1 with ⟨d, d0, d1, d2, e⟩ | ⟨d, d0, d1, d2, e⟩
    · refine ⟨d, 0, d1, ⟨?_, d2⟩, by omega, by rw [Nat.add_comm, e, Nat.zero_add]⟩
      by_contra hlt
      have : d = 2 := by omega
      subst this; exact h.ne2 q e.symm
    · have hd1 : d ≠ 1 := by rintro rfl; exact h.ne1 (q + 1) e.symm
      have hdm : d + 1 ≠ m := by omega
      refine ⟨d + 1, 1, by omega, ⟨by omega, by omega⟩, by omega, ?_⟩
      have e1 : d + 1 + q = q + 1 + d := by omega
      rw [e1, e, Nat.add_comm]
  obtain ⟨y, w, hy, hy3, hw', hyw⟩ : ∃ y w, y < m ∧ (3 ≤ y ∧ y % 3 = 2) ∧ (w = 2 ∨ w = 3) ∧
      f (y + q) = f (w + q) := by
    rcases h2 with ⟨d, d0, d1, d2, e⟩ | ⟨d, d0, d1, d2, e⟩
    · have hdm : d + 1 ≠ m := by
        intro hd
        have e1 : q + 2 + d = q + 1 + m := by omega
        rw [e1, h.per] at e
        exact h.ne1 (q + 1) e
      refine ⟨d + 2, 2, by omega, ⟨by omega, by omega⟩, by omega, ?_⟩
      have e1 : d + 2 + q = q + 2 + d := by omega
      rw [e1, e, Nat.add_comm]
    · have hdm : d + 2 ≠ m := by
        intro hd
        have e1 : q + 3 + d = q + 1 + m := by omega
        rw [e1, h.per] at e
        exact h.ne2 (q + 1) e
      refine ⟨d + 3, 3, by omega, ⟨by omega, by omega⟩, by omega, ?_⟩
      have e1 : d + 3 + q = q + 3 + d := by omega
      rw [e1, e, Nat.add_comm]
  exact hw q ⟨0, 2, x, y, u, w, by omega, hxu, hyw⟩

/-- If no rotation has a two-step colouring, visits at distances `≡ 2` occur exactly at alternate positions. -/
theorem alternate {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (hm : m % 3 = 1) (h4 : 4 ≤ m)
    (hns : ∀ p, ¬ Single m f p) (hw : ∀ s, ¬ Win m (fun j => f (j + s))) (p : ℕ) :
    (Lab m f 2 p ↔ ¬ Lab m f 2 (p + 1)) ∧ (Lab m f 2 p → ¬ Lab m f 0 p ∧ ¬ Lab m f 1 p) := by
  have R := rule h hm h4 hw
  have hall : ∀ p, Lab m f 0 p ∨ Lab m f 1 p ∨ Lab m f 2 p := by
    intro p
    have h1 := hns p
    unfold Single at h1
    push Not at h1
    obtain ⟨x, hx, hne⟩ := h1
    obtain ⟨d, hdl, hf, hr⟩ := rep h.per (by omega) p x
    have hd0 : d ≠ 0 := by rintro rfl; rw [Nat.zero_add] at hr; exact hne hr.symm
    have e : f (p + d) = f p := by rw [Nat.add_comm, hf, hx]
    have : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases this with c | c | c
    · exact Or.inl ⟨d, by omega, hdl, c, e⟩
    · exact Or.inr (Or.inl ⟨d, by omega, hdl, c, e⟩)
    · exact Or.inr (Or.inr ⟨d, by omega, hdl, c, e⟩)
  have other : ∀ p d, 0 < d → d < m → f (p + d) = f p → ∀ r, (m - d) % 3 = r → Lab m f r (p + d) := by
    intro p d d0 d1 e r hr
    refine ⟨m - d, by omega, by omega, hr, ?_⟩
    have : p + d + (m - d) = p + m := by omega
    rw [this, h.per, e]
  -- no two consecutive `1`
  have BB : ∀ p, Lab m f 1 p → ¬ Lab m f 1 (p + 1) := by
    intro p h1 h2
    have hB : ∀ k, Lab m f 1 (p + k) ∧ Lab m f 1 (p + k + 1) := by
      intro k
      induction k with
      | zero => exact ⟨h1, h2⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have r1 := R (p + k)
        have r0 := fun hx => R (p + k) ⟨Or.inr ih.2, hx⟩
        have hp : ∀ q, q + 1 = p + k → ¬ Lab m f 2 (p + k + 2) := by
          intro q hq hx
          refine R q ⟨Or.inr (by rw [hq]; exact ih.1), Or.inr ?_⟩
          have : q + 3 = p + k + 2 := by omega
          rw [this]; exact hx
        have hp' : ¬ Lab m f 2 (p + k + 2) := by
          intro hx
          refine R (p + k + m - 1) ⟨Or.inr ?_, Or.inr ?_⟩
          · have : p + k + m - 1 + 1 = p + k + m := by omega
            rw [this, lab_add h.per]; exact ih.1
          · have : p + k + m - 1 + 3 = p + k + 2 + m := by omega
            rw [this, lab_add h.per]; exact hx
        rcases hall (p + k + 2) with c | c | c
        · exact absurd (Or.inl c) r0
        · exact c
        · exact absurd c hp'
    obtain ⟨d, d0, d1, d2, e⟩ := h1
    have h0 := other p d d0 d1 e 0 (by omega)
    refine R (p + d + m - 2) ⟨Or.inr ?_, Or.inl ?_⟩
    · have : p + d + m - 2 + 1 = p + (d + m - 1) := by omega
      rw [this]; exact (hB _).1
    · have : p + d + m - 2 + 2 = p + d + m := by omega
      rw [this, lab_add h.per]; exact h0
  have BF : ∀ p, Lab m f 1 p → ¬ Lab m f 0 (p + 1) := by
    intro p h1 h0
    refine R (p + m - 1) ⟨Or.inr ?_, Or.inl ?_⟩
    · have : p + m - 1 + 1 = p + m := by omega
      rw [this, lab_add h.per]; exact h1
    · have : p + m - 1 + 2 = p + 1 + m := by omega
      rw [this, lab_add h.per]; exact h0
  -- no two consecutive `0`
  have FF : ∀ p, Lab m f 0 p → ¬ Lab m f 0 (p + 1) := by
    intro p h1 h2
    have hB : ∀ k q, q + k = p + m → Lab m f 0 q ∧ Lab m f 0 (q + 1) := by
      intro k
      induction k with
      | zero =>
        intro q hq
        have e1 : q = p + m := by omega
        subst e1
        have e2 : p + m + 1 = p + 1 + m := by omega
        rw [e2, lab_add h.per, lab_add h.per]; exact ⟨h1, h2⟩
      | succ k ih =>
        intro q hq
        obtain ⟨i1, i2⟩ := ih (q + 1) (by omega)
        refine ⟨?_, i1⟩
        rcases hall q with c | c | c
        · exact c
        · exact absurd i1 (BF q c)
        · exact absurd ⟨Or.inl c, Or.inl i2⟩ (R q)
    obtain ⟨d, d0, d1, d2, e⟩ := h1
    have h0 := other p d d0 d1 e 1 (by omega)
    exact BF _ h0 (hB (m - d) (p + d) (by omega)).2
  have B2 : ∀ p, Lab m f 1 p → Lab m f 2 (p + 1) := by
    intro p h1
    rcases hall (p + 1) with c | c | c
    · exact absurd c (BF p h1)
    · exact absurd c (BB p h1)
    · exact c
  have F2 : ∀ p, Lab m f 0 (p + 1) → Lab m f 2 p := by
    intro p h1
    rcases hall p with c | c | c
    · exact absurd h1 (FF p c)
    · exact absurd h1 (BF p c)
    · exact c
  have GG : ∀ p, Lab m f 2 p → ¬ Lab m f 2 (p + 1) := by
    intro p h1 h2
    have c3 : ¬ Lab m f 2 (p + 3) := fun c => R p ⟨Or.inl h1, Or.inr c⟩
    have c4 : ¬ Lab m f 0 (p + 3) := fun c => R (p + 1) ⟨Or.inl h2, Or.inl c⟩
    have c5 : ¬ Lab m f 2 (p + 4) := fun c => R (p + 1) ⟨Or.inl h2, Or.inr c⟩
    rcases hall (p + 3) with c | c | c
    · exact c4 c
    · exact c5 (B2 _ c)
    · exact c3 c
  have F2' : ∀ p, Lab m f 0 p → Lab m f 2 (p + 1) := by
    intro p h1
    rcases hall (p + 1) with c | c | c
    · exact absurd c (FF p h1)
    · exfalso
      have g1 : Lab m f 2 (p + m - 1) := F2 _ (by
        have : p + m - 1 + 1 = p + m := by omega
        rw [this, lab_add h.per]; exact h1)
      refine R (p + m - 1) ⟨Or.inl g1, Or.inr ?_⟩
      have : p + m - 1 + 3 = p + 1 + 1 + m := by omega
      rw [this, lab_add h.per]; exact B2 _ c
    · exact c
  refine ⟨⟨GG p, ?_⟩, fun h2 => ⟨fun h0 => GG p h2 (F2' p h0), fun h1 => GG p h2 (B2 p h1)⟩⟩
  intro hn
  rcases hall p with c | c | c
  · exact absurd (F2' p c) hn
  · exact absurd (B2 p c) hn
  · exact c

theorem rev_single {V : Type} {m : ℕ} {f : ℕ → V} (h : ∀ j, f (j + m) = f j) (hm : 0 < m) {s t : ℕ}
    (_hst : s ≤ t) (htm : t < m) (hns : ∀ p, ¬ Single m f p) (p : ℕ) : ¬ Single m (rev m s t f) p := by
  intro hp
  let σ : ℕ → ℕ := fun r => if s ≤ r ∧ r ≤ t then s + t - r else r
  have hσ : ∀ r < m, σ r < m := by intro r hr; simp only [σ]; split_ifs <;> omega
  have hσσ : ∀ r, σ (σ r) = r := by intro r; simp only [σ]; split_ifs <;> omega
  have hrev : ∀ j, rev m s t f j = f (σ (j % m)) := by
    intro j; unfold rev; simp only [σ]; split_ifs <;> rfl
  apply hns (σ (p % m))
  intro x hx
  have hxm : x % m < m := Nat.mod_lt _ hm
  have hpm : p % m < m := Nat.mod_lt _ hm
  have h1 := hp (σ (x % m)) (by
    rw [hrev, hrev, Nat.mod_eq_of_lt (hσ _ hxm), hσσ, per_mod h, hx])
  rw [Nat.mod_eq_of_lt (hσ _ hxm)] at h1
  rw [Nat.mod_eq_of_lt (hσ _ hpm), ← h1, hσσ]

theorem case_one {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (hm : m % 3 = 1) : ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  have h4 : 4 ≤ m := by have := h.two; omega
  by_cases hs : ∃ p, Single m f p
  · obtain ⟨p, hp⟩ := hs
    refine good_one_single (h.shift p) hm ?_
    intro x hx
    have hx' : f (x + p) = f p := by simpa using hx
    have h1 := hp (x + p) hx'
    exact Nat.ModEq.add_right_cancel' p (by simpa [Nat.ModEq] using h1)
  push Not at hs
  by_contra hbad
  have harc : ∃ s D, Arc m f s D := by
    have h1 := hs 0
    unfold Single at h1
    push Not at h1
    obtain ⟨x, hx, hne⟩ := h1
    refine ⟨0, x % m, ?_, Nat.mod_lt _ (by omega), ?_, fun j _ _ => hs j⟩
    · rw [Nat.zero_mod] at hne; omega
    · rw [Nat.zero_add, per_mod h.per, hx]
  obtain ⟨s, D, hD3, hDm, e, hp, hinj⟩ := exists_min_arc h (by omega) harc
  have hg := h.shift s
  have hgs : ∀ p, ¬ Single m (fun j => f (j + s)) p := by
    intro p hp
    apply hs (p + s)
    intro x hx
    have hle : s ≤ m * s := Nat.le_mul_of_pos_left s (by omega)
    have h2 : x + m * s - s + s = x + m * s := by omega
    have h1 := hp (x + m * s - s) (by simp only [h2, per_mul h.per, hx])
    have h3 := Nat.ModEq.add_right s h1
    rw [h2] at h3
    have h4 : (x + m * s) % m = (p + s) % m := h3
    rwa [Nat.add_mul_mod_self_left] at h4
  generalize hF : (fun j => f (j + s)) = F at *
  have hFj : ∀ j, f (j + s) = F j := fun j => by rw [← hF]
  simp only [hFj] at e hp hinj
  have A1 := alternate hg hm h4 hgs (fun s hw => hbad (good_win (hg.shift s) hw))
  have hr := hg.reverse (s := 0) (t := D) (by omega) hDm e
  have A2 := alternate hr hm h4 (rev_single hg.per (by omega) (by omega) hDm hgs)
    (fun s hw => hbad (good_win (hr.shift s) hw))
  have hFm : F m = F 0 := by simpa using hg.per 0
  have Rm : rev m 0 D F m = F 0 := by
    have h1 := hr.per 0
    rw [Nat.zero_add] at h1
    rw [h1, rev_at (x := D) (by omega) (by omega), e]
  have RD : rev m 0 D F D = F 0 := rev_at (by omega) (by omega)
  have R0 : rev m 0 D F 0 = F D := rev_at (by omega) (by omega)
  -- a visit at an inner position `j`, seen in both tours
  have trans : ∀ j r, 0 < j → j < D → Lab m (rev m 0 D F) r (D - j) → ∃ r', r' % 3 = (r + D + D + D - j - j) % 3
      ∧ ∃ q, D < q ∧ q < m ∧ F q = F j ∧ q % 3 = (r + D - j) % 3 := by
    intro j r j0 j1 ⟨d, d0, d1, d2, he⟩
    refine ⟨r + D + D + D - j - j, rfl, D - j + d, ?_⟩
    have e1 : rev m 0 D F (D - j) = F j := rev_at (by omega) (by omega)
    rw [e1] at he
    rcases Nat.lt_trichotomy (D - j + d) m with c | c | c
    · by_cases c' : D - j + d ≤ D
      · exfalso
        rw [rev_at (x := j - d) c (by omega)] at he
        have := hinj j (j - d) j0 j1 (by omega) (by omega) he.symm
        omega
      · rw [rev_at (x := D - j + d) c (by omega)] at he
        exact ⟨by omega, c, he, by omega⟩
    · exfalso
      rw [c, Rm] at he
      have := hinj j 0 j0 j1 (by omega) (by omega) he.symm
      omega
    · exfalso
      have e2 : D - j + d = (D - j + d - m) + m := by omega
      rw [e2, hr.per, rev_at (x := D - (D - j + d - m)) (by omega) (by omega)] at he
      have := hinj j _ j0 j1 (by omega) (by omega) he.symm
      omega
  have mk : ∀ p q r, p < q → q < m → F q = F p → (q - p) % 3 = r → Lab m F r p := by
    intro p q r h1 h2 h3 h4
    refine ⟨q - p, by omega, by omega, h4, ?_⟩
    have : p + (q - p) = q := by omega
    rw [this, h3]
  have cD : D % 3 = 2 ∨ D % 3 = 0 ∨ D % 3 = 1 := by omega
  rcases cD with c | c
  · -- `D = 2 mod 3`: position 2
    have g0 : Lab m F 2 0 := mk 0 D 2 (by omega) hDm e.symm (by omega)
    have g2 : Lab m F 2 2 := by
      have a0 := (A1 0).1; have a1 := (A1 1).1
      by_contra hn
      exact (a0.mp g0) (a1.mpr hn)
    have k0 : Lab m (rev m 0 D F) 2 D := by
      refine ⟨m - D, by omega, by omega, by omega, ?_⟩
      have : D + (m - D) = m := by omega
      rw [this, Rm, RD]
    have k2 : Lab m (rev m 0 D F) 2 (D - 2) := by
      have a0 := (A2 (D - 2)).1; have a1 := (A2 (D - 1)).1
      have e1 : D - 2 + 1 = D - 1 := by omega
      have e2 : D - 1 + 1 = D := by omega
      rw [e1] at a0; rw [e2] at a1
      exact a0.mpr (fun hn => (a1.mp hn) k0)
    obtain ⟨_, _, q, q1, q2, q3, q4⟩ := trans 2 2 (by omega) (by omega) k2
    exact ((A1 2).2 g2).1 (mk 2 q 0 (by omega) q2 q3 (by omega))
  · -- `D ≠ 2 mod 3`: position 1
    have n0 : ¬ Lab m F 2 0 := by
      intro hn
      have := (A1 0).2 hn
      rcases c with c | c
      · exact this.1 (mk 0 D 0 (by omega) hDm e.symm (by omega))
      · exact this.2 (mk 0 D 1 (by omega) hDm e.symm (by omega))
    have g1 : Lab m F 2 1 := by
      by_contra hn; exact n0 ((A1 0).1.mpr hn)
    have k0 : ¬ Lab m (rev m 0 D F) 2 D := by
      intro hn
      have := (A2 D).2 hn
      have e1 : D + (m - D) = m := by omega
      rcases c with c | c
      · exact this.2 ⟨m - D, by omega, by omega, by omega, by rw [e1, Rm, RD]⟩
      · exact this.1 ⟨m - D, by omega, by omega, by omega, by rw [e1, Rm, RD]⟩
    have k1 : Lab m (rev m 0 D F) 2 (D - 1) := by
      have a1 := (A2 (D - 1)).1
      have e2 : D - 1 + 1 = D := by omega
      rw [e2] at a1
      exact a1.mpr k0
    obtain ⟨_, _, q, q1, q2, q3, q4⟩ := trans 1 2 (by omega) (by omega) k1
    have h2 := (A1 1).2 g1
    rcases c with c | c
    · exact h2.1 (mk 1 q 0 (by omega) q2 q3 (by omega))
    · exact h2.2 (mk 1 q 1 (by omega) q2 q3 (by omega))

theorem exists_colouring {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsEulerianGraph G) :
    ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  obtain ⟨m, f, hT⟩ := exists_tour G hG
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    exact colour_graph G 0 f hT (fun _ => 0) (fun _ => by omega) (fun j hj => absurd hj (by omega))
  · have h := hT.pt h0
    have c : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases c with c | c | c
    · exact good_zero h c
    · exact case_one h c
    · exact case_two h c

theorem solution : Statement := by
  intro V _ G hG
  exact iInf₂_le (3 : ℕ) (exists_colouring G hG)
