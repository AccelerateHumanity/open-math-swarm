/-! ### Local reachability by pure words -/

/-- Letters of the solution words: quarter-turn powers (exponent `p + 1`) of the slices of the
fixed row (`n`) and of the variable rows (`c`), and the half-turn of the right face (`r`). -/
inductive WL : Type
  | n (i : Fin 3) (s : Bool) (p : Fin 3) : WL
  | c (i : Fin 3) (s : Bool) (p : Fin 3) : WL
  | r : WL
  deriving DecidableEq

/-- The inverse letter. -/
def WL.inv : WL → WL
  | .n i s p => .n i s p.rev
  | .c i s p => .c i s p.rev
  | .r => .r

/-- Interpretation of a letter in a group. -/
def evl {G : Type} [Group G] (A C : Fin 3 → Bool → G) (R : G) : WL → G
  | .n i s p => A i s ^ (p.val + 1)
  | .c i s p => C i s ^ (p.val + 1)
  | .r => R

/-- Interpretation of a word in a group. -/
def ev {G : Type} [Group G] (A C : Fin 3 → Bool → G) (R : G) (w : List WL) : G :=
  (w.map (evl A C R)).prod

/-- The inverse word. -/
def winv (w : List WL) : List WL := (w.map WL.inv).reverse

section Ev

variable {G : Type} [Group G] (A C : Fin 3 → Bool → G) (R : G)

theorem ev_append (u v : List WL) : ev A C R (u ++ v) = ev A C R u * ev A C R v := by
  simp [ev]

theorem ev_winv (hA : ∀ i s, A i s ^ 4 = 1) (hC : ∀ i s, C i s ^ 4 = 1) (hR : R ^ 2 = 1)
    (w : List WL) : ev A C R (winv w) = (ev A C R w)⁻¹ := by
  have h1 : ∀ g : G, g ^ 4 = 1 → ∀ p : Fin 3, g ^ (p.rev.val + 1) = (g ^ (p.val + 1))⁻¹ := by
    intro g hg p
    rw [eq_inv_iff_mul_eq_one, ← pow_add]
    have : p.rev.val + 1 + (p.val + 1) = 4 := by fin_cases p <;> rfl
    rw [this, hg]
  have h2 : ∀ l : WL, evl A C R l.inv = (evl A C R l)⁻¹ := by
    intro l
    cases l with
    | n i s p => exact h1 _ (hA i s) p
    | c i s p => exact h1 _ (hC i s) p
    | r => simp only [evl, WL.inv]; rw [eq_inv_iff_mul_eq_one, ← pow_two, hR]
  induction w with
  | nil => simp [ev, winv]
  | cons l w ih =>
    have : winv (l :: w) = winv w ++ [l.inv] := by simp [winv]
    rw [this, ev_append, ih]
    simp [ev, h2]

end Ev

/-- The basic word: a commutator `[y x y⁻¹, r]`. -/
def bas (b : Bool) : List WL :=
  [.c 1 b 0, .n 0 true 1, .c 1 b 2, .r, .c 1 b 0, .n 0 true 1, .c 1 b 2, .r]

/-- Words which become trivial when the letters of one of the two kinds are deleted. -/
def Pure (w : List WL) : Prop :=
  (∀ (G : Type) [Group G] (C : Fin 3 → Bool → G) (R : G), (∀ i s, C i s ^ 4 = 1) → R ^ 2 = 1 →
    ev (fun _ _ => 1) C R w = 1) ∧
  (∀ (G : Type) [Group G] (A : Fin 3 → Bool → G) (R : G), (∀ i s, A i s ^ 4 = 1) → R ^ 2 = 1 →
    Commute (A 0 true) R → ev A (fun _ _ => 1) R w = 1)

theorem Pure.nil : Pure [] := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem Pure.append {u v : List WL} (hu : Pure u) (hv : Pure v) : Pure (u ++ v) :=
  ⟨fun G _ C R h1 h2 => by rw [ev_append, hu.1 G C R h1 h2, hv.1 G C R h1 h2, one_mul],
    fun G _ A R h1 h2 h3 => by
      rw [ev_append, hu.2 G A R h1 h2 h3, hv.2 G A R h1 h2 h3, one_mul]⟩

theorem Pure.conj {v : List WL} (hv : Pure v) (u : List WL) : Pure (u ++ v ++ winv u) :=
  ⟨fun G _ C R h1 h2 => by
      rw [ev_append, ev_append, hv.1 G C R h1 h2, ev_winv _ _ _ (by simp) h1 h2]; simp,
    fun G _ A R h1 h2 h3 => by
      rw [ev_append, ev_append, hv.2 G A R h1 h2 h3, ev_winv _ _ _ h1 (by simp) h2]; simp⟩

theorem Pure.inv {v : List WL} (hv : Pure v) : Pure (winv v) :=
  ⟨fun G _ C R h1 h2 => by rw [ev_winv _ _ _ (by simp) h1 h2, hv.1 G C R h1 h2, inv_one],
    fun G _ A R h1 h2 h3 => by
      rw [ev_winv _ _ _ h1 (by simp) h2, hv.2 G A R h1 h2 h3, inv_one]⟩

theorem Pure.bas (b : Bool) : Pure (bas b) := by
  constructor
  · intro G _ C R h1 h2
    have e1 : C 1 b * C 1 b ^ 3 = 1 := by rw [← pow_succ']; exact h1 1 b
    have e2 : R * R = 1 := by rw [← pow_two]; exact h2
    have : ev (fun _ _ => 1) C R (Swarm.bas b)
        = (C 1 b * C 1 b ^ 3) * R * (C 1 b * C 1 b ^ 3) * R := by
      simp [ev, evl, Swarm.bas, mul_assoc]
    rw [this, e1, one_mul, mul_one, e2]
  · intro G _ A R h1 h2 h3
    have e1 : A 0 true ^ 2 * A 0 true ^ 2 = 1 := by rw [← pow_add]; exact h1 0 true
    have e2 : R * R = 1 := by rw [← pow_two]; exact h2
    have : ev A (fun _ _ => 1) R (Swarm.bas b) = A 0 true ^ 2 * (R * A 0 true ^ 2) * R := by
      simp [ev, evl, Swarm.bas, mul_assoc]
    rw [this, ← (h3.pow_left 2).eq, ← mul_assoc, e1, one_mul, e2]

/-- The action of a word on the local model. -/
def evQ (w : List WL) : Equiv.Perm LocCell := ev (ltw 0) (ltw 1) Rsq w

theorem ltw_four' (k i : Fin 3) (s : Bool) : ltw k i s ^ 4 = 1 := by
  revert k i s; decide +kernel

theorem Rsq_sq : Rsq ^ 2 = 1 := by
  unfold Rsq; rw [← pow_mul]; exact ltw_four' _ _ _

/-- A 3-cycle. -/
def cyc (a b c : LocCell) : Equiv.Perm LocCell := Equiv.swap a b * Equiv.swap b c

theorem conj_cyc (g : Equiv.Perm LocCell) (a b c : LocCell) :
    g * cyc a b c * g⁻¹ = cyc (g a) (g b) (g c) := by
  unfold cyc
  rw [Equiv.swap_apply_apply, Equiv.swap_apply_apply]
  group

/-- The set of motions of pure words. -/
def Pu (g : Equiv.Perm LocCell) : Prop := ∃ w, Pure w ∧ evQ w = g

theorem Pu.conj {g : Equiv.Perm LocCell} (h : Pu g) (u : List WL) :
    Pu (evQ u * g * (evQ u)⁻¹) := by
  obtain ⟨w, h1, rfl⟩ := h
  refine ⟨u ++ w ++ winv u, h1.conj u, ?_⟩
  unfold evQ
  rw [ev_append, ev_append, ev_winv _ _ _ (ltw_four' 0) (ltw_four' 1) Rsq_sq]

theorem Pu.mul {g h : Equiv.Perm LocCell} (hg : Pu g) (hh : Pu h) : Pu (g * h) := by
  obtain ⟨w, h1, rfl⟩ := hg
  obtain ⟨w', h2, rfl⟩ := hh
  exact ⟨w ++ w', h1.append h2, by unfold evQ; rw [ev_append]⟩

theorem Pu.inv {g : Equiv.Perm LocCell} (hg : Pu g) : Pu g⁻¹ := by
  obtain ⟨w, h1, rfl⟩ := hg
  exact ⟨winv w, h1.inv, by unfold evQ; rw [ev_winv _ _ _ (ltw_four' 0) (ltw_four' 1) Rsq_sq]⟩

/-- Base points of the basic 3-cycles. -/
def bp : Bool → LocCell × LocCell × LocCell
  | true => (⟨((0, true), (1, true), (2, false)), by decide⟩,
      ⟨((2, true), (1, true), (0, true)), by decide⟩,
      ⟨((2, false), (1, false), (0, true)), by decide⟩)
  | false => (⟨((0, true), (1, false), (2, false)), by decide⟩,
      ⟨((2, true), (1, false), (0, true)), by decide⟩,
      ⟨((2, false), (1, true), (0, true)), by decide⟩)

/-- Conjugating words. -/
def tab : Bool → List (List WL)
  | true => [[.c 1 false 2], [.n 0 true 2, .c 1 false 2, .n 0 true 0], [.n 0 true 0, .c 1 false 2, .n 0
      true 2], [.n 0 false 1, .c 1 false 0], [.c 1 false 0], [.n 0 false 2, .c 1 false 0], [.n 0
      false 0, .c 1 false 0], [.c 0 true 0, .n 2 false 0], [.c 0 false 0, .n 2 false 2], [.n 1
      true 2, .c 0 true 0, .n 2 false 0], [.n 1 true 0, .c 0 true 0, .n 2 false 0], [.c 0 true 2,
      .n 2 false 0], [.c 0 false 2, .n 2 false 2], [.n 1 false 2, .c 0 true 2, .n 2 false 0], [.n
      1 false 0, .c 0 true 2, .n 2 false 0], [.c 0 true 1, .n 2 false 0], [.c 0 false 1, .n 2
      false 2], [.c 1 false 1], [.n 2 false 0], [.n 2 false 2], [.n 2 false 1], []]
  | false => [[.c 1 true 2], [.n 0 true 0, .c 1 true 2, .n 0 true 2], [.n 0 true 2, .c 1 true 2, .n 0
      true 0], [.c 1 true 0], [.n 0 false 1, .c 1 true 0], [.n 0 false 0, .c 1 true 0], [.n 0
      false 2, .c 1 true 0], [.c 0 true 0, .n 2 false 2], [.c 0 false 0, .n 2 false 0], [.n 1 true
      0, .c 0 false 0, .n 2 false 0], [.n 1 true 2, .c 0 false 0, .n 2 false 0], [.c 0 true 2, .n
      2 false 2], [.c 0 false 2, .n 2 false 0], [.n 1 false 0, .c 0 false 2, .n 2 false 0], [.n 1
      false 2, .c 0 false 2, .n 2 false 0], [.c 0 true 1, .n 2 false 2], [.c 0 false 1, .n 2 false
      0], [.c 1 true 1], [.n 2 false 2], [.n 2 false 0], [], [.n 2 false 1]]

theorem bas_cyc : ∀ o : Bool, evQ (bas (!o)) = cyc (bp o).1 (bp o).2.1 (bp o).2.2 := by
  decide +kernel

theorem bp_ori : ∀ o : Bool, ori (bp o).1 = o ∧ ori (bp o).2.1 = o ∧ (bp o).1 ≠ (bp o).2.1 := by
  decide +kernel

theorem tab_spec : ∀ (o : Bool) (v : LocCell), ori v = o → v ≠ (bp o).1 → v ≠ (bp o).2.1 →
    ∃ w ∈ tab o, evQ w (bp o).1 = (bp o).1 ∧ evQ w (bp o).2.1 = (bp o).2.1 ∧
      evQ w (bp o).2.2 = v := by
  decide +kernel

theorem star (o : Bool) (v : LocCell) (hv : ori v = o) (h1 : v ≠ (bp o).1) (h2 : v ≠ (bp o).2.1) :
    Pu (cyc (bp o).1 (bp o).2.1 v) := by
  obtain ⟨w, -, a1, a2, a3⟩ := tab_spec o v hv h1 h2
  have := (show Pu (evQ (bas (!o))) from ⟨_, Pure.bas _, rfl⟩).conj w
  rwa [bas_cyc, conj_cyc, a1, a2, a3] at this

theorem cyc_one {a b c : LocCell} (h : a ≠ b) (h' : a ≠ c) : cyc a b c a = b := by
  simp [cyc, Equiv.swap_apply_of_ne_of_ne h h']

theorem cyc_two {a b c : LocCell} (h : a ≠ c) (h' : b ≠ c) : cyc a b c b = c := by
  simp [cyc, Equiv.swap_apply_of_ne_of_ne h.symm h'.symm]

theorem cyc_three {a b c : LocCell} : cyc a b c c = a := by
  simp [cyc]

theorem cyc_other {a b c x : LocCell} (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ c) :
    cyc a b c x = x := by
  simp [cyc, Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem Pu.cc {a b c x y z : LocCell} (h : Pu (cyc a b c)) (h' : Pu (cyc x y z)) :
    Pu (cyc (cyc x y z a) (cyc x y z b) (cyc x y z c)) := by
  obtain ⟨w, -, hw⟩ := h'
  have := h.conj w
  rwa [hw, conj_cyc] at this

/-- All 3-cycles of a cluster are motions of pure words. -/
theorem all_cyc (o : Bool) (u v w : LocCell) (hu : ori u = o) (hv : ori v = o) (hw : ori w = o)
    (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) : Pu (cyc u v w) := by
  obtain ⟨o0, o1, h01⟩ := bp_ori o
  have st := star o
  generalize (bp o).1 = p at *
  generalize (bp o).2.1 = q at *
  -- cycles through `p` with second and third point different from `q`
  have s1 : ∀ v w, ori v = o → ori w = o → v ≠ p → w ≠ p → v ≠ q → w ≠ q → v ≠ w →
      Pu (cyc w p v) := by
    intro v w hv hw a1 a2 a3 a4 a5
    -- conjugate `(p q v)` by `(p w q)`, the inverse of `(p q w)`
    have c1 := (st w hw a2 a4).inv
    have e : (cyc p q w)⁻¹ = cyc p w q := by
      unfold cyc
      rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
      refine Equiv.ext fun x => ?_
      by_cases x1 : x = p
      · subst x1; simp [Equiv.swap_apply_of_ne_of_ne a2.symm h01]
      · by_cases x2 : x = q
        · subst x2; simp [Equiv.swap_apply_of_ne_of_ne h01 a2.symm]
        · by_cases x3 : x = w
          · subst x3; simp [Equiv.swap_apply_of_ne_of_ne h01.symm a4.symm, Equiv.swap_apply_of_ne_of_ne a2 a4]
          · simp [Equiv.swap_apply_of_ne_of_ne, x1, x2, x3]
    rw [e] at c1
    have := (st v hv a1 a3).cc c1
    rwa [cyc_one a2.symm h01, cyc_three, cyc_other a1 a5 a3] at this
  have s2 : ∀ v w, ori v = o → ori w = o → v ≠ p → w ≠ p → v ≠ w → Pu (cyc w p v) := by
    intro v w hv hw a1 a2 a5
    by_cases a3 : v = q
    · subst a3
      -- `(w p q)` is a rotation of `(p q w)`
      have : cyc w p v = cyc p v w := by
        refine Equiv.ext fun x => ?_
        by_cases x1 : x = p
        · subst x1; rw [cyc_two a5.symm h01, cyc_one h01 a2.symm]
        · by_cases x2 : x = v
          · subst x2; rw [cyc_three, cyc_two a2.symm a5]
          · by_cases x3 : x = w
            · subst x3; rw [cyc_one a2 a5.symm, cyc_three]
            · rw [cyc_other x3 x1 x2, cyc_other x1 x2 x3]
      rw [this]; exact st w hw a2 a5.symm
    · by_cases a4 : w = q
      · subst a4
        have : cyc w p v = (cyc p w v)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one]
          refine Equiv.ext fun x => ?_
          rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
          by_cases x1 : x = p
          · subst x1; rw [cyc_one h01 a1.symm, cyc_one a2 a5.symm]
          · by_cases x2 : x = v
            · subst x2; rw [cyc_three, cyc_two a5.symm a1.symm]
            · by_cases x3 : x = w
              · subst x3; rw [cyc_two a1.symm a5.symm, cyc_three]
              · rw [cyc_other x1 x3 x2, cyc_other x3 x1 x2]
        rw [this]; exact (st v hv a1 a3).inv
      · exact s1 v w hv hw a1 a2 a3 a4 a5
  have rot : ∀ a b c : LocCell, a ≠ b → a ≠ c → b ≠ c → cyc a b c = cyc b c a := by
    intro a b c n1 n2 n3
    refine Equiv.ext fun x => ?_
    by_cases x1 : x = a
    · subst x1; rw [cyc_one n1 n2, cyc_three]
    · by_cases x2 : x = b
      · subst x2; rw [cyc_two n2 n3, cyc_one n3 n1.symm]
      · by_cases x3 : x = c
        · subst x3; rw [cyc_three, cyc_two n1.symm n2.symm]
        · rw [cyc_other x1 x2 x3, cyc_other x2 x3 x1]
  by_cases b1 : v = p
  · subst b1; exact s2 w u hw hu h3.symm h1 h2.symm
  by_cases b2 : u = p
  · subst b2
    rw [rot _ _ _ h1 h2 h3, rot _ _ _ h3 h1.symm h2.symm]
    exact s2 v w hv hw h1.symm h2.symm h3
  by_cases b3 : w = p
  · subst b3
    rw [rot _ _ _ h1 h2 h3]
    exact s2 u v hu hv h2 h3 h1
  -- conjugate `(v p w)`-type cycles by a cycle moving `p` to `u`
  have t1 : Pu (cyc w p v) := s2 v w hv hw b1 b3 h3
  obtain ⟨x, hx⟩ : ∃ x, x ∈ cl o \ {p, u, v, w} := by
    apply Finset.card_pos.1
    have e1 := Finset.le_card_sdiff ({p, u, v, w} : Finset LocCell) (cl o)
    have e2 : ({p, u, v, w} : Finset LocCell).card ≤ 4 := Finset.card_le_four
    have e3 := card_cl o
    omega
  simp only [cl, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have t2 : Pu (cyc x p u) := s2 u x hu x0 b2 x1 (Ne.symm x2)
  have := t1.cc t2
  rw [cyc_other (Ne.symm x4) b3 h2.symm, cyc_two x2 (Ne.symm b2),
    cyc_other (Ne.symm x3) b1 h1.symm] at this
  rwa [rot _ _ _ h2.symm h3.symm h1] at this

/-- Every good colouring can be transformed into every other one by a pure word. -/
theorem reach (s s' : LocCell → Color) (hs : Balanced s) (hs' : Balanced s') :
    ∃ w, Pure w ∧ ∀ q, s (evQ w q) = s' q := by
  have main : ∀ (m : ℕ) (s : LocCell → Color), Balanced s →
      (Finset.univ.filter (fun q => s q ≠ s' q)).card ≤ m →
      ∃ g, Pu g ∧ ∀ q, s (g q) = s' q := by
    intro m
    induction m with
    | zero =>
      intro s _ h
      refine ⟨1, ⟨[], Pure.nil, rfl⟩, fun q => ?_⟩
      have h1 := Finset.card_eq_zero.1 (Nat.le_zero.1 h)
      by_contra h2
      have : q ∈ (Finset.univ.filter (fun q => s q ≠ s' q)) := by simpa using h2
      rw [h1] at this
      simp at this
    | succ m ih =>
      intro s hs hm
      by_cases hD : ∃ q, s q ≠ s' q
      swap
      · push Not at hD
        exact ⟨1, ⟨[], Pure.nil, rfl⟩, hD⟩
      obtain ⟨q, hq⟩ := hD
      obtain ⟨q', o1, e1, e2⟩ : ∃ q', ori q' = ori q ∧ s q' = s' q ∧ s q' ≠ s' q' := by
        by_contra hcon
        push Not at hcon
        have h1 := hs (ori q) (s' q)
        have h2 := hs' (ori q) (s' q)
        have h3 : Finset.univ.filter (fun z => ori z = ori q ∧ s z = s' q) ⊂
            Finset.univ.filter (fun z => ori z = ori q ∧ s' z = s' q) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨q, by simp, by simpa using hq⟩
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact ⟨hz.1, by rw [← hcon z hz.1 hz.2, hz.2]⟩
        have := Finset.card_lt_card h3
        omega
      have nq : q ≠ q' := by rintro rfl; exact hq e1
      obtain ⟨z, o2, z1, z2, hz⟩ : ∃ z, ori z = ori q ∧ z ≠ q ∧ z ≠ q' ∧
          (s z ≠ s' z ∨ s z = s q) := by
        obtain ⟨z, hz, hzq⟩ := Finset.exists_mem_ne
          (s := Finset.univ.filter (fun z => ori z = ori q ∧ s z = s q)) (by rw [hs]; norm_num) q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨z, hz.1, hzq, ?_, Or.inr hz.2⟩
        rintro rfl
        exact hq (hz.2.symm.trans e1)
      have hbal : Balanced (s ∘ cyc q q' z) := by
        refine hs.comp _ fun y => ?_
        by_cases y1 : y = q
        · subst y1; rw [cyc_one nq z1.symm, o1]
        · by_cases y2 : y = q'
          · subst y2; rw [cyc_two z1.symm z2.symm, o1, o2]
          · by_cases y3 : y = z
            · subst y3; rw [cyc_three, o2]
            · rw [cyc_other y1 y2 y3]
      have hlt : (Finset.univ.filter (fun y => (s ∘ cyc q q' z) y ≠ s' y)).card <
          (Finset.univ.filter (fun y => s y ≠ s' y)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨q, by simpa using hq, ?_⟩
          simp [cyc_one nq z1.symm, e1]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hy ⊢
          by_cases y1 : y = q
          · subst y1; exact hq
          · by_cases y2 : y = q'
            · subst y2; exact e2
            · by_cases y3 : y = z
              · subst y3
                rcases hz with hz | hz
                · exact hz
                · rwa [cyc_three, ← hz] at hy
              · rwa [cyc_other y1 y2 y3] at hy
      obtain ⟨g, hg, hg'⟩ := ih _ hbal (by omega)
      exact ⟨cyc q q' z * g, (all_cyc (ori q) q q' z rfl o1 o2 nq z1.symm z2.symm).mul hg,
        fun y => by rw [Equiv.Perm.mul_apply]; exact hg' y⟩
  obtain ⟨g, ⟨w, hw, rfl⟩, hg⟩ := main _ s hs le_rfl
  exact ⟨w, hw, hg⟩

end Swarm
