
theorem cyc_of_isCyc {n : ℕ} {w : List (Axis × Layer (Fin n))} {a b c : Cell (Fin n)}
    (h : IsCyc w a.1 b.1 c.1) : a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ wp w = cyc3 a b c := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : a ≠ b := fun h => h1 (congrArg _ h)
  have h2' : b ≠ c := fun h => h2 (congrArg _ h)
  have h3' : a ≠ c := fun h => h3 (congrArg _ h)
  refine ⟨h1', h2', h3', ?_⟩
  ext1 p
  apply Subtype.ext
  rw [wp_val, h4 p.1 p.2, cyc3_apply h1' h2' h3']
  by_cases e1 : p = a
  · simp [e1]
  by_cases e2 : p = b
  · simp [e2, h1'.symm, h1.symm]
  by_cases e3 : p = c
  · simp [e3, h2'.symm, h2.symm, h3'.symm, h3.symm]
  · have f1 : p.1 ≠ a.1 := fun h => e1 (Subtype.ext h)
    have f2 : p.1 ≠ b.1 := fun h => e2 (Subtype.ext h)
    have f3 : p.1 ≠ c.1 := fun h => e3 (Subtype.ext h)
    simp [e1, e2, e3, f1, f2, f3]

theorem conj_word_cyc {M : Type} [DecidableEq M] {G : Subgroup (Equiv.Perm (Cell M))}
    {w : List (Axis × Layer M)} {a b c d : Cell M} (hG : cyc3 a b c ∈ G)
    (hw : ∀ r ∈ G, wp w * r * (wp w)⁻¹ ∈ G) (ha : ev w a.1 = a.1) (hb : ev w b.1 = b.1)
    (hc : ev w c.1 = d.1) : cyc3 a b d ∈ G := by
  have := hw _ hG
  rw [cyc3_conj] at this
  rwa [show wp w a = a from Subtype.ext (by rw [wp_val, ha]),
    show wp w b = b from Subtype.ext (by rw [wp_val, hb]),
    show wp w c = d from Subtype.ext (by rw [wp_val, hc])] at this

/-! ### First step: cross and diagonal clusters -/

section one

variable {L : Type} [Countable L] (e : ℕ → L)

/-- The embedding of the cube with one index onto the layers `0, ±e n, ±∞`. -/
def one (n : ℕ) : Fin 1 → L := fun _ => e n

/-- The set of layers `s · e n` for `n ∈ N`. -/
def sl (s : Bool) (N : Set ℕ) : Set (Layer L) := {l | ∃ n ∈ N, l = .slice s (e n)}

/-- permutations which can be put on any set of cross and diagonal clusters -/
def G1 : Subgroup (Equiv.Perm (Cell (Fin 1))) := Rep (Cls (one e) ∅) Set.univ

variable {e} (he : Function.Injective e)
include he

theorem G1_slice (i : Axis) (s : Bool) : quarterTurn i (.slice s 0) ∈ G1 e := by
  classical
  intro E _
  have h := turn_mem_cls (one e) (U := ∅) i (sl e s E) (fun c hc => absurd hc (Set.notMem_empty c))
  convert h using 1
  funext n
  by_cases hn : n ∈ E
  · simp only [ind, hn, ite_true, quarterTurn]
    congr 1
    ext l
    simp only [Set.mem_singleton_iff, Set.mem_preimage, sl, Set.mem_ofPred_eq]
    cases l with
    | center => simp [Layer.map]
    | face _ => simp [Layer.map]
    | slice t k =>
      simp only [Layer.map, one, Layer.slice.injEq, he.eq_iff, Subsingleton.elim k 0, and_true]
      exact ⟨fun h => ⟨n, hn, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  · simp only [ind, hn, ite_false]
    rw [← turn_empty i]
    congr 1
    ext l
    simp only [Set.mem_empty_iff_false, Set.mem_preimage, sl, Set.mem_ofPred_eq, false_iff]
    rintro ⟨m, hm, h⟩
    cases l with
    | center => simp [Layer.map] at h
    | face _ => simp [Layer.map] at h
    | slice t k =>
      simp only [Layer.map, one, Layer.slice.injEq, he.eq_iff] at h
      exact hn (h.2 ▸ hm)

theorem G1_conj (l : Axis × Layer (Fin 1)) (r : Equiv.Perm (Cell (Fin 1))) (hr : r ∈ G1 e) :
    quarterTurn l.1 l.2 * r * (quarterTurn l.1 l.2)⁻¹ ∈ G1 e := by
  obtain ⟨i, l⟩ := l
  cases l with
  | slice s k =>
    rw [Subsingleton.elim k 0]
    exact (G1 e).mul_mem ((G1 e).mul_mem (G1_slice he i s) hr) ((G1 e).inv_mem (G1_slice he i s))
  | center =>
    refine rep_conj (turn_mem_cls (one e) (U := ∅) i {.center}
      (fun c hc => absurd hc (Set.notMem_empty c))) (fun n _ => ?_) hr
    rw [quarterTurn]; congr 1
    ext l; cases l <;> simp [Layer.map]
  | face s =>
    refine rep_conj (turn_mem_cls (one e) (U := ∅) i {.face s}
      (fun c hc => absurd hc (Set.notMem_empty c))) (fun n _ => ?_) hr
    rw [quarterTurn]; congr 1
    ext l; cases l <;> simp [Layer.map]

theorem G1_wp (w : List (Axis × Layer (Fin 1))) :
    ∀ r ∈ G1 e, wp w * r * (wp w)⁻¹ ∈ G1 e :=
  conj_wp_mem Set.univ (fun l _ => G1_conj he l) w (fun _ _ => Set.mem_univ _)

theorem G1_cyc (x y z : Cell (Fin 1)) (hx : ¬ IsCenter x) (h1 : SameCluster x y)
    (h2 : SameCluster x z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : cyc3 x y z ∈ G1 e := by
  have hs : ∀ i s, wp [(i, .slice s 0)] ∈ G1 e := fun i s => by
    simpa [wp] using G1_slice he i s
  have hcomm : ∀ u v, wp u ∈ G1 e → wp v ∈ G1 e → wp (commW u v) ∈ G1 e := by
    intro u v hu hv
    rw [wp_commW]
    exact mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv)
  have hconj : ∀ w v, wp v ∈ G1 e → wp (conjW w v) ∈ G1 e := by
    intro w v hv; rw [wp_conjW]; exact G1_wp he w _ hv
  rcases lab_one x.1 x.2 with h | h | h
  · exact absurd (lab_center_one x.1 x.2 h) hx
  · obtain ⟨c1, c2, c3, c4⟩ := cyc_of_isCyc cW_cyc
    have hb : cyc3 cA cB cC ∈ G1 e := by
      rw [← c4]; exact hcomm _ _ (hconj _ _ (hs _ _)) (hconj _ _ (hs _ _))
    refine cyc_all (G1 e) {c | lab c.1 = 21} c1 (by decide +kernel) ?_ x h y
      ((sc_lab_one h1).trans h) z ((sc_lab_one h2).trans h) hxy hyz hxz
    intro d hd hda hdb
    obtain ⟨w, -, w1, w2, w3⟩ := cross_words d.1 d.2 hd (fun h => hda (Subtype.ext h))
      (fun h => hdb (Subtype.ext h))
    exact conj_word_cyc hb (G1_wp he w) w1 w2 w3
  · obtain ⟨c1, c2, c3, c4⟩ := cyc_of_isCyc dW_cyc
    have hb : cyc3 dA dB dC ∈ G1 e := by
      rw [← c4]; exact hcomm _ _ (hs _ _) (hconj _ _ (hs _ _))
    refine cyc_all (G1 e) {c | lab c.1 = 22} c1 (by decide +kernel) ?_ x h y
      ((sc_lab_one h1).trans h) z ((sc_lab_one h2).trans h) hxy hyz hxz
    intro d hd hda hdb
    obtain ⟨w, -, w1, w2, w3⟩ := diag_words d.1 d.2 hd (fun h => hda (Subtype.ext h))
      (fun h => hdb (Subtype.ext h))
    exact conj_word_cyc hb (G1_wp he w) w1 w2 w3

end one

/-! ### Second step: the other clusters -/

section two

variable {L : Type} [Countable L] (e : ℕ → L)

/-- Pairs `a < b` of indices. -/
abbrev Pr : Type := {p : ℕ × ℕ // p.1 < p.2}

/-- The embedding of the cube with two indices onto the layers `0, ±e a, ±e b, ±∞`. -/
def pr (j : Pr) : Fin 2 → L := ![e j.1.1, e j.1.2]

/-- The pairs with first index `a`. -/
def row (a : ℕ) : Set Pr := {j | j.1.1 = a}

/-- The cells all of whose finite coordinates have index less than `a`. -/
def core (a : ℕ) : Set (Cell L) := {c | ∀ i s n, c.coord i = .slice s (e n) → n < a}

/-- permutations which can be put on any set of pairs in one row, without moving the core -/
def G : Subgroup (Equiv.Perm (Cell (Fin 2))) := ⨅ a, Rep (Cls (pr e) (core e a)) (row a)

/-- permutations which can be put on any set of pairs -/
def R2 : Subgroup (Equiv.Perm (Cell (Fin 2))) := Rep (Cls (pr e) ∅) Set.univ

variable {e} (he : Function.Injective e)
include he

omit [Countable L] in
theorem pre_pr (j : Pr) (s : Bool) (N : Set ℕ) :
    Layer.map (pr e j) ⁻¹' sl e s N =
      {l | (l = .slice s 0 ∧ j.1.1 ∈ N) ∨ (l = .slice s 1 ∧ j.1.2 ∈ N)} := by
  ext l
  simp only [Set.mem_preimage, sl, Set.mem_ofPred_eq]
  cases l with
  | center => simp [Layer.map]
  | face _ => simp [Layer.map]
  | slice t k =>
    fin_cases k
    · simp only [Layer.map, pr, Layer.slice.injEq]
      constructor
      · rintro ⟨n, hn, h1, h2⟩
        have h2 : j.1.1 = n := he h2
        exact Or.inl ⟨⟨h1, rfl⟩, h2 ▸ hn⟩
      · rintro (⟨⟨h1, -⟩, h2⟩ | ⟨⟨-, h1⟩, -⟩)
        · exact ⟨_, h2, h1, rfl⟩
        · exact absurd h1 (by decide)
    · simp only [Layer.map, pr, Layer.slice.injEq]
      constructor
      · rintro ⟨n, hn, h1, h2⟩
        have h2 : j.1.2 = n := he h2
        exact Or.inr ⟨⟨h1, rfl⟩, h2 ▸ hn⟩
      · rintro (⟨⟨-, h1⟩, -⟩ | ⟨⟨h1, -⟩, h2⟩)
        · exact absurd h1 (by decide)
        · exact ⟨_, h2, h1, rfl⟩

theorem turn_pre_first (j : Pr) (i : Axis) (s : Bool) (N : Set ℕ) (h1 : j.1.1 ∈ N)
    (h2 : j.1.2 ∉ N) : turn i (Layer.map (pr e j) ⁻¹' sl e s N) = quarterTurn i (.slice s 0) := by
  rw [pre_pr he, quarterTurn]; congr 1; ext l; simp [h1, h2]

theorem turn_pre_second (j : Pr) (i : Axis) (s : Bool) (N : Set ℕ) (h1 : j.1.1 ∉ N)
    (h2 : j.1.2 ∈ N) : turn i (Layer.map (pr e j) ⁻¹' sl e s N) = quarterTurn i (.slice s 1) := by
  rw [pre_pr he, quarterTurn]; congr 1; ext l; simp [h1, h2]

theorem turn_pre_none (j : Pr) (i : Axis) (s : Bool) (N : Set ℕ) (h1 : j.1.1 ∉ N)
    (h2 : j.1.2 ∉ N) : turn i (Layer.map (pr e j) ⁻¹' sl e s N) = 1 := by
  rw [pre_pr he, ← turn_empty i]; congr 1; ext l; simp [h1, h2]

omit [Countable L] he in
theorem sl_core {a : ℕ} {N : Set ℕ} (hN : ∀ n ∈ N, a ≤ n) (i : Axis) (s : Bool) :
    ∀ c ∈ core e a, c.coord i ∉ sl e s N := by
  rintro c hc ⟨n, hn, h⟩
  exact absurd (hc i s n h) (not_lt.2 (hN n hn))

theorem G_comm (i i' : Axis) (s t : Bool) :
    wp (commW [(i, .slice s 0)] [(i', .slice t 1)]) ∈ G e := by
  classical
  rw [G, Subgroup.mem_iInf]
  intro a E hE
  have hu := turn_mem_cls (pr e) (U := core e a) i (sl e s {a})
    (sl_core (by rintro n rfl; exact le_rfl) i s)
  have hv := turn_mem_cls (pr e) (U := core e a) i' (sl e t {b | ∃ j ∈ E, j.1.2 = b})
    (sl_core (by
      rintro n ⟨j, hj, rfl⟩
      have h1 : j.1.1 = a := hE hj
      have h2 := j.2
      omega) i' t)
  have hprod := mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv)
  convert hprod using 1
  funext j
  rw [wp_commW]
  simp only [Pi.mul_apply, Pi.inv_apply, wp, one_mul]
  have hlt := j.2
  by_cases hj : j ∈ E
  · have h1 : j.1.1 = a := hE hj
    rw [turn_pre_first he j i s _ h1 (by
        intro h
        have h : j.1.2 = a := h
        omega),
      turn_pre_second he j i' t {b | ∃ j ∈ E, j.1.2 = b} (by
        rintro ⟨k, hk, h⟩
        have h3 : k.1.1 = a := hE hk
        have h4 := k.2
        omega) ⟨j, hj, rfl⟩]
    simp [ind, hj]
  · have hnone : j.1.1 ∉ ({a} : Set ℕ) ∧ j.1.2 ∉ ({a} : Set ℕ) ∨
        j.1.1 ∉ {b | ∃ j ∈ E, j.1.2 = b} ∧ j.1.2 ∉ {b | ∃ j ∈ E, j.1.2 = b} := by
      by_cases h1 : j.1.1 = a
      · right
        constructor
        · rintro ⟨k, hk, h⟩
          have h3 : k.1.1 = a := hE hk
          have h4 := k.2
          omega
        · rintro ⟨k, hk, h⟩
          have h3 : k.1.1 = a := hE hk
          apply hj
          have : j = k := Subtype.ext (Prod.ext (h1.trans h3.symm) h.symm)
          rwa [this]
      · by_cases h2 : j.1.2 = a
        · right
          constructor
          · rintro ⟨k, hk, h⟩
            have h3 : k.1.1 = a := hE hk
            have h4 := k.2
            omega
          · rintro ⟨k, hk, h⟩
            have h3 : k.1.1 = a := hE hk
            have h4 := k.2
            omega
        · exact Or.inl ⟨h1, h2⟩
    rcases hnone with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [turn_pre_none he j i s _ h1 h2]; simp [ind, hj]
    · rw [turn_pre_none he j i' t _ h1 h2]; simp [ind, hj]

theorem G_conj (l : Axis × Layer (Fin 2)) (hl : IsSliceLetter l) (r : Equiv.Perm (Cell (Fin 2)))
    (hr : r ∈ G e) : quarterTurn l.1 l.2 * r * (quarterTurn l.1 l.2)⁻¹ ∈ G e := by
  rw [G, Subgroup.mem_iInf] at hr ⊢
  intro a
  obtain ⟨i, l⟩ := l
  cases l with
  | center => exact absurd rfl hl.1
  | face s => exact absurd hl.2 (by simp [Layer.isFace])
  | slice s k =>
    fin_cases k
    · refine rep_conj (turn_mem_cls (pr e) (U := core e a) i (sl e s {a})
        (sl_core (by rintro n rfl; exact le_rfl) i s)) (fun j hj => ?_) (hr a)
      have h1 : j.1.1 = a := hj
      have h2 := j.2
      exact turn_pre_first he j i s _ h1 (by
        intro h
        have h : j.1.2 = a := h
        omega)
    · refine rep_conj (turn_mem_cls (pr e) (U := core e a) i (sl e s {b | a < b})
        (sl_core (fun n hn => le_of_lt hn) i s)) (fun j hj => ?_) (hr a)
      have h1 : j.1.1 = a := hj
      have h2 := j.2
      exact turn_pre_second he j i s _ (by
        intro h
        have h : a < j.1.1 := h
        omega) (show a < j.1.2 by omega)

omit [Countable L] in
theorem core_cover (c : Cell L) : ∃ n, c ∈ core e n := by
  have h : ∀ i, ∃ n, ∀ s m, c.coord i = .slice s (e m) → m < n := by
    intro i
    by_cases h : ∃ s m, c.coord i = .slice s (e m)
    · obtain ⟨s, m, h⟩ := h
      refine ⟨m + 1, fun s' m' h' => ?_⟩
      rw [h] at h'
      have : m = m' := he (Layer.slice.inj h').2
      omega
    · exact ⟨0, fun s m h' => absurd ⟨s, m, h'⟩ h⟩
  choose N hN using h
  refine ⟨N .x + N .y + N .z, fun i s n hi => ?_⟩
  have := hN i s n hi
  cases i <;> omega

omit [Countable L] he in
theorem core_mono : Monotone (core e) := fun _ _ hab _ hc i s n h => (hc i s n h).trans_le hab

/-- All pairs can be treated at once, row by row. -/
theorem phase (κ : Pr → Equiv.Perm (Cell (Fin 2))) (hκ : ∀ j, κ j ∈ G e) :
    κ ∈ Cls (pr e) ∅ := by
  classical
  have hrow : ∀ a, (fun j => if j.1.1 = a then κ j else 1) ∈ Cls (pr e) (core e a) := by
    intro a
    refine mem_of_values _ (row a) _ (fun j hj => ?_) (fun j hj => ?_)
    · have h1 : j.1.1 = a := hj
      simp only [h1, ite_true]
      exact (Subgroup.mem_iInf.1 (hκ j)) a
    · have h1 : ¬ j.1.1 = a := hj
      simp only [h1, ite_false]
  intro f
  choose S hS1 hS2 hS3 using hrow
  let F : ℕ → Config L := fun n => Nat.rec f (fun a h => S a h) n
  have F1 : ∀ n, Run (core e n) (F n) (F (n + 1)) := fun n => hS1 n (F n)
  have F2 : ∀ n j, pull (pr e j) (F n) =
      act (if j.1.1 < n then κ j else 1) (pull (pr e j) f) := by
    intro n j
    induction n with
    | zero => simp [F]
    | succ n ih =>
      have h := hS2 n (F n) j
      show pull (pr e j) (S n (F n)) = _
      rw [h, ih, ← act_mul]
      congr 1
      rcases lt_trichotomy j.1.1 n with h1 | h1 | h1
      · simp [h1, h1.ne, Nat.lt_succ_of_lt h1]
      · simp [h1]
      · have h2 : ¬ j.1.1 < n + 1 := by omega
        simp [h1.ne', h1.not_gt, h2]
  have F3 : ∀ n m, n ≤ m → ∀ c ∈ core e n, F m c = F n c := by
    intro n m hnm c hc
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => rw [← ih]; exact (F1 m).agree c (core_mono hnm hc)
  choose N hN using core_cover he
  have F4 : ∀ m c, N c ≤ m → F (N c) c = F m c := fun m c h => (F3 _ _ h c (hN c)).symm
  have F5 : IsLegal f → ∀ n, IsLegal (F n) := by
    intro hl n
    induction n with
    | zero => exact hl
    | succ n ih => exact hS3 n (F n) ih
  refine ⟨fun c => F (N c) c, ?_, ?_, fun hl c => F5 hl _ c⟩
  · have := run_omega F (core e) core_mono (core_cover he) F1 (fun c => F (N c) c) (by
      intro n c hc
      show F (N c) c = F n c
      rw [F4 (max n (N c)) c (le_max_right _ _)]
      exact F3 _ _ (le_max_left _ _) c hc)
    exact this.mono (Set.empty_subset _)
  · intro j
    funext c
    have h1 := congrFun (F2 (max (j.1.1 + 1) (N (c.map (pr e j)))) j) c
    have h2 : j.1.1 < max (j.1.1 + 1) (N (c.map (pr e j))) :=
      (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    simp only [h2, ite_true] at h1
    rw [← h1]
    exact F4 _ _ (le_max_right _ _)

theorem G_le_R2 : G e ≤ R2 e := by
  classical
  intro r hr E _
  refine phase he _ fun j => ?_
  by_cases h : j ∈ E
  · simpa [ind, h] using hr
  · simp [ind, h, one_mem]

omit he in
theorem R2_conj_face (i : Axis) (s : Bool) (r : Equiv.Perm (Cell (Fin 2))) (hr : r ∈ R2 e) :
    quarterTurn i (.face s) * r * (quarterTurn i (.face s))⁻¹ ∈ R2 e := by
  refine rep_conj (turn_mem_cls (pr e) (U := ∅) i {.face s}
    (fun c hc => absurd hc (Set.notMem_empty c))) (fun n _ => ?_) hr
  rw [quarterTurn]; congr 1
  ext l; cases l <;> simp [Layer.map]

theorem R2_cyc_aux (V : List (Axis × Layer (Fin 2))) (hV : wp V ∈ G e) (a b c : Cell (Fin 2))
    (hW : IsCyc (commW V (conjW [(.x, .face true)] sW)) a.1 b.1 c.1)
    (W : List (List (Axis × Layer (Fin 2))))
    (hwords : ∀ p : Point (Fin 2), p.IsCell → lab p = lab a.1 → p ≠ a.1 → p ≠ b.1 → p ≠ c.1 →
      ∃ w ∈ W, (∀ l ∈ w, IsSliceLetter l) ∧ ev (conjW w sW) a.1 = a.1 ∧
      ev (conjW w sW) b.1 = b.1 ∧ ev (conjW w sW) c.1 = p) (hb : lab b.1 = lab a.1) :
    ∀ x y z : Cell (Fin 2), lab x.1 = lab a.1 → lab y.1 = lab a.1 → lab z.1 = lab a.1 →
      x ≠ y → y ≠ z → x ≠ z → cyc3 x y z ∈ R2 e := by
  obtain ⟨c1, c2, c3, c4⟩ := cyc_of_isCyc hW
  have hs : wp sW ∈ G e := G_comm he _ _ _ _
  have hbase : cyc3 a b c ∈ R2 e := by
    rw [← c4, wp_commW]
    have h1 := G_le_R2 he hV
    have h2 : wp (conjW [(.x, .face true)] sW) ∈ R2 e := by
      rw [wp_conjW]
      simpa [wp] using R2_conj_face .x true _ (G_le_R2 he hs)
    exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)
  have hall := cyc_all (R2 e) {c | lab c.1 = lab a.1} c1 hb ?_
  · intro x y z hx hy hz; exact hall x hx y hy z hz
  · intro d hd hda hdb
    by_cases hdc : d = c
    · rw [hdc]; exact hbase
    obtain ⟨w, -, w0, w1, w2, w3⟩ := hwords d.1 d.2 hd (fun h => hda (Subtype.ext h))
      (fun h => hdb (Subtype.ext h)) (fun h => hdc (Subtype.ext h))
    have hw : wp (conjW w sW) ∈ R2 e := by
      rw [wp_conjW]
      exact G_le_R2 he (conj_wp_mem {l | IsSliceLetter l} (G_conj he) w w0 _ hs)
    exact conj_word_cyc hbase (fun r hr => mul_mem (mul_mem hw hr) (inv_mem hw)) w1 w2 w3

theorem R2_cyc (x y z : Cell (Fin 2)) (hx : lab x.1 = lab pA.1 ∨ lab x.1 = lab nA.1)
    (h1 : SameCluster x y) (h2 : SameCluster x z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    cyc3 x y z ∈ R2 e := by
  have e1 := sc_lab_two h1
  have e2 := sc_lab_two h2
  rcases hx with h | h
  · exact R2_cyc_aux he pV (G_comm he _ _ _ _) pA pB pC pW_cyc posWords pos_words
      (by decide +kernel) x y z h (e1.trans h) (e2.trans h) hxy hyz hxz
  · exact R2_cyc_aux he nV (G_comm he _ _ _ _) nA nB nC nW_cyc negWords neg_words
      (by decide +kernel) x y z h (e1.trans h) (e2.trans h) hxy hyz hxz

end two

theorem pr_injective {L : Type} {e : ℕ → L} (he : Function.Injective e) (j : Pr) :
    Function.Injective (pr e j) := by
  have h := j.2
  have hne : e j.1.1 ≠ e j.1.2 := fun h' => absurd (he h') h.ne
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab hne
  · exact absurd hab.symm hne
  · rfl

/-- Every cell of `Q_L` lies in one of the small cubes. -/
theorem cell_cover {L : Type} {e : ℕ → L} (he : Function.Surjective e) (c : Cell L) :
    ∃ (j : Pr) (c' : Cell (Fin 2)), c'.map (pr e j) = c := by
  have two : ∀ m n : ℕ, ∃ (j : Pr) (a b : Fin 2), pr e j a = e m ∧ pr e j b = e n := by
    intro m n
    rcases lt_trichotomy m n with h | h | h
    · exact ⟨⟨(m, n), h⟩, 0, 1, rfl, rfl⟩
    · subst h; exact ⟨⟨(m, m + 1), Nat.lt_succ_self m⟩, 0, 0, rfl, rfl⟩
    · exact ⟨⟨(n, m), h⟩, 1, 0, rfl, rfl⟩
  have idx : ∀ l : Layer L, ∃ m : ℕ, ∀ (j : Pr) (a : Fin 2), pr e j a = e m →
      ∃ l' : Layer (Fin 2), l'.map (pr e j) = l := by
    intro l
    cases l with
    | center => exact ⟨0, fun _ _ _ => ⟨.center, rfl⟩⟩
    | face s => exact ⟨0, fun _ _ _ => ⟨.face s, rfl⟩⟩
    | slice s l =>
      obtain ⟨m, rfl⟩ := he l
      exact ⟨m, fun j a h => ⟨.slice s a, by rw [Layer.map, h]⟩⟩
  have face : ∀ l : Layer L, l.isFace = true → ∀ j : Pr,
      ∃ l' : Layer (Fin 2), l'.map (pr e j) = l := by
    intro l hl j
    cases l with
    | center => simp [Layer.isFace] at hl
    | slice s l => simp [Layer.isFace] at hl
    | face s => exact ⟨.face s, rfl⟩
  have main : ∃ (j : Pr) (x y z : Layer (Fin 2)), x.map (pr e j) = c.1.x ∧
      y.map (pr e j) = c.1.y ∧ z.map (pr e j) = c.1.z := by
    obtain ⟨mx, hx⟩ := idx c.1.x
    obtain ⟨my, hy⟩ := idx c.1.y
    obtain ⟨mz, hz⟩ := idx c.1.z
    rcases c.2 with ⟨h, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
    · obtain ⟨j, a, b, h1, h2⟩ := two my mz
      obtain ⟨x, hx⟩ := face _ h j
      obtain ⟨y, hy⟩ := hy j a h1
      obtain ⟨z, hz⟩ := hz j b h2
      exact ⟨j, x, y, z, hx, hy, hz⟩
    · obtain ⟨j, a, b, h1, h2⟩ := two mx mz
      obtain ⟨x, hx⟩ := hx j a h1
      obtain ⟨y, hy⟩ := face _ h j
      obtain ⟨z, hz⟩ := hz j b h2
      exact ⟨j, x, y, z, hx, hy, hz⟩
    · obtain ⟨j, a, b, h1, h2⟩ := two mx my
      obtain ⟨x, hx⟩ := hx j a h1
      obtain ⟨y, hy⟩ := hy j b h2
      obtain ⟨z, hz⟩ := face _ h j
      exact ⟨j, x, y, z, hx, hy, hz⟩
  obtain ⟨j, x, y, z, hx, hy, hz⟩ := main
  have hp : (⟨x, y, z⟩ : Point (Fin 2)).map (pr e j) = c.1 := Point.ext hx hy hz
  refine ⟨j, ⟨⟨x, y, z⟩, ?_⟩, Subtype.ext hp⟩
  rw [← Point.isCell_map (pr e j), hp]; exact c.2

/-! ### Accessible configurations are standard -/

theorem solvedColor_map {M L : Type} (e : M → L) (c : Cell M) :
    solved L (c.map e) = solved M c := by
  obtain ⟨⟨x, y, z⟩, hc⟩ := c
  rcases x with _ | _ | (_ | _) <;> rcases y with _ | _ | (_ | _) <;>
    rcases z with _ | _ | (_ | _) <;>
    simp [Cell.map, Point.map, Layer.map, solved, Point.solvedColor]

/-- The group generated by the twists. -/
def TG (L : Type) : Subgroup (Equiv.Perm (Cell L)) :=
  Subgroup.closure {σ | ∃ i a, σ = quarterTurn i a}

theorem basic_mem {L : Type} {σ : Equiv.Perm (Cell L)} (h : IsBasicTwist σ) : σ ∈ TG L := by
  obtain ⟨i, a, h⟩ := h
  have h0 : quarterTurn i a ∈ TG L := Subgroup.subset_closure ⟨i, a, rfl⟩
  rcases h with rfl | rfl | rfl
  · exact h0
  · exact pow_mem h0 _
  · exact pow_mem h0 _

theorem TG_sc {L : Type} {σ : Equiv.Perm (Cell L)} (h : σ ∈ TG L) : ∀ c, SameCluster c (σ c) := by
  induction h using Subgroup.closure_induction with
  | mem σ h => obtain ⟨i, a, rfl⟩ := h; exact sc_step i a
  | one => intro c; exact Relation.ReflTransGen.refl
  | mul σ τ _ _ h1 h2 => intro c; exact sc_trans (h2 c) (h1 _)
  | inv σ _ h => intro c; exact sc_symm (by simpa using h (σ⁻¹ c))

theorem center_rot_fix {L : Type} {c : Cell L} (hc : IsCenter c) {i : Axis}
    (hi : c.coord i ≠ .center) : c.rot i = c := by
  obtain ⟨⟨x, y, z⟩, hc'⟩ := c
  apply Subtype.ext
  cases i <;> simp only [IsCenter, Cell.coord, Point.coord, Cell.rot, Point.rot] at * <;>
    simp_all [Layer.neg]

theorem center_turn {L : Type} {c : Cell L} (hc : IsCenter c) (i : Axis) :
    quarterTurn i .center c = cubeRotation i c := by
  rw [cubeRotation, turn_apply_mem (Set.mem_univ _)]
  by_cases h : c.coord i = .center
  · rw [quarterTurn, turn_apply_mem (by simpa using h)]
  · rw [quarterTurn, turn_apply_not_mem (by simpa using h), center_rot_fix hc h]

theorem center_turn_ne {L : Type} {c : Cell L} (hc : IsCenter c) (i : Axis) {a : Layer L}
    (ha : a ≠ .center) : quarterTurn i a c = c := by
  by_cases h : c.coord i = a
  · rw [quarterTurn, turn_apply_mem (by simpa using h), center_rot_fix hc (h ▸ ha)]
  · rw [quarterTurn, turn_apply_not_mem (by simpa using h)]

theorem TG_center {L : Type} {σ : Equiv.Perm (Cell L)} (h : σ ∈ TG L) :
    ∃ ρ ∈ Subgroup.closure (Set.range (cubeRotation (L := L))),
      ∀ c, IsCenter c → σ c = ρ c := by
  induction h using Subgroup.closure_induction with
  | mem σ h =>
    obtain ⟨i, a, rfl⟩ := h
    by_cases ha : a = .center
    · subst ha
      exact ⟨cubeRotation i, Subgroup.subset_closure ⟨i, rfl⟩, fun c hc => center_turn hc i⟩
    · exact ⟨1, one_mem _, fun c hc => center_turn_ne hc i ha⟩
  | one => exact ⟨1, one_mem _, fun _ _ => rfl⟩
  | mul σ τ _ hτ h1 h2 =>
    obtain ⟨ρ1, m1, h1⟩ := h1
    obtain ⟨ρ2, m2, h2⟩ := h2
    refine ⟨ρ1 * ρ2, mul_mem m1 m2, fun c hc => ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1 _ (sc_center (TG_sc hτ c) hc), h2 c hc]
  | inv σ hσ h =>
    obtain ⟨ρ, m, h⟩ := h
    refine ⟨ρ⁻¹, inv_mem m, fun c hc => ?_⟩
    have h1 := h (σ⁻¹ c) (sc_center (TG_sc (inv_mem hσ) c) hc)
    rw [show σ (σ⁻¹ c) = c by simp] at h1
    exact (Equiv.Perm.inv_eq_iff_eq.2 h1).symm

/-- On a finite set of cells invariant under the twists, every stage of a run is obtained by
finitely many twists, provided it is legal there. -/
theorem run_finite {L : Type} {θ : Ordinal.{0}} {s : Ordinal.{0} → Equiv.Perm (Cell L)}
    {F : Ordinal.{0} → Config L} (hs : ∀ η < θ, IsBasicTwist (s η)) (h0 : F 0 = solved L)
    (hr : IsRun θ s F) (C : Set (Cell L)) (hC : C.Finite)
    (hCi : ∀ c ∈ C, ∀ d, SameCluster c d → d ∈ C) :
    ∀ η ≤ θ, (∀ c ∈ C, F η c ≠ none) → ∃ σ ∈ TG L, ∀ c ∈ C, F η c = solved L (σ c) := by
  intro η
  induction η using Ordinal.limitRecOn with
  | zero => intro _ _; exact ⟨1, one_mem _, fun c _ => by rw [h0]; rfl⟩
  | add_one η ih =>
    intro hη hl
    have hlt : η < θ := lt_of_lt_of_le (lt_add_one η) hη
    have hst : F (η + 1) = act (s η) (F η) := hr.1 η hlt
    have hm := basic_mem (hs η hlt)
    obtain ⟨σ, h1, h2⟩ := ih hlt.le (fun c hc => by
      have := hl (s η c) (hCi c hc _ (TG_sc hm c))
      rw [hst] at this
      simpa [act] using this)
    refine ⟨σ * (s η)⁻¹, mul_mem h1 (inv_mem hm), fun c hc => ?_⟩
    rw [hst]
    exact h2 _ (hCi c hc _ (TG_sc (inv_mem hm) c))
  | limit μ hμ ih =>
    intro hη hl
    have h1 : ∀ c ∈ C, ∃ β < μ, ∀ η, β ≤ η → η < μ → F η c = F μ c := by
      intro c hc
      obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (hl c hc)
      obtain ⟨β, hβ, h⟩ := (hr.2 μ hη hμ c γ).1 hγ
      exact ⟨β, hβ, fun η h1 h2 => by rw [h η h1 h2, hγ]⟩
    have h2 : ∃ β < μ, ∀ c ∈ C, F β c = F μ c := by
      have h3 : ∀ D : Set (Cell L), D.Finite → D ⊆ C →
          ∃ β < μ, ∀ c ∈ D, ∀ η, β ≤ η → η < μ → F η c = F μ c := by
        intro D hD
        induction D, hD using Set.Finite.induction_on with
        | empty =>
          intro _
          have h0 : 0 < μ := by
            rcases eq_or_ne μ 0 with h | h
            · subst h; exact absurd isMin_bot hμ.not_isMin
            · exact pos_iff_ne_zero.2 h
          exact ⟨0, h0, fun c hc => absurd hc (Set.notMem_empty c)⟩
        | @insert a D _ _ ihD =>
          intro hsub
          obtain ⟨β1, hβ1, h4⟩ := ihD fun x hx => hsub (Set.mem_insert_of_mem _ hx)
          obtain ⟨β2, hβ2, h5⟩ := h1 a (hsub (Set.mem_insert _ _))
          refine ⟨max β1 β2, max_lt hβ1 hβ2, fun c hc η h6 h7 => ?_⟩
          rcases Set.mem_insert_iff.1 hc with rfl | hc
          · exact h5 η ((le_max_right _ _).trans h6) h7
          · exact h4 c hc η ((le_max_left _ _).trans h6) h7
      obtain ⟨β, hβ, h⟩ := h3 C hC subset_rfl
      exact ⟨β, hβ, fun c hc => h c hc β le_rfl hβ⟩
    obtain ⟨β, hβ, h3⟩ := h2
    obtain ⟨σ, m, h4⟩ := ih β hβ (hβ.le.trans hη) (fun c hc => by rw [h3 c hc]; exact hl c hc)
    exact ⟨σ, m, fun c hc => by rw [← h3 c hc, h4 c hc]⟩

theorem accessible_standard {L : Type} [Countable L] [Infinite L] {f : Config L}
    (h : IsAccessible f) : IsStandard f := by
  obtain ⟨hl, θ, s, F, hs, h0, hr, hf⟩ := h
  obtain ⟨φ⟩ := nonempty_denumerable L
  let e : ℕ → L := (Denumerable.eqv L).symm
  have he : Function.Injective e := (Denumerable.eqv L).symm.injective
  have hsu : Function.Surjective e := (Denumerable.eqv L).symm.surjective
  have key : ∀ j : Pr, ∃ σ ∈ TG L, ∀ c : Cell (Fin 2),
      f (c.map (pr e j)) = solved L (σ (c.map (pr e j))) := by
    intro j
    obtain ⟨σ, m, h⟩ := run_finite hs h0 hr (Set.range (Cell.map (pr e j))) (Set.finite_range _)
      (by
        rintro _ ⟨c, rfl⟩ d hd
        obtain ⟨d', rfl, -⟩ := sc_of_map hd
        exact ⟨d', rfl⟩) θ le_rfl (fun c _ => by rw [hf]; exact hl c)
    exact ⟨σ, m, fun c => by rw [← hf]; exact h _ ⟨c, rfl⟩⟩
  refine ⟨hl, ?_, ?_⟩
  · intro c hc γ
    obtain ⟨j, c, rfl⟩ := cell_cover hsu c
    obtain ⟨σ, m, h⟩ := key j
    rw [center_iff_map] at hc
    have h1 : {d | SameCluster (c.map (pr e j)) d ∧ f d = some γ} =
        {d | SameCluster (c.map (pr e j)) d ∧ act σ⁻¹ (solved L) d = some γ} := by
      ext d
      refine and_congr_right fun hd => ?_
      obtain ⟨d', rfl, -⟩ := sc_of_map hd
      rw [h]; simp [act]
    rw [h1, act_count _ (TG_sc (inv_mem m)), ← count_pull (pr_injective he j)]
    have h2 : pull (pr e j) (solved L) = solved (Fin 2) := by
      funext c; exact solvedColor_map _ _
    rw [h2]; exact solved_count_two c hc γ
  · obtain ⟨σ, m, h⟩ := key ⟨(0, 1), Nat.zero_lt_one⟩
    obtain ⟨ρ, m', h'⟩ := TG_center m
    refine ⟨ρ, m', fun c hc => ?_⟩
    have hcov : ∃ c', Cell.map (pr e ⟨(0, 1), Nat.zero_lt_one⟩) c' = c := by
      obtain ⟨j, d, rfl⟩ := cell_cover hsu c
      rw [center_iff_map] at hc
      have hm : ∀ a : Layer (Fin 2), a = .center ∨ a.isFace = true →
          a.map (pr e ⟨(0, 1), Nat.zero_lt_one⟩) = a.map (pr e j) := by
        intro a ha
        cases a <;> simp_all [Layer.map, Layer.isFace]
      refine ⟨d, Subtype.ext (Point.ext (hm _ ?_) (hm _ ?_) (hm _ ?_))⟩ <;>
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases d.2 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> simp_all [Layer.isFace]
    obtain ⟨c', rfl⟩ := hcov
    rw [h, h' _ hc]

/-! ### Standard configurations are accessible -/

theorem run_accessible {L : Type} {f : Config L} (hl : IsLegal f) (h : Run ∅ (solved L) f) :
    IsAccessible f := by
  classical
  obtain ⟨θ, F, h0, h1, h2, h3, -⟩ := h
  choose! s hs1 hs2 using h2
  exact ⟨hl, θ, s, F, hs1, h0, ⟨hs2, h3⟩, h1⟩

theorem run_TG {L : Type} {σ : Equiv.Perm (Cell L)} (h : σ ∈ TG L) :
    ∀ f, Run ∅ f (act σ f) := by
  have hb : ∀ τ : Equiv.Perm (Cell L), IsBasicTwist τ → ∀ f, Run ∅ f (act τ f) :=
    fun τ hτ f => Run.single f hτ (fun c hc => absurd hc (Set.notMem_empty c))
  have h' : σ ∈ (TG L).toSubmonoid := h
  clear h
  rw [TG, Subgroup.closure_toSubmonoid] at h'
  induction h' using Submonoid.closure_induction with
  | mem σ h =>
    apply hb
    rcases h with ⟨i, a, rfl⟩ | ⟨i, a, h⟩
    · exact ⟨i, a, Or.inl rfl⟩
    · refine ⟨i, a, Or.inr (Or.inr ?_)⟩
      have h3 : (quarterTurn i a)⁻¹ = quarterTurn i a ^ 3 := turn_inv _ _
      rw [← h3, ← h, inv_inv]
  | one => intro f; rw [act_one]; exact Run.refl _ _
  | mul σ τ _ _ h1 h2 => intro f; rw [act_mul]; exact (h2 f).trans (h1 _)

theorem center_realise {L : Type} {ρ : Equiv.Perm (Cell L)}
    (h : ρ ∈ Subgroup.closure (Set.range (cubeRotation (L := L)))) :
    ∃ τ ∈ TG L, ∀ c, IsCenter c → τ c = ρ c := by
  induction h using Subgroup.closure_induction with
  | mem σ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨quarterTurn i .center, Subgroup.subset_closure ⟨i, _, rfl⟩,
      fun c hc => center_turn hc i⟩
  | one => exact ⟨1, one_mem _, fun _ _ => rfl⟩
  | mul σ τ _ _ h1 h2 =>
    obtain ⟨ρ1, m1, h1⟩ := h1
    obtain ⟨ρ2, m2, h2⟩ := h2
    refine ⟨ρ1 * ρ2, mul_mem m1 m2, fun c hc => ?_⟩
    have h3 := sc_center (TG_sc m2 c) hc
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1 _ h3, h2 c hc]
  | inv σ _ h =>
    obtain ⟨τ, m, h⟩ := h
    refine ⟨τ⁻¹, inv_mem m, fun c hc => ?_⟩
    have h1 := h (τ⁻¹ c) (sc_center (TG_sc (inv_mem m) c) hc)
    rw [show τ (τ⁻¹ c) = c by simp] at h1
    exact (Equiv.Perm.inv_eq_iff_eq.2 h1).symm

theorem standard_accessible {L : Type} [Countable L] [Infinite L] {g : Config L}
    (hg : IsStandard g) : IsAccessible g := by
  classical
  obtain ⟨φ⟩ := nonempty_denumerable L
  let e : ℕ → L := (Denumerable.eqv L).symm
  have he : Function.Injective e := (Denumerable.eqv L).symm.injective
  have hsu : Function.Surjective e := (Denumerable.eqv L).symm.surjective
  obtain ⟨hgl, hgc, ρ, hρ, hρg⟩ := hg
  have hcount : ∀ f : Config L, IsStandard f → ∀ {M : Type} (p : M → L), Function.Injective p →
      ∀ x : Cell M, ¬ IsCenter x →
      ∀ γ, {d | SameCluster x d ∧ pull p f d = some γ}.ncard = 4 := by
    intro f hf M p hp x hx γ
    rw [count_pull hp]; exact hf.2.1 _ (by rwa [center_iff_map]) γ
  have hgs : IsStandard g := ⟨hgl, hgc, ρ, hρ, hρg⟩
  -- the center cluster
  obtain ⟨τ, hτ, hτρ⟩ := center_realise hρ
  have r0 : Run ∅ (solved L) (act τ⁻¹ (solved L)) := run_TG (inv_mem hτ) _
  have hl0 : IsLegal (act τ⁻¹ (solved L)) := fun c => by simp [act, solved]
  have hs0 := accessible_standard (run_accessible hl0 r0)
  have hc0 : ∀ c, IsCenter c → act τ⁻¹ (solved L) c = g c := by
    intro c hc; rw [hρg c hc, ← hτρ c hc]; simp [act]
  generalize act τ⁻¹ (solved L) = f0 at r0 hl0 hs0 hc0
  -- cross and diagonal clusters
  have one_inj : ∀ n, Function.Injective (one e n) := fun n a b _ => Subsingleton.elim a b
  have h1 : ∀ n, ∃ σ ∈ G1 e, pull (one e n) g = act σ (pull (one e n) f0) := by
    intro n
    refine balance (G1 e) (fun x => ¬ IsCenter x) (fun x y z => G1_cyc he x y z) ?_
      (pull (one e n) g) (fun c => hgl _) (hcount g hgs _ (one_inj n)) _ _ le_rfl (fun c => hl0 _)
      (hcount f0 hs0 _ (one_inj n)) ?_
    · intro x y hxy hx hy; exact hx (sc_center (sc_symm hxy) hy)
    · intro x hx
      exact hc0 _ ((center_iff_map _ _).2 (not_not.1 hx))
  choose σ hσ1 hσ2 using h1
  have hσ : σ ∈ Cls (one e) ∅ :=
    mem_of_values _ Set.univ σ (fun n _ => hσ1 n) (fun n hn => absurd (Set.mem_univ n) hn)
  obtain ⟨f1, r1, hf1, hl1⟩ := hσ f0
  have hl1 := hl1 hl0
  have hone : ∀ (n : ℕ) (c : Cell (Fin 1)), f1 (c.map (one e n)) = g (c.map (one e n)) := by
    intro n c
    exact congrFun ((hf1 n).trans (hσ2 n).symm) c
  have hs1 := accessible_standard (run_accessible hl1 (r0.trans r1))
  -- all other clusters
  have h2 : ∀ j, ∃ σ ∈ R2 e, pull (pr e j) g = act σ (pull (pr e j) f1) := by
    intro j
    refine balance (R2 e) (fun x => lab x.1 = lab pA.1 ∨ lab x.1 = lab nA.1)
      (fun x y z => R2_cyc he x y z) ?_
      (pull (pr e j) g) (fun c => hgl _)
      (fun x hx => hcount g hgs _ (pr_injective he j) x (fun hc => ?_)) _ _ le_rfl (fun c => hl1 _)
      (fun x hx => hcount f1 hs1 _ (pr_injective he j) x (fun hc => ?_)) ?_
    · intro x y hxy hx; rw [sc_lab_two hxy]; exact hx
    · have := lab_center_two x.1 x.2 hc; tauto
    · have := lab_center_two x.1 x.2 hc; tauto
    · intro x hx
      push Not at hx
      obtain ⟨k, q, hq, hqx⟩ := lab_two x.1 x.2 hx.1 hx.2
      have hx' : x = Cell.map (fun _ => k) ⟨q, hq⟩ := Subtype.ext hqx.symm
      have hk : ∃ n, pr e j k = e n := ⟨_, (hsu (pr e j k)).choose_spec.symm⟩
      obtain ⟨n, hn⟩ := hk
      have hx2 : x.map (pr e j) = Cell.map (one e n) ⟨q, hq⟩ := by
        rw [hx']
        apply Subtype.ext
        obtain ⟨a, b, c⟩ := q
        have hm : ∀ a : Layer (Fin 1), (a.map fun _ => k).map (pr e j) = a.map (one e n) := by
          intro a; cases a <;> simp [Layer.map, one, hn]
        simp only [Cell.map, Point.map, hm]
      show f1 (x.map (pr e j)) = g (x.map (pr e j))
      rw [hx2]; exact hone n _
  choose ν hν1 hν2 using h2
  have hν : ν ∈ Cls (pr e) ∅ :=
    mem_of_values _ Set.univ ν (fun n _ => hν1 n) (fun n hn => absurd (Set.mem_univ n) hn)
  obtain ⟨f2, r2, hf2, -⟩ := hν f1
  have hfin : f2 = g := by
    funext c
    obtain ⟨j, c, rfl⟩ := cell_cover hsu c
    exact congrFun ((hf2 j).trans (hν2 j).symm) c
  rw [hfin] at r2
  exact run_accessible hgl ((r0.trans r1).trans r2)

theorem solution : Statement := by
  intro L _ _
  ext f
  exact ⟨accessible_standard, standard_accessible⟩
