/-! ### The local model of the two clusters with coordinates `±a`, `±c` -/

/-- Mathematically a cell with coordinates `±a, ±c, ±∞` in some order is given by the positions
(axis and sign) of the symbols `a`, `c`, `∞`. -/
abbrev LocCell : Type :=
  {q : Color × Color × Color // q.1.1 ≠ q.2.1.1 ∧ q.1.1 ≠ q.2.2.1 ∧ q.2.1.1 ≠ q.2.2.1}

/-- Quarter-turn about the axis `i` on signed axes. -/
def mv (i : Fin 3) (t : Color) : Color :=
  if t.1 = i then t else if t.1 = i + 1 then (i + 2, t.2) else (i + 1, !t.2)

/-- Position of the symbol number `k` (`0` is `a`, `1` is `c`, `2` is `∞`). -/
def sy (q : LocCell) (k : Fin 3) : Color :=
  match k with
  | 0 => q.1.1
  | 1 => q.1.2.1
  | 2 => q.1.2.2

theorem mv_axis : ∀ (i : Fin 3) (s t : Color), s.1 ≠ t.1 → (mv i s).1 ≠ (mv i t).1 := by decide

theorem mv_four : ∀ (i : Fin 3) (s : Color), mv i (mv i (mv i (mv i s))) = s := by decide

theorem mv_fix : ∀ (i : Fin 3) (b : Bool) (s : Color), mv i s = (i, b) ↔ s = (i, b) := by decide

/-- Quarter-turn rotation of the local model. -/
def rotQ (i : Fin 3) (q : LocCell) : LocCell :=
  ⟨(mv i q.1.1, mv i q.1.2.1, mv i q.1.2.2),
    mv_axis i _ _ q.2.1, mv_axis i _ _ q.2.2.1, mv_axis i _ _ q.2.2.2⟩

theorem sy_rotQ (i : Fin 3) (q : LocCell) (k : Fin 3) : sy (rotQ i q) k = mv i (sy q k) := by
  fin_cases k <;> rfl

theorem rotQ_four (i : Fin 3) (q : LocCell) : rotQ i (rotQ i (rotQ i (rotQ i q))) = q := by
  apply Subtype.ext
  simp [rotQ, mv_four]

/-- Quarter-turn twist of the layer of the symbol `k` with sign `s` on the axis `i`. -/
def ltw (k i : Fin 3) (s : Bool) : Equiv.Perm LocCell where
  toFun q := if sy q k = (i, s) then rotQ i q else q
  invFun q := if sy q k = (i, s) then rotQ i (rotQ i (rotQ i q)) else q
  left_inv q := by
    by_cases h : sy q k = (i, s)
    · simp [h, sy_rotQ, mv_fix, rotQ_four]
    · simp [h]
  right_inv q := by
    by_cases h : sy q k = (i, s)
    · simp [h, sy_rotQ, mv_fix, rotQ_four]
    · simp [h]

section Emb

variable {L : Type}

/-- The triple in the cube corresponding to a local cell. -/
def embFun (a c : L) (q : LocCell) (j : Fin 3) : Coord L :=
  if q.1.1.1 = j then .lay q.1.1.2 a else if q.1.2.1.1 = j then .lay q.1.2.1.2 c
  else .inf q.1.2.2.2

theorem embFun_isInf (a c : L) (q : LocCell) (j : Fin 3) :
    (embFun a c q j).IsInf ↔ j = q.1.2.2.1 := by
  obtain ⟨⟨⟨p0, s0⟩, ⟨p1, s1⟩, ⟨p2, s2⟩⟩, h1, h2, h3⟩ := q
  simp only at h1 h2 h3
  simp only [embFun]
  split_ifs with h4 h5
  · subst h4; simp [Coord.IsInf, h2]
  · subst h5; simp [Coord.IsInf, h3]
  · simp only [Coord.IsInf, true_iff]
    omega

/-- The cell of the cube corresponding to a local cell. -/
def emb (a c : L) (q : LocCell) : Cell L :=
  ⟨embFun a c q, q.1.2.2.1, (embFun_isInf a c q _).2 rfl, fun j h => (embFun_isInf a c q j).1 h⟩

theorem rotate_embFun (a c : L) (i : Fin 3) (q : LocCell) :
    rotate i (embFun a c q) = embFun a c (rotQ i q) := by
  obtain ⟨⟨⟨p0, s0⟩, ⟨p1, s1⟩, ⟨p2, s2⟩⟩, h1, h2, h3⟩ := q
  simp only at h1 h2 h3
  funext j
  fin_cases i <;> fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | (fin_cases j <;> rfl)

open Classical in
/-- Which local layer a layer of the cube induces on the clusters of `a, c`. -/
noncomputable def kindOf (a c : L) : Coord L → Option Color
  | .inf s => some (2, s)
  | .mid => none
  | .lay s l => if l = a then some (0, s) else if l = c then some (1, s) else none

theorem embFun_eq_iff (a c : L) (hac : a ≠ c) (q : LocCell) (i : Fin 3) (X : Coord L) :
    embFun a c q i = X ↔ ∃ k s, kindOf a c X = some (k, s) ∧ sy q k = (i, s) := by
  obtain ⟨⟨⟨p0, s0⟩, ⟨p1, s1⟩, ⟨p2, s2⟩⟩, h1, h2, h3⟩ := q
  simp only at h1 h2 h3
  have h6 : i = p0 ∨ i = p1 ∨ i = p2 := by omega
  cases X with
  | inf s =>
    simp only [kindOf, Option.some.injEq, Prod.mk.injEq, embFun]
    constructor
    · intro h
      split_ifs at h with h4 h5
      refine ⟨2, s, ⟨rfl, rfl⟩, ?_⟩
      simp only [Coord.inf.injEq] at h
      simp only [sy, h, Prod.mk.injEq, and_true]
      omega
    · rintro ⟨k, s', ⟨rfl, rfl⟩, h⟩
      simp only [sy, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [h2, h3]
  | mid =>
    simp only [kindOf, embFun]
    constructor
    · intro h
      split_ifs at h
    · rintro ⟨k, s', h, _⟩
      cases h
  | lay s l =>
    simp only [kindOf, embFun]
    constructor
    · intro h
      split_ifs at h with h4 h5
      · simp only [Coord.lay.injEq] at h
        exact ⟨0, s, by simp [h.2], by simp [sy, h.1, h4]⟩
      · simp only [Coord.lay.injEq] at h
        refine ⟨1, s, ?_, by simp [sy, h.1, h5]⟩
        rw [ite_eq_right (by rw [← h.2]; exact hac.symm), ite_eq_left h.2.symm]
    · rintro ⟨k, s', h, h'⟩
      split_ifs at h with h4 h5
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [sy, Prod.mk.injEq] at h'
        simp [h'.1, h'.2, h4]
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [sy, Prod.mk.injEq] at h'
        have : p0 ≠ i := by rw [← h'.1]; exact h1
        simp [this, h'.1, h'.2, h5]

/-- The permutation of the local model induced by the layer `X` on the axis `i`. -/
noncomputable def locQ (a c : L) (i : Fin 3) (X : Coord L) : Equiv.Perm LocCell :=
  match kindOf a c X with
  | none => 1
  | some (k, s) => ltw k i s

theorem quarter_emb (a c : L) (hac : a ≠ c) (i : Fin 3) (X : Coord L) (q : LocCell) :
    quarterTwist i X (emb a c q) = emb a c (locQ a c i X q) := by
  have key := embFun_eq_iff a c hac q i X
  apply Subtype.ext
  by_cases h : embFun a c q i = X
  · obtain ⟨k, s, h1, h2⟩ := key.1 h
    simp only [quarterTwist, Equiv.coe_fn_mk, emb, h, ite_true, locQ, h1, ltw, h2]
    exact rotate_embFun a c i q
  · have h2 : locQ a c i X q = q := by
      unfold locQ
      rcases h3 : kindOf a c X with _ | ⟨k, s⟩
      · rfl
      · have : ¬ sy q k = (i, s) := fun h4 => h (key.2 ⟨k, s, h3, h4⟩)
        simp [ltw, this]
    rw [h2]
    simp [quarterTwist, emb, h]

/-- The permutation of the local model induced by a basic twist. -/
noncomputable def loc (a c : L) (b : BasicTwist L) : Equiv.Perm LocCell :=
  locQ a c b.axis b.layer ^ (b.pow.val + 1)

theorem perm_emb (a c : L) (hac : a ≠ c) (b : BasicTwist L) (q : LocCell) :
    b.perm (emb a c q) = emb a c (loc a c b q) := by
  unfold BasicTwist.perm loc
  generalize b.pow.val + 1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, quarter_emb a c hac]

theorem perm_symm_emb (a c : L) (hac : a ≠ c) (b : BasicTwist L) (q : LocCell) :
    b.perm.symm (emb a c q) = emb a c ((loc a c b).symm q) := by
  rw [Equiv.symm_apply_eq, perm_emb a c hac, Equiv.apply_symm_apply]

/-- Restriction of a configuration to the clusters of `a, c`. -/
def res (a c : L) (f : Config L) : LocCell → Option Color := fun q => f (emb a c q)

theorem res_act (a c : L) (hac : a ≠ c) (b : BasicTwist L) (f : Config L) :
    res a c (b.act f) = res a c f ∘ (loc a c b).symm := by
  funext q
  simp only [res, BasicTwist.act, Function.comp, perm_symm_emb a c hac]

/-- The solved colouring of the local model. -/
def solQ (q : LocCell) : Color := q.1.2.2

theorem res_solved (a c : L) : res a c (solved L) = fun q => some (solQ q) := by
  funext q
  obtain ⟨⟨⟨p0, s0⟩, ⟨p1, s1⟩, ⟨p2, s2⟩⟩, h1, h2, h3⟩ := q
  simp only at h1 h2 h3
  simp only [res, solved, solQ, emb, Option.some.injEq]
  fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | rfl

theorem sy_inj {q q' : LocCell} (h : ∀ k, sy q k = sy q' k) : q = q' := by
  apply Subtype.ext
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

end Emb

end Swarm
