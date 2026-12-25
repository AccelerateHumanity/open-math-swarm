/-! ### Construction of sequences of length `ω ^ 2` -/

section Build

variable {L : Type}

open Classical in
/-- Simultaneous quarter-turn about the axis `i` of all layers in `Z`. -/
noncomputable def qt (i : Fin 3) (Z : Coord L → Prop) : Equiv.Perm (Cell L) where
  toFun c := if Z (c.1 i) then ⟨rotate i c.1, rotate_isInf i _ c.2⟩ else c
  invFun c := if Z (c.1 i) then
    ⟨rotate i (rotate i (rotate i c.1)),
      rotate_isInf i _ (rotate_isInf i _ (rotate_isInf i _ c.2))⟩ else c
  left_inv c := by
    by_cases h : Z (c.1 i)
    · apply Subtype.ext
      have h' : Z (rotate i c.1 i) := by rw [rotate_same]; exact h
      simp [h, h', rotate_four]
    · simp [h]
  right_inv c := by
    by_cases h : Z (c.1 i)
    · apply Subtype.ext
      have h' : Z (rotate i (rotate i (rotate i c.1)) i) := by
        rw [rotate_same, rotate_same, rotate_same]; exact h
      simp [h, h', rotate_four]
    · simp [h]

theorem quarterTwist_eq (i : Fin 3) (a : Coord L) : quarterTwist i a = qt i (fun X => X = a) :=
  Equiv.ext fun _ => rfl

theorem qt_neg {i : Fin 3} {Z : Coord L → Prop} {v : Cell L} (h : ¬ Z (v.1 i)) : qt i Z v = v := by
  simp [qt, h]

theorem qt_pos {i : Fin 3} {Z : Coord L → Prop} {v : Cell L} (h : Z (v.1 i)) :
    qt i Z v = ⟨rotate i v.1, rotate_isInf i _ v.2⟩ := by
  apply Subtype.ext
  simp [qt, h]

theorem qt_same (i : Fin 3) (Z : Coord L → Prop) (v : Cell L) : (qt i Z v).1 i = v.1 i := by
  by_cases h : Z (v.1 i)
  · rw [qt_pos h]; exact rotate_same i v.1
  · rw [qt_neg h]

theorem qt_congr {i : Fin 3} {Z Z' : Coord L → Prop} {v : Cell L}
    (h : Z (v.1 i) ↔ Z' (v.1 i)) : qt i Z v = qt i Z' v := by
  by_cases h1 : Z (v.1 i)
  · rw [qt_pos h1, qt_pos (h.1 h1)]
  · rw [qt_neg h1, qt_neg (fun h2 => h1 (h.2 h2))]

theorem qt_pow_same (i : Fin 3) (Z : Coord L → Prop) (n : ℕ) (v : Cell L) :
    ((qt i Z ^ n) v).1 i = v.1 i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, qt_same, ih]

theorem qt_pow_congr {i : Fin 3} {Z Z' : Coord L → Prop} {v : Cell L}
    (h : Z (v.1 i) ↔ Z' (v.1 i)) (n : ℕ) : (qt i Z ^ n) v = (qt i Z' ^ n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
    apply qt_congr
    rw [qt_pow_same]; exact h

theorem qt_pow_neg {i : Fin 3} {Z : Coord L → Prop} {v : Cell L} (h : ¬ Z (v.1 i)) (n : ℕ) :
    (qt i Z ^ n) v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, qt_neg h]

theorem qt_four (i : Fin 3) (Z : Coord L → Prop) : qt i Z ^ 4 = 1 := by
  refine Equiv.ext fun v => ?_
  by_cases h : Z (v.1 i)
  · have h0 : ∀ u : Cell L, u.1 i = v.1 i → (qt i Z u).1 = rotate i u.1 := fun u hu => by
      rw [qt_pos (by rw [hu]; exact h)]
    have e : (qt i Z ^ 4) v = qt i Z (qt i Z (qt i Z (qt i Z v))) := rfl
    apply Subtype.ext
    rw [e, h0 _ (by simp only [qt_same]), h0 _ (by simp only [qt_same]),
      h0 _ (by simp only [qt_same]), h0 _ rfl, rotate_four]
    rfl
  · rw [qt_pow_neg h]; rfl

theorem qt_comm (i : Fin 3) (Z Z' : Coord L → Prop) : Commute (qt i Z) (qt i Z') := by
  refine Equiv.ext fun v => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases h : Z (v.1 i)
  · by_cases h' : Z' (v.1 i)
    · have e : ∀ u : Cell L, u.1 i = v.1 i → qt i Z u = qt i Z' u := fun u hu =>
        qt_congr (by rw [hu]; exact ⟨fun _ => h', fun _ => h⟩)
      rw [← e v rfl, e _ (qt_same _ _ _)]
    · rw [qt_neg h', qt_neg (Z := Z') (v := qt i Z v) (by rw [qt_same]; exact h')]
  · rw [qt_neg h, qt_neg (Z := Z) (v := qt i Z' v) (by rw [qt_same]; exact h)]

theorem rotate_lay {i j : Fin 3} {v : Fin 3 → Coord L} {s : Bool} {l : L}
    (h : rotate i v j = .lay s l) : ∃ j' s', v j' = .lay s' l := by
  have hn : ∀ X : Coord L, X.neg = .lay s l → X = .lay (!s) l := by
    intro X hX
    rw [← Coord.neg_neg X, hX]; rfl
  fin_cases i <;> fin_cases j <;> simp [rotate] at h <;>
    first | exact ⟨_, _, h⟩ | exact ⟨_, _, hn _ h⟩

theorem qt_pow_lay {i : Fin 3} {Z : Coord L → Prop} {l : L} (n : ℕ) {v : Cell L}
    (h : ∀ j s, v.1 j ≠ .lay s l) : ∀ j s, ((qt i Z ^ n) v).1 j ≠ .lay s l := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    generalize (qt i Z ^ n) v = u at ih
    intro j s hj
    by_cases hZ : Z (u.1 i)
    · rw [qt_pos hZ] at hj
      obtain ⟨j', s', h'⟩ := rotate_lay hj
      exact ih j' s' h'
    · rw [qt_neg hZ] at hj; exact ih j s hj

/-- Accumulated inverse motion on the whole cube. -/
noncomputable def gacc (tw : ℕ → BasicTwist L) : ℕ → Equiv.Perm (Cell L)
  | 0 => 1
  | t + 1 => gacc tw t * (tw t).perm⁻¹

theorem blk_gacc (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i t : ℕ) (v : Cell L) :
    blk σ f i t v = blk σ f i 0 (gacc (btw σ i) t v) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [blk_succ]
    exact ih _

/-- Splitting of a (possibly trivial) power of a quarter-turn into three basic twists. -/
def spl : Option (Fin 3) → ℕ → Fin 3
  | none, j => if j = 2 then 1 else 0
  | some 0, _ => 0
  | some 1, _ => 1
  | some 2, j => if j = 2 then 2 else 0

/-- Exponent of the inverse motion. -/
def xp : Option (Fin 3) → ℕ
  | none => 0
  | some p => p.val + 1

/-- A block: a sequence of layers with prescribed powers, each performed in three twists. -/
structure Blk (L : Type) where
  /-- axes -/
  ax : ℕ → Fin 3
  /-- layers -/
  ly : ℕ → Coord L
  /-- powers -/
  ka : ℕ → Option (Fin 3)

/-- The twists of a block. -/
def Blk.tw (B : Blk L) (t : ℕ) : BasicTwist L :=
  ⟨B.ax (t / 3), B.ly (t / 3), spl (B.ka (t / 3)) (t % 3)⟩

theorem gacc_triple (B : Blk L) (m : ℕ) : gacc B.tw (3 * (m + 1)) =
    gacc B.tw (3 * m) * quarterTwist (B.ax m) (B.ly m) ^ xp (B.ka m) := by
  have e : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by ring
  rw [e, gacc, gacc, gacc]
  have t0 : B.tw (3 * m) = ⟨B.ax m, B.ly m, spl (B.ka m) 0⟩ := by
    simp only [Blk.tw, show 3 * m / 3 = m by omega, show 3 * m % 3 = 0 by omega]
  have t1 : B.tw (3 * m + 1) = ⟨B.ax m, B.ly m, spl (B.ka m) 1⟩ := by
    simp only [Blk.tw, show (3 * m + 1) / 3 = m by omega, show (3 * m + 1) % 3 = 1 by omega]
  have t2 : B.tw (3 * m + 1 + 1) = ⟨B.ax m, B.ly m, spl (B.ka m) 2⟩ := by
    simp only [Blk.tw, show (3 * m + 1 + 1) / 3 = m by omega,
      show (3 * m + 1 + 1) % 3 = 2 by omega]
  rw [t0, t1, t2, mul_assoc, mul_assoc]
  congr 1
  simp only [BasicTwist.perm]
  have q4 : quarterTwist (B.ax m) (B.ly m) ^ 4 = 1 := by rw [quarterTwist_eq]; exact qt_four _ _
  generalize quarterTwist (B.ax m) (B.ly m) = q at q4
  generalize B.ka m = k
  rw [← mul_inv_rev, ← mul_inv_rev, inv_eq_iff_mul_eq_one, ← pow_add, ← pow_add, ← pow_add]
  have : ∃ r, (spl k 2).val + 1 + ((spl k 1).val + 1) + ((spl k 0).val + 1) + xp k = 4 * r := by
    rcases k with _ | p
    · exact ⟨1, rfl⟩
    · fin_cases p
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
  obtain ⟨r, hr⟩ := this
  rw [hr, pow_mul, q4, one_pow]

theorem perm_fix (b : BasicTwist L) (v : Cell L) (h : v.1 b.axis ≠ b.layer) : b.perm⁻¹ v = v := by
  rw [Equiv.Perm.inv_eq_iff_eq, BasicTwist.perm, quarterTwist_eq, qt_pow_neg h]

theorem gacc_fix (tw : ℕ → BasicTwist L) (v : Cell L) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (h : ∀ t', t₀ ≤ t' → t' < t → v.1 (tw t').axis ≠ (tw t').layer) :
    gacc tw t v = gacc tw t₀ v := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [gacc, Equiv.Perm.mul_apply, perm_fix _ _ (h t ht (Nat.lt_succ_self t)),
      ih (fun t' h1 h2 => h t' h1 (by omega))]

/-- A block with one common layer followed by a sweep over the rows after row `n`. -/
def sweep (e : ℕ ≃ L) (n : ℕ) (x₀ : Fin 3) (X₀ : Coord L) (k₀ : Option (Fin 3)) (i : Fin 3)
    (s : Bool) (κ : ℕ → Option (Fin 3)) : Blk L where
  ax m := if m = 0 then x₀ else i
  ly m := if m = 0 then X₀ else .lay s (e (n + m))
  ka m := if m = 0 then k₀ else κ (n + m)

theorem sweep_end (e : ℕ ≃ L) (n : ℕ) (x₀ : Fin 3) (X₀ : Coord L) (k₀ : Option (Fin 3)) (i : Fin 3)
    (s : Bool) (κ : ℕ → Option (Fin 3)) (v : Cell L) :
    ((∀ c, n < c → v.1 i ≠ .lay s (e c)) → ∃ T, ∀ t, T ≤ t →
      gacc (sweep e n x₀ X₀ k₀ i s κ).tw t v = (quarterTwist x₀ X₀ ^ xp k₀) v) ∧
    (∀ c, n < c → v.1 i = .lay s (e c) → ∃ T, ∀ t, T ≤ t →
      gacc (sweep e n x₀ X₀ k₀ i s κ).tw t v = (quarterTwist x₀ X₀ ^ xp k₀)
        ((quarterTwist i (.lay s (e c)) ^ xp (κ c)) v)) := by
  have first : gacc (sweep e n x₀ X₀ k₀ i s κ).tw 3 = quarterTwist x₀ X₀ ^ xp k₀ := by
    have := gacc_triple (sweep e n x₀ X₀ k₀ i s κ) 0
    simpa [gacc, sweep] using this
  have hax : ∀ t, 3 ≤ t → ((sweep e n x₀ X₀ k₀ i s κ).tw t).axis = i ∧
      ((sweep e n x₀ X₀ k₀ i s κ).tw t).layer = .lay s (e (n + t / 3)) := by
    intro t ht
    have : t / 3 ≠ 0 := by omega
    simp [Blk.tw, sweep, this]
  constructor
  · intro h
    refine ⟨3, fun t ht => ?_⟩
    rw [gacc_fix _ v 3 t ht, first]
    intro t' h1 _
    rw [(hax t' h1).1, (hax t' h1).2]
    exact h _ (by omega)
  · intro c hc hv
    obtain ⟨m, rfl⟩ : ∃ m, c = n + (m + 1) := ⟨c - n - 1, by omega⟩
    refine ⟨3 * (m + 1 + 1), fun t ht => ?_⟩
    have inj : ∀ m', (Coord.lay s (e (n + (m + 1))) : Coord L) = .lay s (e (n + m')) →
        m' = m + 1 := by
      intro m' h
      simp only [Coord.lay.injEq, true_and, e.injective.eq_iff] at h
      omega
    rw [gacc_fix _ v (3 * (m + 1 + 1)) t ht, gacc_triple, Equiv.Perm.mul_apply]
    · have e1 : quarterTwist ((sweep e n x₀ X₀ k₀ i s κ).ax (m + 1))
          ((sweep e n x₀ X₀ k₀ i s κ).ly (m + 1)) ^ xp ((sweep e n x₀ X₀ k₀ i s κ).ka (m + 1))
          = quarterTwist i (.lay s (e (n + (m + 1)))) ^ xp (κ (n + (m + 1))) := by
        simp [sweep]
      rw [e1, gacc_fix _ _ 3 (3 * (m + 1)) (by omega), first]
      intro t' h1 h2
      rw [(hax t' h1).1, (hax t' h1).2, quarterTwist_eq, qt_pow_same, hv]
      intro h
      have := inj _ h
      omega
    · intro t' h1 _
      rw [(hax t' (by omega)).1, (hax t' (by omega)).2, hv]
      intro h
      have := inj _ h
      omega

/-- Slices of row `n`. -/
noncomputable def sA (e : ℕ ≃ L) (n : ℕ) (i : Fin 3) (s : Bool) : Equiv.Perm (Cell L) :=
  qt i (fun X => X = .lay s (e n))

/-- Simultaneous slices of the rows `c > n` in `H`. -/
noncomputable def sC (e : ℕ ≃ L) (n : ℕ) (H : ℕ → Prop) (i : Fin 3) (s : Bool) :
    Equiv.Perm (Cell L) :=
  qt i (fun X => ∃ c, n < c ∧ H c ∧ X = .lay s (e c))

/-- The half-turn of the right face. -/
noncomputable def sR (L : Type) : Equiv.Perm (Cell L) := qt 0 (fun X => X = .inf true) ^ 2

open Classical in
/-- The block performing (the inverse of) a letter, the variable rows being those in `H`. -/
noncomputable def letterBlk (e : ℕ ≃ L) (n : ℕ) (H : ℕ → Prop) : WL → Blk L
  | .n i s p => sweep e n i (.lay s (e n)) (some p) 0 true (fun _ => none)
  | .c i s p => sweep e n 0 (.lay true (e n)) none i s (fun c => if H c then some p else none)
  | .r => sweep e n 0 (.inf true) (some 1) 0 true (fun _ => none)

theorem letterBlk_end (e : ℕ ≃ L) (n : ℕ) (H : ℕ → Prop) (l : WL) (v : Cell L) :
    ∃ T, ∀ t, T ≤ t →
      gacc (letterBlk e n H l).tw t v = evl (sA e n) (sC e n H) (sR L) l v := by
  classical
  have null : ∀ (x₀ : Fin 3) (X₀ : Coord L) (k₀ : Option (Fin 3)), ∃ T, ∀ t, T ≤ t →
      gacc (sweep e n x₀ X₀ k₀ 0 true (fun _ => none)).tw t v
        = (quarterTwist x₀ X₀ ^ xp k₀) v := by
    intro x₀ X₀ k₀
    obtain ⟨h1, h2⟩ := sweep_end e n x₀ X₀ k₀ 0 true (fun _ => none) v
    by_cases h : ∀ c, n < c → v.1 0 ≠ .lay true (e c)
    · exact h1 h
    · push Not at h
      obtain ⟨c, hc, hv⟩ := h
      simpa [xp] using h2 c hc hv
  cases l with
  | n i s p =>
    have := null i (.lay s (e n)) (some p)
    simpa only [letterBlk, evl, sA, ← quarterTwist_eq, xp] using this
  | r =>
    have := null 0 (.inf true) (some 1)
    rw [show xp (some (1 : Fin 3)) = 2 from rfl] at this
    simpa only [letterBlk, evl, sR, ← quarterTwist_eq] using this
  | c i s p =>
    obtain ⟨h1, h2⟩ := sweep_end e n 0 (.lay true (e n)) none i s
      (fun c => if H c then some p else none) v
    by_cases h : ∀ c, n < c → v.1 i ≠ .lay s (e c)
    · obtain ⟨T, hT⟩ := h1 h
      refine ⟨T, fun t ht => (hT t ht).trans ?_⟩
      simp only [xp, pow_zero, Equiv.Perm.one_apply, evl, sC]
      rw [qt_pow_neg]
      rintro ⟨c, hc, -, hv⟩
      exact h c hc hv
    · push Not at h
      obtain ⟨c, hc, hv⟩ := h
      obtain ⟨T, hT⟩ := h2 c hc hv
      refine ⟨T, fun t ht => (hT t ht).trans ?_⟩
      simp only [xp, pow_zero, Equiv.Perm.one_apply, evl, sC]
      by_cases hH : H c
      · simp only [hH, ite_true, quarterTwist_eq]
        exact qt_pow_congr ⟨fun _ => ⟨c, hc, hH, hv⟩, fun _ => hv⟩ _
      · simp only [hH, ite_false, pow_zero, Equiv.Perm.one_apply]
        rw [qt_pow_neg]
        rintro ⟨c', hc', hH', hv'⟩
        rw [hv] at hv'
        simp only [Coord.lay.injEq, true_and, e.injective.eq_iff] at hv'
        exact hH (hv' ▸ hH')

/-! #### Evaluation of pure words on the cube -/

theorem ev_agree (A C A' C' : Fin 3 → Bool → Equiv.Perm (Cell L)) (R R' : Equiv.Perm (Cell L))
    (Y : Cell L → Prop) (h : ∀ l v, Y v → evl A C R l v = evl A' C' R' l v ∧ Y (evl A C R l v))
    (w : List WL) (v : Cell L) (hv : Y v) :
    ev A C R w v = ev A' C' R' w v ∧ Y (ev A C R w v) := by
  induction w with
  | nil => exact ⟨rfl, hv⟩
  | cons l w ih =>
    have e1 : ∀ (A C : Fin 3 → Bool → Equiv.Perm (Cell L)) (R : Equiv.Perm (Cell L)),
        ev A C R (l :: w) v = evl A C R l (ev A C R w v) := by
      intro A C R; simp [ev]
    rw [e1, e1, ← ih.1]
    exact h l _ ih.2

theorem sR_sq : (sR L) ^ 2 = 1 := by
  unfold sR; rw [← pow_mul]; exact qt_four _ _

theorem pure_fix_n (e : ℕ ≃ L) (n : ℕ) (H : ℕ → Prop) (w : List WL) (hw : Pure w) (v : Cell L)
    (hv : ∀ j s, v.1 j ≠ .lay s (e n)) : ev (sA e n) (sC e n H) (sR L) w v = v := by
  rw [(ev_agree (sA e n) (sC e n H) (fun _ _ => 1) (sC e n H) (sR L) (sR L)
    (fun v => ∀ j s, v.1 j ≠ .lay s (e n)) ?_ w v hv).1,
    hw.1 _ (sC e n H) (sR L) (fun _ _ => qt_four _ _) sR_sq]
  · rfl
  · intro l u hu
    cases l with
    | n i s p =>
      have : evl (sA e n) (sC e n H) (sR L) (.n i s p) u = u := qt_pow_neg (hu i s) _
      rw [this]
      exact ⟨by simp [evl], hu⟩
    | c i s p => exact ⟨rfl, qt_pow_lay _ hu⟩
    | r => exact ⟨rfl, qt_pow_lay _ hu⟩

theorem pure_fix_c (e : ℕ ≃ L) (n : ℕ) (H : ℕ → Prop) (w : List WL) (hw : Pure w) (v : Cell L)
    (hv : ∀ c, n < c → H c → ∀ j s, v.1 j ≠ .lay s (e c)) :
    ev (sA e n) (sC e n H) (sR L) w v = v := by
  rw [(ev_agree (sA e n) (sC e n H) (sA e n) (fun _ _ => 1) (sR L) (sR L)
    (fun v => ∀ c, n < c → H c → ∀ j s, v.1 j ≠ .lay s (e c)) ?_ w v hv).1,
    hw.2 _ (sA e n) (sR L) (fun _ _ => qt_four _ _) sR_sq ((qt_comm _ _ _).pow_right 2)]
  · rfl
  · intro l u hu
    cases l with
    | n i s p => exact ⟨rfl, fun c h1 h2 => qt_pow_lay _ (hu c h1 h2)⟩
    | c i s p =>
      have : evl (sA e n) (sC e n H) (sR L) (.c i s p) u = u :=
        qt_pow_neg (by rintro ⟨c, h1, h2, h3⟩; exact hu c h1 h2 i s h3) _
      rw [this]
      exact ⟨by simp [evl], hu⟩
    | r => exact ⟨rfl, fun c h1 h2 => qt_pow_lay _ (hu c h1 h2)⟩

theorem emb_lay {a c l : L} {q : LocCell} {j : Fin 3} {s : Bool}
    (h : (emb a c q).1 j = .lay s l) : l = a ∨ l = c := by
  simp only [emb, embFun] at h
  split_ifs at h <;> simp only [Coord.lay.injEq] at h
  · exact Or.inl h.2.symm
  · exact Or.inr h.2.symm

theorem pow_emb (a c : L) (g : Equiv.Perm (Cell L)) (g' : Equiv.Perm LocCell)
    (h : ∀ q, g (emb a c q) = emb a c (g' q)) (m : ℕ) (q : LocCell) :
    (g ^ m) (emb a c q) = emb a c ((g' ^ m) q) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]

theorem pure_emb (e : ℕ ≃ L) (n c : ℕ) (hc : n < c) (H : ℕ → Prop) (hH : H c) (w : List WL)
    (q : LocCell) :
    ev (sA e n) (sC e n H) (sR L) w (emb (e n) (e c) q) = emb (e n) (e c) (evQ w q) := by
  have hne : e n ≠ e c := fun h => hc.ne (e.injective h)
  have kn : ∀ s, kindOf (e n) (e c) (.lay s (e n)) = some (0, s) := by simp [kindOf]
  have kc : ∀ s, kindOf (e n) (e c) (.lay s (e c)) = some (1, s) := by simp [kindOf, hne.symm]
  have hA : ∀ i s q, sA e n i s (emb (e n) (e c) q) = emb (e n) (e c) (ltw 0 i s q) := by
    intro i s q
    rw [sA, ← quarterTwist_eq, quarter_emb _ _ hne]
    simp only [locQ, kn]
  have hC : ∀ i s q, sC e n H i s (emb (e n) (e c) q) = emb (e n) (e c) (ltw 1 i s q) := by
    intro i s q
    have : sC e n H i s (emb (e n) (e c) q)
        = quarterTwist i (.lay s (e c)) (emb (e n) (e c) q) := by
      rw [quarterTwist_eq]
      refine qt_congr ⟨?_, fun h => ⟨c, hc, hH, h⟩⟩
      rintro ⟨c', h1, _, h2⟩
      rcases emb_lay h2 with h3 | h3
      · exact absurd (e.injective h3) h1.ne'
      · rw [h2, h3]
    rw [this, quarter_emb _ _ hne]
    simp only [locQ, kc]
  have hR : ∀ q, sR L (emb (e n) (e c) q) = emb (e n) (e c) (Rsq q) := by
    intro q
    refine pow_emb _ _ _ (ltw 2 0 true) (fun q => ?_) 2 q
    rw [← quarterTwist_eq, quarter_emb _ _ hne]
    simp only [locQ, kindOf]
  unfold evQ
  induction w with
  | nil => rfl
  | cons l w ih =>
    have e1 : ev (sA e n) (sC e n H) (sR L) (l :: w) (emb (e n) (e c) q)
        = evl (sA e n) (sC e n H) (sR L) l
          (ev (sA e n) (sC e n H) (sR L) w (emb (e n) (e c) q)) := by simp [ev]
    have e2 : ev (ltw 0) (ltw 1) Rsq (l :: w) q
        = evl (ltw 0) (ltw 1) Rsq l (ev (ltw 0) (ltw 1) Rsq w q) := by simp [ev]
    rw [e1, e2, ih]
    cases l with
    | n i s p => exact pow_emb _ _ _ _ (hA i s) _ _
    | c i s p => exact pow_emb _ _ _ _ (hC i s) _ _
    | r => exact hR _

/-- A cell with coordinates `±a` and `±c` belongs to the clusters of `a, c`. -/
theorem exists_emb {a c : L} (hac : a ≠ c) {v : Cell L} {j j' : Fin 3} {s s' : Bool}
    (h : v.1 j = .lay s a) (h' : v.1 j' = .lay s' c) : ∃ q, v = emb a c q := by
  have hj : j ≠ j' := by
    rintro rfl
    rw [h] at h'
    simp only [Coord.lay.injEq] at h'
    exact hac h'.2
  obtain ⟨m, hm, hm'⟩ := v.2
  have m1 : m ≠ j := by rintro rfl; simp only [h] at hm; exact hm
  have m2 : m ≠ j' := by rintro rfl; simp only [h'] at hm; exact hm
  obtain ⟨b, hb⟩ : ∃ b, v.1 m = .inf b := by
    rcases h0 : v.1 m with b | _ | _
    · exact ⟨b, rfl⟩
    · simp only [h0] at hm; exact absurd hm (by simp [Coord.IsInf])
    · simp only [h0] at hm; exact absurd hm (by simp [Coord.IsInf])
  refine ⟨⟨((j, s), (j', s'), (m, b)), hj, m1.symm, m2.symm⟩, ?_⟩
  apply Subtype.ext
  funext x
  simp only [emb, embFun]
  split_ifs with h1 h2
  · rw [← h1, h]
  · rw [← h2, h']
  · have : x = m := by omega
    rw [this, hb]

theorem emb_inj {e : ℕ ≃ L} {a c a' c' : ℕ} (h : a < c) (h' : a' < c') {q q' : LocCell}
    (heq : emb (e a) (e c) q = emb (e a') (e c') q') : a = a' ∧ c = c' ∧ q = q' := by
  have hne : e a ≠ e c := fun h1 => h.ne (e.injective h1)
  have c0 := (embFun_eq_iff (e a) (e c) hne q (sy q 0).1 (.lay (sy q 0).2 (e a))).2
    ⟨0, (sy q 0).2, by simp [kindOf], rfl⟩
  have c1 := (embFun_eq_iff (e a) (e c) hne q (sy q 1).1 (.lay (sy q 1).2 (e c))).2
    ⟨1, (sy q 1).2, by simp [kindOf, hne.symm], rfl⟩
  have c2 := (embFun_eq_iff (e a) (e c) hne q (sy q 2).1 (.inf (sy q 2).2)).2
    ⟨2, (sy q 2).2, by simp [kindOf], rfl⟩
  have hv : embFun (e a) (e c) q = embFun (e a') (e c') q' := congrArg Subtype.val heq
  rw [hv] at c0 c1 c2
  have d0 : a = a' ∨ a = c' := by
    rcases emb_lay (q := q') c0 with h1 | h1
    · exact Or.inl (e.injective h1)
    · exact Or.inr (e.injective h1)
  have d1 : c = a' ∨ c = c' := by
    rcases emb_lay (q := q') c1 with h1 | h1
    · exact Or.inl (e.injective h1)
    · exact Or.inr (e.injective h1)
  have ha : a = a' := by omega
  have hc : c = c' := by omega
  subst ha hc
  refine ⟨rfl, rfl, sy_inj fun k => ?_⟩
  fin_cases k
  · obtain ⟨k, s, h1, h2⟩ := (embFun_eq_iff (e a) (e c) hne q' _ _).1 c0
    simp only [kindOf, ite_true, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact h2.symm
  · obtain ⟨k, s, h1, h2⟩ := (embFun_eq_iff (e a) (e c) hne q' _ _).1 c1
    simp only [kindOf, hne.symm, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact h2.symm
  · obtain ⟨k, s, h1, h2⟩ := (embFun_eq_iff (e a) (e c) hne q' _ _).1 c2
    simp only [kindOf, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact h2.symm

/-! #### The whole sequence -/

/-- Pairs (present state, target state). -/
abbrev Sec : Type := GoodSt × GoodSt

/-- Inverse motion of a list of (letter, section) pairs at stage `n`. -/
noncomputable def evP (e : ℕ ≃ L) (n : ℕ) (d : ℕ → Sec) (l : List (WL × Sec)) :
    Equiv.Perm (Cell L) :=
  (l.map fun p => evl (sA e n) (sC e n (fun c => d c = p.2)) (sR L) p.1).prod

theorem evP_flatMap (e : ℕ ≃ L) (n : ℕ) (d : ℕ → Sec) (w : Sec → List WL) (secs : List Sec) :
    evP e n d (secs.flatMap fun h => (w h).map fun l => (l, h)) =
      (secs.map fun h => ev (sA e n) (sC e n (fun c => d c = h)) (sR L) (w h)).prod := by
  induction secs with
  | nil => rfl
  | cons h secs ih =>
    rw [List.flatMap_cons, List.map_cons, List.prod_cons, ← ih]
    simp [evP, ev, Function.comp_def]

theorem prod_fix (l : List (Equiv.Perm (Cell L))) (v : Cell L) (h : ∀ g ∈ l, g v = v) :
    l.prod v = v := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      h g List.mem_cons_self]

theorem prod_emb (e : ℕ ≃ L) (n c : ℕ) (hc : n < c) (d : ℕ → Sec) (w : Sec → List WL)
    (hw : ∀ h, Pure (w h)) (secs : List Sec) (hnd : secs.Nodup) (hmem : d c ∈ secs) (q : LocCell) :
    (secs.map fun h => ev (sA e n) (sC e n (fun c => d c = h)) (sR L) (w h)).prod
      (emb (e n) (e c) q) = emb (e n) (e c) (evQ (w (d c)) q) := by
  have fix : ∀ h, h ≠ d c → ∀ q, ev (sA e n) (sC e n (fun c => d c = h)) (sR L) (w h)
      (emb (e n) (e c) q) = emb (e n) (e c) q := by
    intro h hh q
    refine pure_fix_c e n _ _ (hw h) _ fun c' h1 h2 j s h3 => ?_
    rcases emb_lay h3 with h4 | h4
    · exact absurd (e.injective h4) h1.ne'
    · rw [e.injective h4] at h2; exact hh h2.symm
  induction secs with
  | nil => simp at hmem
  | cons h secs ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [List.nodup_cons] at hnd
    by_cases hh : h = d c
    · subst hh
      rw [prod_fix, pure_emb e n c hc (fun c' => d c' = d c) rfl]
      intro g hg
      obtain ⟨h', h1, rfl⟩ := List.mem_map.1 hg
      exact fix h' (fun h2 => hnd.1 (h2 ▸ h1)) q
    · rw [ih hnd.2 ((List.mem_cons.1 hmem).resolve_left (Ne.symm hh)), fix h hh]

/-- **Accessibility in `ω ^ 2` moves**: if two configurations agree outside the clusters of pairs of
rows, are good on these, and the target is invariant under the half-turn of the right face, then a
sequence of length `ω ^ 2` leads from the first to the second. -/
theorem build (e : ℕ ≃ L) (f₀ f₁ : Config L) (P₀ P₁ : ℕ → ℕ → GoodSt)
    (h₀ : ∀ a c, a < c → ∀ q, f₀ (emb (e a) (e c) q) = some ((P₀ a c).1 q))
    (h₁ : ∀ a c, a < c → ∀ q, f₁ (emb (e a) (e c) q) = some ((P₁ a c).1 q))
    (hrest : ∀ v, (∀ a c, a < c → ∀ q, v ≠ emb (e a) (e c) q) → f₀ v = f₁ v ∧ f₁ v ≠ none)
    (hR : ∀ v, f₁ (sR L v) = f₁ v) : ∃ σ, run σ f₀ (ω ^ 2) = f₁ := by
  classical
  have : Fintype GoodSt := Fintype.ofFinite _
  have hreach : ∀ h : Sec, ∃ w, Pure w ∧ ∀ q, h.1.1 (evQ w q) = h.2.1 q := fun h =>
    reach _ _ h.1.2.1 h.2.2.1
  choose w hw hw' using hreach
  let secs : List Sec := Finset.univ.toList
  have hnd : secs.Nodup := Finset.nodup_toList _
  have hmem : ∀ h, h ∈ secs := fun h => Finset.mem_toList.2 (Finset.mem_univ h)
  let PP : List (WL × Sec) := secs.flatMap fun h => (w h).map fun l => (l, h)
  let Λ := PP.length
  have hΛ : 0 < Λ := by
    apply List.length_pos_of_ne_nil
    intro hnil
    have q₀ : LocCell := ⟨((0, true), (1, true), (2, true)), by decide⟩
    let h : Sec := (⟨solQ, solQ_good⟩, ⟨solQ', solQ'_good⟩)
    have h1 : w h = [] := by
      have := (List.flatMap_eq_nil_iff.1 hnil) h (hmem h)
      simpa using this
    have h2 := hw' h q₀
    rw [h1] at h2
    have h3 : solQ q₀ = solQ' q₀ := h2
    have := congrArg Prod.snd h3
    simp [solQ'] at this
  let d : ℕ → ℕ → Sec := fun n c => (P₀ n c, P₁ n c)
  let H : ℕ → ℕ → ℕ → Prop := fun n j c => d n c = (PP[j % Λ]'(Nat.mod_lt _ hΛ)).2
  let BB : ℕ → Blk L := fun i =>
    letterBlk e (i / Λ) (H (i / Λ) i) (PP[i % Λ]'(Nat.mod_lt _ hΛ)).1
  let σ : Ordinal.{0} → BasicTwist L := ofBlocks fun i => (BB i).tw
  have hσ : ∀ i, btw σ i = (BB i).tw := fun i => funext fun t => by
    unfold btw; exact ofBlocks_apply (fun i => (BB i).tw) i t
  have start : blk σ f₀ 0 0 = f₀ := by unfold blk; simp [run_zero]
  -- one stage
  have stage : ∀ n, (∀ v, blk σ f₀ (n * Λ) 0 v ≠ none) → ∀ j, j ≤ Λ → ∀ v,
      blk σ f₀ (n * Λ + j) 0 v = blk σ f₀ (n * Λ) 0 (evP e n (d n) (PP.take j) v) := by
    intro n hleg j
    induction j with
    | zero => intro _ v; simp [evP]
    | succ j ih =>
      intro hj v
      have hj' : j < Λ := hj
      have d1 : (n * Λ + j) / Λ = n := by
        rw [mul_comm, Nat.mul_add_div hΛ, Nat.div_eq_of_lt hj', add_zero]
      have d2 : (n * Λ + j) % Λ = j := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
      have e1 : evP e n (d n) (PP.take (j + 1)) v = evP e n (d n) (PP.take j)
          (evl (sA e n) (sC e n (fun c => d n c = (PP[j]'hj').2)) (sR L) (PP[j]'hj').1 v) := by
        rw [List.take_succ_eq_append_getElem hj']
        unfold evP
        rw [List.map_append, List.prod_append, Equiv.Perm.mul_apply]
        simp
      have hB : BB (n * Λ + j) = letterBlk e n (fun c => d n c = (PP[j]'hj').2) (PP[j]'hj').1 := by
        simp only [BB, H, d1, d2]
      obtain ⟨T, hT⟩ := letterBlk_end e n (fun c => d n c = (PP[j]'hj').2) (PP[j]'hj').1 v
      obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (hleg (evP e n (d n) (PP.take (j + 1)) v))
      rw [hγ, ← add_assoc, blk_limit]
      refine ⟨T, fun t ht => ?_⟩
      rw [blk_gacc, hσ, hB, hT t ht, ih (by omega), ← e1, hγ]
  have full : ∀ n, (∀ v, blk σ f₀ (n * Λ) 0 v ≠ none) → ∀ v,
      blk σ f₀ ((n + 1) * Λ) 0 v = blk σ f₀ (n * Λ) 0
        ((secs.map fun h => ev (sA e n) (sC e n (fun c => d n c = h)) (sR L) (w h)).prod v) := by
    intro n hleg v
    have := stage n hleg Λ le_rfl v
    rw [List.take_length, evP_flatMap] at this
    rw [add_mul, one_mul]; exact this
  -- the state at the beginning of each stage
  have inv : ∀ n, (∀ a c, a < c → ∀ q, blk σ f₀ (n * Λ) 0 (emb (e a) (e c) q)
        = if a < n then f₁ (emb (e a) (e c) q) else f₀ (emb (e a) (e c) q)) ∧
      (∀ v, (∀ a c, a < c → ∀ q, v ≠ emb (e a) (e c) q) → blk σ f₀ (n * Λ) 0 v = f₁ v) := by
    intro n
    induction n with
    | zero =>
      rw [zero_mul, start]
      exact ⟨fun a c _ q => by simp, fun v hv => (hrest v hv).1⟩
    | succ n ih =>
      have hleg : ∀ v, blk σ f₀ (n * Λ) 0 v ≠ none := by
        intro v
        by_cases h : ∀ a c, a < c → ∀ q, v ≠ emb (e a) (e c) q
        · rw [ih.2 v h]; exact (hrest v h).2
        · push Not at h
          obtain ⟨a, c, hac, q, rfl⟩ := h
          rw [ih.1 a c hac q]
          split_ifs
          · rw [h₁ a c hac]; simp
          · rw [h₀ a c hac]; simp
      constructor
      · intro a c hac q
        rw [full n hleg]
        by_cases ha : a = n
        · subst ha
          rw [prod_emb e a c hac (d a) w hw secs hnd (hmem _) q, ih.1 a c hac, h₀ a c hac,
            h₁ a c hac]
          have := hw' (d a c) q
          simp only [d] at this
          simp only [lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
          first
          | exact congrArg some this
          | (rw [h₁ a c hac]; exact congrArg some this)
        · rw [prod_fix, ih.1 a c hac]
          · have : (a < n + 1) = (a < n) := propext (by omega)
            simp only [this]
          · intro g hg
            obtain ⟨h', -, rfl⟩ := List.mem_map.1 hg
            by_cases hc : c = n
            · subst hc
              refine pure_fix_c e c _ _ (hw h') _ fun c' h1 _ j s h3 => ?_
              rcases emb_lay h3 with h4 | h4
              · have := e.injective h4; omega
              · have := e.injective h4; omega
            · refine pure_fix_n e n _ _ (hw h') _ fun j s h3 => ?_
              rcases emb_lay h3 with h4 | h4
              · exact ha (e.injective h4).symm
              · exact hc (e.injective h4).symm
      · intro v hv
        rw [full n hleg, prod_fix, ih.2 v hv]
        intro g hg
        obtain ⟨h', -, rfl⟩ := List.mem_map.1 hg
        by_cases hn : ∀ j s, v.1 j ≠ .lay s (e n)
        · exact pure_fix_n e n _ _ (hw h') _ hn
        · push Not at hn
          obtain ⟨j, s, hj⟩ := hn
          refine pure_fix_c e n _ _ (hw h') _ fun c h1 _ j' s' h3 => ?_
          obtain ⟨q, hq⟩ := exists_emb (fun h => h1.ne (e.injective h)) hj h3
          exact hv n c h1 q hq
  -- convergence at `ω ^ 2`
  refine ⟨σ, funext fun v => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ j s c, v.1 j = .lay s (e c) → c < m := by
    have h1 : ∀ j, ∃ m, ∀ s c, v.1 j = .lay s (e c) → c < m := by
      intro j
      rcases h : v.1 j with b | _ | ⟨b, l⟩
      · exact ⟨0, fun s c h => by cases h⟩
      · exact ⟨0, fun s c h => by cases h⟩
      · refine ⟨e.symm l + 1, fun s c h => ?_⟩
        simp only [Coord.lay.injEq] at h
        rw [h.2]; simp
    choose M hM using h1
    exact ⟨Finset.univ.sup M, fun j s c h =>
      (hM j s c h).trans_le (Finset.le_sup (f := M) (Finset.mem_univ j))⟩
  let Y : Cell L → Prop := fun v => ∀ c, m ≤ c → ∀ j s, v.1 j ≠ .lay s (e c)
  have hYv : Y v := fun c hc j s h => absurd (hm j s c h) (by omega)
  have legal1 : ∀ v, f₁ v ≠ none := by
    intro v
    by_cases h : ∀ a c, a < c → ∀ q, v ≠ emb (e a) (e c) q
    · exact (hrest v h).2
    · push Not at h
      obtain ⟨a, c, hac, q, rfl⟩ := h
      rw [h₁ a c hac]; simp
  have hstart : ∀ u, Y u → blk σ f₀ (m * Λ) 0 u = f₁ u := by
    intro u hu
    by_cases h : ∀ a c, a < c → ∀ q, u ≠ emb (e a) (e c) q
    · exact (inv m).2 u h
    · push Not at h
      obtain ⟨a, c, hac, q, rfl⟩ := h
      rw [(inv m).1 a c hac]
      have ha : a < m := by
        by_contra hcon
        refine hu a (by omega) (sy q 0).1 (sy q 0).2 ?_
        simp [emb, embFun, sy]
      simp [ha]
  have hstep : ∀ i, m * Λ ≤ i → ∀ t u, Y u → f₁ ((btw σ i t).perm.symm u) = f₁ u ∧
      Y ((btw σ i t).perm.symm u) := by
    intro i hi t u hu
    have hn : m ≤ i / Λ := (Nat.le_div_iff_mul_le hΛ).2 hi
    rw [hσ]
    -- either the twist does not touch `u`, or it is a half-turn of the right face
    have key : (∃ (x : Fin 3) (s : Bool) (c : ℕ) (p : Fin 3), m ≤ c ∧
        (BB i).tw t = ⟨x, .lay s (e c), p⟩) ∨ (BB i).tw t = ⟨0, .inf true, 1⟩ := by
      have sw : ∀ (x₀ : Fin 3) (X₀ : Coord L) (k₀ : Option (Fin 3)) (y : Fin 3) (z : Bool)
          (κ : ℕ → Option (Fin 3)),
          ((∃ s' c, m ≤ c ∧ X₀ = .lay s' (e c)) ∨ (x₀ = 0 ∧ X₀ = .inf true ∧ k₀ = some 1)) →
          (∃ (x : Fin 3) (s : Bool) (c : ℕ) (p : Fin 3), m ≤ c ∧
            (sweep e (i / Λ) x₀ X₀ k₀ y z κ).tw t = ⟨x, .lay s (e c), p⟩) ∨
            (sweep e (i / Λ) x₀ X₀ k₀ y z κ).tw t = ⟨0, .inf true, 1⟩ := by
        intro x₀ X₀ k₀ y z κ h
        by_cases ht : t / 3 = 0
        · rcases h with ⟨s', c, hc, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact Or.inl ⟨x₀, s', c, _, hc, by simp only [Blk.tw, sweep, ht, ite_true]; rfl⟩
          · exact Or.inr (by simp [Blk.tw, sweep, ht, spl])
        · exact Or.inl ⟨y, z, i / Λ + t / 3, _, by omega, by
            simp only [Blk.tw, sweep, ht, ite_false]; rfl⟩
      simp only [BB]
      cases (PP[i % Λ]'(Nat.mod_lt _ hΛ)).1 with
      | n x s p => simp only [letterBlk]; exact sw _ _ _ _ _ _ (Or.inl ⟨s, _, hn, rfl⟩)
      | c x s p => simp only [letterBlk]; exact sw _ _ _ _ _ _ (Or.inl ⟨true, _, hn, rfl⟩)
      | r => simp only [letterBlk]; exact sw _ _ _ _ _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
    rcases key with ⟨x, s, c, p, hc, h⟩ | h
    · have : ((BB i).tw t).perm.symm u = u := by
        rw [h]; exact perm_fix _ _ (hu c hc x s)
      rw [this]; exact ⟨rfl, hu⟩
    · have hp : ((BB i).tw t).perm.symm = sR L := by
        have h1 : ((BB i).tw t).perm = sR L := by
          rw [h]; unfold BasicTwist.perm sR; rw [quarterTwist_eq]; rfl
        rw [h1]
        have := sR_sq (L := L)
        rw [pow_two] at this
        exact (eq_inv_of_mul_eq_one_left this).symm
      rw [hp]
      exact ⟨hR u, fun c hc => qt_pow_lay _ (hu c hc)⟩
  have hall : ∀ i, m * Λ ≤ i → ∀ t u, Y u → blk σ f₀ i t u = f₁ u := by
    intro i hi
    have steps : (∀ u, Y u → blk σ f₀ i 0 u = f₁ u) → ∀ t u, Y u → blk σ f₀ i t u = f₁ u := by
      intro h0 t
      induction t with
      | zero => exact h0
      | succ t ih =>
        intro u hu
        obtain ⟨a1, a2⟩ := hstep i hi t u hu
        rw [blk_succ]
        exact (ih _ a2).trans a1
    refine steps ?_
    clear steps
    induction i, hi using Nat.le_induction with
    | base => exact hstart
    | succ i hi ih =>
      have steps : ∀ t u, Y u → blk σ f₀ i t u = f₁ u := by
        intro t
        induction t with
        | zero => exact ih
        | succ t ih' =>
          intro u hu
          obtain ⟨a1, a2⟩ := hstep i hi t u hu
          rw [blk_succ]
          exact (ih' _ a2).trans a1
      intro u hu
      obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (legal1 u)
      rw [hγ, blk_limit]
      exact ⟨0, fun t _ => (steps t u hu).trans hγ⟩
  obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (legal1 v)
  rw [hγ]
  exact run_sq σ f₀ v γ (m * Λ) fun i hi t => (hall i hi t v hYv).trans hγ

end Build

/-! ### The configuration -/

theorem exists_rich : ∃ P : ℕ → ℕ → GoodSt, Rich P := by
  classical
  have : Finite GoodSt := inferInstance
  have : Countable (List GoodSt × ℕ) := inferInstance
  have : Nonempty GoodSt := ⟨⟨solQ, solQ_good⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (List GoodSt × ℕ)
  refine ⟨fun a c => (g c).1.getD a ⟨solQ, solQ_good⟩, fun K u N => ?_⟩
  let m := K.sup id + 1
  have hm : ∀ a ∈ K, a < m := fun a ha =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  let l : List GoodSt := (List.range m).map u
  have hinf : {c | (g c).1 = l}.Infinite := by
    have h1 : Function.Injective fun k : ℕ => Function.surjInv hg (l, k) := by
      intro k k' h
      have := congrArg g h
      simp only [Function.surjInv_eq] at this
      exact congrArg Prod.snd this
    refine (Set.infinite_range_of_injective h1).mono ?_
    rintro _ ⟨k, rfl⟩
    simp [Function.surjInv_eq]
  obtain ⟨c, hc, hc'⟩ := hinf.exists_gt (max N m)
  refine ⟨c, (le_max_left _ _).trans_lt hc', fun a ha => (hm a ha).trans
    ((le_max_right _ _).trans_lt hc'), fun a ha => ?_⟩
  have h2 : (g c).1 = l := hc
  show (g c).1.getD a ⟨solQ, solQ_good⟩ = u a
  rw [h2]
  simp [l, List.getD, hm a ha]

theorem main_result (L : Type) [Countable L] [Infinite L] :
    ∃ f : Config L, Accessible f ∧ IsLeast {θ : Ordinal.{0} | SolvableIn f θ} (ω ^ 2) := by
  classical
  obtain ⟨e⟩ : Nonempty (ℕ ≃ L) := by
    obtain ⟨h⟩ := nonempty_denumerable L
    exact ⟨(Denumerable.eqv L).symm⟩
  obtain ⟨P, hP⟩ := exists_rich
  let f : Config L := fun v =>
    if h : ∃ x : ℕ × ℕ × LocCell, x.1 < x.2.1 ∧ v = emb (e x.1) (e x.2.1) x.2.2 then
      some ((P h.choose.1 h.choose.2.1).1 h.choose.2.2) else solved L v
  have hf : ∀ a c, a < c → ∀ q, f (emb (e a) (e c) q) = some ((P a c).1 q) := by
    intro a c hac q
    have h : ∃ x : ℕ × ℕ × LocCell, x.1 < x.2.1 ∧
        emb (e a) (e c) q = emb (e x.1) (e x.2.1) x.2.2 := ⟨(a, c, q), hac, rfl⟩
    have h1 : f (emb (e a) (e c) q) = some ((P h.choose.1 h.choose.2.1).1 h.choose.2.2) :=
      dite_eq_left h
    obtain ⟨h2, h3⟩ := h.choose_spec
    obtain ⟨a1, a2, a3⟩ := emb_inj hac h2 h3
    rw [h1, ← a1, ← a2, ← a3]
  have hf' : ∀ v, (∀ a c, a < c → ∀ q, v ≠ emb (e a) (e c) q) → f v = solved L v := by
    intro v hv
    refine dite_eq_right ?_
    rintro ⟨⟨a, c, q⟩, h1, h2⟩
    exact hv a c h1 q h2
  have hs : ∀ a c, a < c → ∀ q, solved L (emb (e a) (e c) q) = some (solQ q) := by
    intro a c _ q
    exact congrFun (res_solved (e a) (e c)) q
  have sRs : ∀ v, solved L (sR L v) = solved L v := by
    intro v
    have h1 := congrFun (solved_face (L := L) 0 true 1) (sR L v)
    have h2 : (BasicTwist.mk 0 (.inf true) 1 : BasicTwist L).perm = sR L := by
      unfold BasicTwist.perm sR; rw [quarterTwist_eq]; rfl
    unfold BasicTwist.act at h1
    rw [h2, Equiv.symm_apply_apply] at h1
    exact h1.symm
  have sRemb : ∀ a c, a < c → ∀ q, sR L (emb (e a) (e c) q) = emb (e a) (e c) (Rsq q) := by
    intro a c hac q
    have hne : e a ≠ e c := fun h => hac.ne (e.injective h)
    refine pow_emb _ _ _ (ltw 2 0 true) (fun q => ?_) 2 q
    rw [← quarterTwist_eq, quarter_emb _ _ hne]
    simp only [locQ, kindOf]
  have fR : ∀ v, f (sR L v) = f v := by
    intro v
    by_cases h : ∀ a c, a < c → ∀ q, v ≠ emb (e a) (e c) q
    · rw [hf' v h, hf', sRs]
      intro a c hac q hq
      apply h a c hac (Rsq q)
      rw [← sRemb a c hac, ← hq, ← Equiv.Perm.mul_apply, ← pow_two, sR_sq]
      rfl
    · push Not at h
      obtain ⟨a, c, hac, q, rfl⟩ := h
      rw [sRemb a c hac, hf a c hac, hf a c hac, (P a c).2.2]
  have hsol : ∀ v, solved L v ≠ none := fun v => by simp [solved]
  have legal : Legal f := by
    intro v
    by_cases h : ∀ a c, a < c → ∀ q, v ≠ emb (e a) (e c) q
    · rw [hf' v h]; exact hsol v
    · push Not at h
      obtain ⟨a, c, hac, q, rfl⟩ := h
      rw [hf a c hac]; simp
  refine ⟨f, ⟨legal, ω ^ 2, ?_⟩, ?_, ?_⟩
  · exact build e (solved L) f (fun _ _ => ⟨solQ, solQ_good⟩) P hs hf
      (fun v hv => ⟨(hf' v hv).symm, legal v⟩) fR
  · exact build e f (solved L) P (fun _ _ => ⟨solQ, solQ_good⟩) hf hs
      (fun v hv => ⟨hf' v hv, hsol v⟩) sRs
  · intro θ hθ
    exact lower_bound e f P hP (fun a c hac => funext fun q => hf a c hac q) θ hθ

/-- There is an accessible configuration which requires `ω ^ 2` moves. -/
theorem solution : Statement := fun L _ _ => main_result L

end Swarm
