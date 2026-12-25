import Mathlib

namespace Swarm

open Ordinal

/-- Coordinates of the odd edgeless cube with index set `L`: the set `-L ∪ {0} ∪ L` together with
the two extreme symbols `-∞, +∞`.  `inf true` is `+∞`, `inf false` is `-∞`, `mid` is `0`,
`lay true l` is `l ∈ L` and `lay false l` is `-l ∈ -L`. -/
inductive Coord (L : Type) : Type
  | inf (s : Bool) : Coord L
  | mid : Coord L
  | lay (s : Bool) (l : L) : Coord L

/-- The sign change `a ↦ -a` on coordinates. -/
def Coord.neg {L : Type} : Coord L → Coord L
  | .inf s => .inf (!s)
  | .mid => .mid
  | .lay s l => .lay (!s) l

/-- The coordinate is `-∞` or `+∞`. -/
def Coord.IsInf {L : Type} : Coord L → Prop
  | .inf _ => True
  | _ => False

/-- The cells of the odd edgeless cube `Q_L`: triples `(x, y, z)` with exactly one coordinate
in `{-∞, +∞}` and the other two in `-L ∪ {0} ∪ L`. -/
def Cell (L : Type) : Type := {v : Fin 3 → Coord L // ∃! i, (v i).IsInf}

/-- The quarter-turn rotation of triples about the `i`-th coordinate axis (right-hand rule):
about the `x`-axis `(x, y, z) ↦ (x, -z, y)`, about the `y`-axis `(x, y, z) ↦ (z, y, -x)`,
about the `z`-axis `(x, y, z) ↦ (-y, x, z)`. -/
def rotate {L : Type} (i : Fin 3) (v : Fin 3 → Coord L) : Fin 3 → Coord L :=
  match i with
  | 0 => ![v 0, (v 2).neg, v 1]
  | 1 => ![v 2, v 1, (v 0).neg]
  | 2 => ![(v 1).neg, v 0, v 2]

theorem Coord.neg_neg {L : Type} (a : Coord L) : a.neg.neg = a := by
  cases a <;> simp [Coord.neg]

theorem Coord.isInf_neg {L : Type} (a : Coord L) : a.neg.IsInf ↔ a.IsInf := by
  cases a <;> simp [Coord.neg, Coord.IsInf]

theorem rotate_four {L : Type} (i : Fin 3) (v : Fin 3 → Coord L) :
    rotate i (rotate i (rotate i (rotate i v))) = v := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [rotate, Coord.neg_neg]

theorem rotate_same {L : Type} (i : Fin 3) (v : Fin 3 → Coord L) : rotate i v i = v i := by
  fin_cases i <;> simp [rotate]

theorem rotate_isInf {L : Type} (i : Fin 3) (v : Fin 3 → Coord L)
    (h : ∃! j, (v j).IsInf) : ∃! j, (rotate i v j).IsInf := by
  simp only [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at h ⊢
  fin_cases i <;> simp [rotate, Coord.isInf_neg] at h ⊢ <;> tauto

open Classical in
/-- The quarter-turn twist `T_{i,a}`: it rotates all cells whose `i`-th coordinate is `a` by
90 degrees about the `i`-th axis and fixes all other cells (`a = ±∞` gives the face twists). -/
noncomputable def quarterTwist {L : Type} (i : Fin 3) (a : Coord L) : Equiv.Perm (Cell L) where
  toFun c := if c.1 i = a then ⟨rotate i c.1, rotate_isInf i _ c.2⟩ else c
  invFun c := if c.1 i = a then
    ⟨rotate i (rotate i (rotate i c.1)),
      rotate_isInf i _ (rotate_isInf i _ (rotate_isInf i _ c.2))⟩ else c
  left_inv c := by
    by_cases h : c.1 i = a
    · apply Subtype.ext
      have h' : rotate i c.1 i = a := by rw [rotate_same, h]
      simp [h, h', rotate_four]
    · simp [h]
  right_inv c := by
    by_cases h : c.1 i = a
    · apply Subtype.ext
      have h' : rotate i (rotate i (rotate i c.1)) i = a := by
        rw [rotate_same, rotate_same, rotate_same, h]
      simp [h, h', rotate_four]
    · simp [h]

/-- A basic twist: `T_{i,a}`, `T_{i,a}^2` or `T_{i,a}^3` (the power is `pow + 1`). -/
structure BasicTwist (L : Type) : Type where
  /-- the axis `i` -/
  axis : Fin 3
  /-- the layer `a` -/
  layer : Coord L
  /-- the exponent minus one -/
  pow : Fin 3

/-- The permutation of the cells effected by a basic twist. -/
noncomputable def BasicTwist.perm {L : Type} (b : BasicTwist L) : Equiv.Perm (Cell L) :=
  quarterTwist b.axis b.layer ^ (b.pow.val + 1)

/-- The six colours, named after the six faces (axis and sign). -/
abbrev Color : Type := Fin 3 × Bool

/-- A configuration: every cell has one of six colours, or no colour (`none`, written `∅` in the
paper). -/
abbrev Config (L : Type) : Type := Cell L → Option Color

/-- A configuration is legal if every cell has a colour. -/
def Legal {L : Type} (f : Config L) : Prop := ∀ c, f c ≠ none

/-- The face on which a triple lies (axis and sign of its infinite coordinate). -/
def faceOf {L : Type} (v : Fin 3 → Coord L) : Color :=
  match v 0, v 1, v 2 with
  | .inf s, _, _ => (0, s)
  | _, .inf s, _ => (1, s)
  | _, _, .inf s => (2, s)
  | _, _, _ => (0, true)

/-- The solved configuration: each cell has the colour of its face. -/
def solved (L : Type) : Config L := fun c => some (faceOf c.1)

/-- The action of a basic twist `T` on configurations: `(T f)(T c) = f c`. -/
noncomputable def BasicTwist.act {L : Type} (b : BasicTwist L) (f : Config L) : Config L :=
  fun c => f (b.perm.symm c)

open Classical in
/-- The colour of a cell at a limit stage `l`: the colour on which the earlier colours have
stabilised before stage `l`, or `none` if there is no such colour. -/
noncomputable def limitColor (l : Ordinal.{0}) (u : ∀ η, η < l → Option Color) : Option Color :=
  if h : ∃ γ : Color, ∃ β < l, ∀ η, ∀ hη : η < l, β ≤ η → u η hη = some γ then some h.choose
  else none

/-- `run σ f θ` is the configuration after the first `θ` twists of the transfinite sequence
`σ 0, σ 1, …, σ η, … (η < θ)` have been applied to `f`; at limit stages every cell takes its
stabilised colour, if any. -/
noncomputable def run {L : Type} (σ : Ordinal.{0} → BasicTwist L) (f : Config L)
    (θ : Ordinal.{0}) : Config L :=
  Ordinal.limitRecOn (motive := fun _ => Config L) θ f (fun η g => (σ η).act g)
    (fun l _ g => fun c => limitColor l (fun η hη => g η hη c))

/-- A configuration is accessible if it is the legal final result of a transfinite sequence of
basic twists applied to the solved configuration. -/
def Accessible {L : Type} (f : Config L) : Prop :=
  Legal f ∧ ∃ (θ : Ordinal.{0}) (σ : Ordinal.{0} → BasicTwist L), run σ (solved L) θ = f

/-- `f` is solvable in (exactly) `θ` moves: some sequence of basic twists of length `θ` leads
from `f` to the solved configuration. -/
def SolvableIn {L : Type} (f : Config L) (θ : Ordinal.{0}) : Prop :=
  ∃ σ : Ordinal.{0} → BasicTwist L, run σ f θ = solved L

/-- Tisdell, "Solving infinitary Rubik's cubes" (arXiv:2502.01650), Section 6, question (6):
"Is the result of Corollary 17 optimal? [...] is there an accessible configuration which requires
`ω ^ 2` many moves to solve?"  The statement: for every countably infinite `L` there is an
accessible configuration of the edgeless cube `Q_L` for which the least length of a solution
is `ω ^ 2`. -/
def Statement : Prop :=
  ∀ (L : Type) [Countable L] [Infinite L],
    ∃ f : Config L, Accessible f ∧ IsLeast {θ : Ordinal.{0} | SolvableIn f θ} (ω ^ 2)

/-! ### Runs -/

section Runs

variable {L : Type}

theorem run_zero (σ : Ordinal.{0} → BasicTwist L) (f : Config L) : run σ f 0 = f := by
  simp [run]

theorem run_succ (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (η : Ordinal.{0}) :
    run σ f (η + 1) = (σ η).act (run σ f η) := by
  simp only [run]; rw [Ordinal.limitRecOn_add_one]

theorem run_limit (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (l : Ordinal.{0})
    (hl : Order.IsSuccLimit l) (c : Cell L) (γ : Color) :
    run σ f l c = some γ ↔ ∃ β < l, ∀ η, η < l → β ≤ η → run σ f η c = some γ := by
  have h0 : run σ f l c = limitColor l (fun η _ => run σ f η c) := by
    simp only [run]; rw [Ordinal.limitRecOn_limit _ _ _ _ hl]
  rw [h0, limitColor]
  constructor
  · intro h
    split_ifs at h with h1
    obtain ⟨β, hβ, h2⟩ := h1.choose_spec
    simp only [Option.some.injEq] at h
    exact ⟨β, hβ, fun η hη hb => by rw [h2 η hη hb, h]⟩
  · rintro ⟨β, hβ, h2⟩
    have h1 : ∃ γ : Color, ∃ β < l, ∀ η, ∀ _ : η < l, β ≤ η → run σ f η c = some γ :=
      ⟨γ, β, hβ, h2⟩
    rw [dite_eq_left h1]
    obtain ⟨β', hβ', h3⟩ := h1.choose_spec
    rw [← h3 (max β β') (max_lt hβ hβ') (le_max_right _ _),
      h2 (max β β') (max_lt hβ hβ') (le_max_left _ _)]

/-- `run` depends only on the twists before the final stage. -/
theorem run_congr (σ τ : Ordinal.{0} → BasicTwist L) (f : Config L) (θ : Ordinal.{0})
    (h : ∀ η < θ, σ η = τ η) : run σ f θ = run τ f θ := by
  induction θ using Ordinal.limitRecOn with
  | zero => rw [run_zero, run_zero]
  | add_one o ih =>
    rw [run_succ, run_succ, h o (lt_add_one o), ih (fun η hη => h η (hη.trans (lt_add_one o)))]
  | limit o ho ih =>
    funext c
    apply Option.ext
    intro γ
    rw [run_limit σ f o ho, run_limit τ f o ho]
    refine exists_congr fun β => and_congr_right fun hβ => forall_congr' fun η =>
      forall_congr' fun hη => ?_
    rw [ih η hη (fun η' h' => h η' (h'.trans hη))]

theorem lt_omega_block {η : Ordinal.{0}} {i : ℕ} (h : η < ω * ((i + 1 : ℕ) : Ordinal))
    (h' : ω * (i : Ordinal) ≤ η) : ∃ t : ℕ, η = ω * (i : Ordinal) + t := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h'
  have : δ < ω := by
    have h2 : ω * ((i + 1 : ℕ) : Ordinal) = ω * (i : Ordinal) + ω := by
      push_cast; rw [mul_add, mul_one]
    rw [h2] at h
    exact (add_lt_add_iff_left _).1 h
  obtain ⟨t, rfl⟩ := Ordinal.lt_omega0.1 this
  exact ⟨t, rfl⟩

theorem block_lt (i t : ℕ) : ω * (i : Ordinal.{0}) + t < ω * ((i + 1 : ℕ) : Ordinal) := by
  have h2 : ω * ((i + 1 : ℕ) : Ordinal.{0}) = ω * (i : Ordinal) + ω := by
    push_cast; rw [mul_add, mul_one]
  rw [h2]
  exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 t)

theorem block_limit (i : ℕ) : Order.IsSuccLimit (ω * ((i + 1 : ℕ) : Ordinal.{0})) := by
  have h2 : ω * ((i + 1 : ℕ) : Ordinal.{0}) = ω * (i : Ordinal) + ω := by
    push_cast; rw [mul_add, mul_one]
  rw [h2]
  exact Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0

theorem run_block (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (c : Cell L)
    (γ : Color) :
    run σ f (ω * ((i + 1 : ℕ) : Ordinal)) c = some γ ↔
      ∃ T : ℕ, ∀ t, T ≤ t → run σ f (ω * (i : Ordinal) + t) c = some γ := by
  rw [run_limit σ f _ (block_limit i)]
  constructor
  · rintro ⟨β, hβ, h⟩
    rcases le_total (ω * (i : Ordinal)) β with h1 | h1
    · obtain ⟨T, rfl⟩ := lt_omega_block hβ h1
      exact ⟨T, fun t ht => h _ (block_lt i t) (by gcongr)⟩
    · exact ⟨0, fun t _ => h _ (block_lt i t) (h1.trans (le_add_of_nonneg_right zero_le))⟩
  · rintro ⟨T, h⟩
    refine ⟨_, block_lt i T, fun η hη hb => ?_⟩
    obtain ⟨t, rfl⟩ := lt_omega_block hη ((le_add_of_nonneg_right zero_le).trans hb)
    exact h t (by simpa using hb)

theorem lt_omega_sq {η : Ordinal.{0}} (h : η < ω ^ 2) : ∃ i t : ℕ, η = ω * (i : Ordinal) + t := by
  rw [pow_two] at h
  have h1 : η / ω < ω := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).1 h
  obtain ⟨i, hi⟩ := Ordinal.lt_omega0.1 h1
  obtain ⟨t, ht⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt η Ordinal.omega0_ne_zero)
  exact ⟨i, t, by rw [← hi, ← ht, Ordinal.div_add_mod]⟩

theorem block_lt_sq (i t : ℕ) : ω * (i : Ordinal.{0}) + t < ω ^ 2 := by
  refine (block_lt i t).trans ?_
  rw [pow_two]
  exact (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).2 (Ordinal.natCast_lt_omega0 _)

theorem run_sq (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (c : Cell L) (γ : Color) (i₀ : ℕ)
    (h : ∀ i, i₀ ≤ i → ∀ t : ℕ, run σ f (ω * (i : Ordinal) + t) c = some γ) :
    run σ f (ω ^ 2) c = some γ := by
  have hl : Order.IsSuccLimit (ω ^ 2 : Ordinal.{0}) := by
    rw [pow_two]
    exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 Ordinal.omega0_pos
  rw [run_limit σ f _ hl]
  refine ⟨_, block_lt_sq i₀ 0, fun η hη hb => ?_⟩
  obtain ⟨i, t, rfl⟩ := lt_omega_sq hη
  refine h i ?_ t
  by_contra hc
  have h1 := block_lt i t
  have h2 : ω * ((i + 1 : ℕ) : Ordinal.{0}) ≤ ω * (i₀ : Ordinal) := by
    gcongr
    omega
  exact absurd (h1.trans_le (h2.trans ((le_add_of_nonneg_right zero_le).trans hb))) (lt_irrefl _)

open Classical in
/-- The transfinite sequence made of the blocks `tw i 0, tw i 1, …`. -/
noncomputable def ofBlocks (tw : ℕ → ℕ → BasicTwist L) : Ordinal.{0} → BasicTwist L :=
  fun η => if h : ∃ p : ℕ × ℕ, η = ω * (p.1 : Ordinal) + p.2 then tw h.choose.1 h.choose.2
    else tw 0 0

theorem block_inj {i t i' t' : ℕ}
    (h : ω * (i : Ordinal.{0}) + t = ω * (i' : Ordinal) + t') : i = i' ∧ t = t' := by
  have key : ∀ {i t i' t' : ℕ}, ω * (i : Ordinal.{0}) + t = ω * (i' : Ordinal) + t' → ¬ i < i' := by
    intro i t i' t' h hlt
    have h1 := block_lt i t
    have h2 : ω * ((i + 1 : ℕ) : Ordinal.{0}) ≤ ω * (i' : Ordinal) := by
      gcongr
      omega
    rw [h] at h1
    exact absurd (h1.trans_le (h2.trans (le_add_of_nonneg_right zero_le))) (lt_irrefl _)
  have h1 : i = i' := by
    have a := key h
    have b := key h.symm
    omega
  subst h1
  refine ⟨rfl, ?_⟩
  have := (add_right_inj _).1 h
  exact_mod_cast this

theorem ofBlocks_apply (tw : ℕ → ℕ → BasicTwist L) (i t : ℕ) :
    ofBlocks tw (ω * (i : Ordinal) + t) = tw i t := by
  have h : ∃ p : ℕ × ℕ, ω * (i : Ordinal.{0}) + t = ω * (p.1 : Ordinal) + p.2 := ⟨(i, t), rfl⟩
  rw [ofBlocks, dite_eq_left h]
  obtain ⟨h1, h2⟩ := block_inj h.choose_spec
  rw [← h1, ← h2]

end Runs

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

/-! ### Finite geometry of the local model -/

set_option synthInstance.maxSize 4000

/-- Which of the two clusters `C(a,c)`, `C(c,a)` a local cell belongs to. -/
def ori (q : LocCell) : Bool :=
  (decide (q.1.2.1.1 = q.1.1.1 + 1)) ^^ (q.1.1.2 ^^ (q.1.2.1.2 ^^ q.1.2.2.2))

/-- The axis carrying the symbol `c`. -/
def cax (q : LocCell) : Fin 3 := q.1.2.1.1

/-- The half-turn of the right face. -/
def Rsq : Equiv.Perm LocCell := ltw 2 0 true ^ 2

/-- Sign change of the infinite coordinate; it swaps the two clusters. -/
def phi (q : LocCell) : LocCell := ⟨(q.1.1, q.1.2.1, (q.1.2.2.1, !q.1.2.2.2)), q.2⟩

theorem ori_ltw : ∀ (k i : Fin 3) (s : Bool) (q : LocCell), ori (ltw k i s q) = ori q := by
  decide +kernel

theorem cax_ltw_one : ∀ (i : Fin 3) (s : Bool) (q : LocCell), cax (ltw 1 i s q) = cax q := by
  decide +kernel

theorem cax_ltw_sq : ∀ (k i : Fin 3) (s : Bool) (q : LocCell),
    cax ((ltw k i s ^ 2) q) = cax q := by
  decide +kernel

theorem cax_ltw_same : ∀ (k i : Fin 3) (s : Bool) (q : LocCell),
    cax (ltw k i s q) = i ↔ cax q = i := by
  decide +kernel

theorem ori_phi : ∀ q : LocCell, ori (phi q) = !ori q := by decide +kernel

theorem phi_ltw : ∀ (k i : Fin 3) (s : Bool) (q : LocCell), k ≠ 2 →
    phi (ltw k i s q) = ltw k i s (phi q) := by decide +kernel

theorem phi_phi : ∀ q : LocCell, phi (phi q) = q := by decide +kernel

theorem geo_ring : ∀ (x : Fin 3) (s : Bool), ∃ u : LocCell, ori u = true ∧ cax u = x ∧
    [u, ltw 1 x s u, ltw 1 x s (ltw 1 x s u), ltw 1 x s (ltw 1 x s (ltw 1 x s u))].Nodup := by
  decide +kernel

theorem geo_face : ∀ (x : Fin 3) (s : Bool), ∃ u : LocCell, ori u = true ∧ cax u ≠ x ∧
    [u, ltw 2 x s u, ltw 2 x s (ltw 2 x s u), ltw 2 x s (ltw 2 x s (ltw 2 x s u))].Nodup := by
  decide +kernel

theorem geo_c1 : ∀ (x : Fin 3) (s : Bool) (y : Fin 3) (s' : Bool), y ≠ x → ∃ u : LocCell,
    ori u = true ∧ [(ltw 0 x s ^ 2) u, u, ltw 2 y s' u, ltw 2 y s' (ltw 2 y s' u),
      ltw 2 y s' (ltw 2 y s' (ltw 2 y s' u))].Nodup := by
  decide +kernel

theorem geo_c2 : ∀ (x : Fin 3) (s : Bool) (y : Fin 3) (s' : Bool), y ≠ x → ∃ u : LocCell,
    ori u = true ∧ [ltw 1 y s' u, u, ltw 0 x s u, ltw 0 x s (ltw 0 x s u),
      ltw 0 x s (ltw 0 x s (ltw 0 x s u))].Nodup := by
  decide +kernel

theorem geo_t : ∀ (x : Fin 3) (s : Bool) (y : Fin 3) (s' : Bool), y ≠ x → ∃ u : LocCell,
    ori u = true ∧ cax u = x ∧ [u, (ltw 1 x s ^ 2) u, (ltw 2 y s' ^ 2) u].Nodup := by
  decide +kernel

theorem geo_dx : ∀ (x : Fin 3) (s : Bool), ∃ u v : LocCell,
    ori u = true ∧ ori v = true ∧ cax u = x ∧ cax v = x ∧
      [u, (ltw 1 x s ^ 2) u, v, (ltw 1 x s ^ 2) v].Nodup := by
  decide +kernel

theorem geo_dw : ∀ (x : Fin 3) (s : Bool) (w : Fin 3) (s' : Bool), w ≠ x → ∃ u v : LocCell,
    ori u = true ∧ ori v = true ∧ cax u = w ∧ cax v = w ∧
      [u, (ltw 0 x s ^ 2) u, v, (ltw 2 x s' ^ 2) v].Nodup := by
  decide +kernel

theorem geo_p : ∀ (x : Fin 3) (s : Bool) (w : Fin 3), w ≠ x → ∃ u : LocCell,
    ori u = true ∧ cax u = w ∧ u ≠ (ltw 0 x s ^ 2) u := by
  decide +kernel

theorem card_cax : ∀ w : Fin 3,
    (Finset.univ.filter (fun q : LocCell => ori q = true ∧ cax q = w)).card = 8 := by
  decide +kernel

theorem card_ori : ∀ o : Bool, (Finset.univ.filter (fun q : LocCell => ori q = o)).card = 24 := by
  decide +kernel

/-- The two pairs of cells of the cluster `o` exchanged by the half-turn of the right face. -/
theorem exists_pairs : ∀ o : Bool, ∃ p₁ p₂ : LocCell, ori p₁ = o ∧ ori p₂ = o ∧
    [p₁, Rsq p₁, p₂, Rsq p₂].Nodup ∧
    ∀ q : LocCell, ori q = o → Rsq q = q ∨ q = p₁ ∨ q = Rsq p₁ ∨ q = p₂ ∨ q = Rsq p₂ := by
  decide +kernel

theorem Rsq_Rsq : ∀ q : LocCell, Rsq (Rsq q) = q := by decide +kernel

theorem ori_Rsq : ∀ q : LocCell, ori (Rsq q) = ori q := by decide +kernel

theorem solQ_balanced : ∀ (o : Bool) (γ : Color),
    (Finset.univ.filter (fun q : LocCell => ori q = o ∧ solQ q = γ)).card = 4 := by decide +kernel

theorem solQ_Rsq : ∀ q : LocCell, solQ (Rsq q) = solQ q := by decide +kernel

/-! ### Colourings with prescribed colour counts -/

theorem exists_quota {α : Type} [DecidableEq α] (B : Finset α) (n : Color → ℕ)
    (h : ∑ γ, n γ = B.card) : ∃ c : α → Color, ∀ γ, (B.filter (fun q => c q = γ)).card = n γ := by
  have h1 : Fintype.card B = Fintype.card (Σ γ : Color, Fin (n γ)) := by
    simp [h]
  let e := Fintype.equivOfCardEq h1
  refine ⟨fun q => if hq : q ∈ B then (e ⟨q, hq⟩).1 else (0, true), fun γ => ?_⟩
  have h2 : (Finset.univ.filter (fun z : Σ γ : Color, Fin (n γ) => z.1 = γ)).card = n γ := by
    have : (Finset.univ.filter (fun z : Σ γ : Color, Fin (n γ) => z.1 = γ))
        = Finset.univ.image (fun i : Fin (n γ) => (⟨γ, i⟩ : Σ γ : Color, Fin (n γ))) := by
      ext ⟨g, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro rfl; exact ⟨i, rfl⟩
      · rintro ⟨j, hj⟩; exact (congrArg Sigma.fst hj).symm
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  rw [← h2]
  refine Finset.card_bij' (fun q hq => e ⟨q, (Finset.mem_filter.1 hq).1⟩)
    (fun z _ => (e.symm z).1) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
    simpa [h3] using h4
  · intro z hz
    simpa using hz
  · intro q hq
    simp
  · intro z hz
    simp

theorem exists_quota_ext {α : Type} [DecidableEq α] (B P : Finset α) (c₀ : α → Color)
    (n : Color → ℕ) (h : ∑ γ, n γ = B.card)
    (h0 : ∀ γ, ((B ∩ P).filter (fun q => c₀ q = γ)).card ≤ n γ) :
    ∃ c : α → Color, (∀ q ∈ B, q ∈ P → c q = c₀ q) ∧
      ∀ γ, (B.filter (fun q => c q = γ)).card = n γ := by
  obtain ⟨c, hc⟩ := exists_quota (B \ P)
    (fun γ => n γ - ((B ∩ P).filter (fun q => c₀ q = γ)).card) (by
      rw [Finset.sum_tsub_distrib _ (fun γ _ => h0 γ), h,
        ← Finset.card_eq_sum_card_fiberwise (f := c₀) (t := Finset.univ) (by simp)]
      have := Finset.card_sdiff_add_card_inter B P
      omega)
  refine ⟨fun q => if q ∈ P then c₀ q else c q, fun q _ h => by simp [h], fun γ => ?_⟩
  have h1 : B.filter (fun q => (if q ∈ P then c₀ q else c q) = γ) =
      ((B ∩ P).filter (fun q => c₀ q = γ)) ∪ ((B \ P).filter (fun q => c q = γ)) := by
    ext q
    by_cases hq : q ∈ P <;> simp [hq]
  rw [h1, Finset.card_union_of_disjoint, hc]
  · have := h0 γ; omega
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at hq hq'
    exact hq'.1.2 hq.1.2

theorem exists_quota_two {α : Type} [DecidableEq α] (A X P : Finset α) (hX : X ⊆ A)
    (c₀ : α → Color) (n m : Color → ℕ) (hn : ∑ γ, n γ = X.card) (hm : ∑ γ, m γ + X.card = A.card)
    (h0 : ∀ γ, ((X ∩ P).filter (fun q => c₀ q = γ)).card ≤ n γ)
    (h1 : ∀ γ, (((A \ X) ∩ P).filter (fun q => c₀ q = γ)).card ≤ m γ) :
    ∃ c : α → Color, (∀ q ∈ A, q ∈ P → c q = c₀ q) ∧
      (∀ γ, (X.filter (fun q => c q = γ)).card = n γ) ∧
      ∀ γ, (A.filter (fun q => c q = γ)).card = n γ + m γ := by
  obtain ⟨c, hc, hc'⟩ := exists_quota_ext X P c₀ n hn h0
  obtain ⟨d, hd, hd'⟩ := exists_quota_ext (A \ X) P c₀ m
    (by have := Finset.card_sdiff_add_card_eq_card hX; omega) h1
  have e1 : ∀ γ, X.filter (fun q => (if q ∈ X then c q else d q) = γ)
      = X.filter (fun q => c q = γ) := fun γ =>
    Finset.filter_congr (fun q hq => by simp [hq])
  refine ⟨fun q => if q ∈ X then c q else d q, ?_, ?_, ?_⟩
  · intro q hq hP
    by_cases h : q ∈ X
    · simp only [h, ite_true]; exact hc q h hP
    · simp only [h, ite_false]; exact hd q (by simp [hq, h]) hP
  · intro γ; rw [e1, hc']
  · intro γ
    have : A.filter (fun q => (if q ∈ X then c q else d q) = γ) =
        X.filter (fun q => c q = γ) ∪ (A \ X).filter (fun q => d q = γ) := by
      ext q
      by_cases hq : q ∈ X
      · simp [hq, hX hq]
      · simp [hq]
    rw [this, Finset.card_union_of_disjoint, hc', hd']
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hq hq'
    exact hq'.1.2 hq.1

/-- Colour counts `(2,2,1,1,1,1)`. -/
def cnt₁ (γ : Color) : ℕ := if γ.1 = 0 then 2 else 1
/-- Colour counts `(2,2,3,3,3,3)`. -/
def cnt₂ (γ : Color) : ℕ := if γ.1 = 0 then 2 else 3
/-- Colour counts `(1,1,3,1,1,1)`. -/
def cnt₃ (γ : Color) : ℕ := if γ = (1, true) then 3 else 1
/-- Colour counts `(3,3,1,3,3,3)`. -/
def cnt₄ (γ : Color) : ℕ := if γ = (1, true) then 1 else 3

theorem coloring_one {α : Type} [DecidableEq α] (A X : Finset α) (hA : A.card = 24)
    (hX : X ⊆ A) (hX8 : X.card = 8) (p₁ p₁' p₂ p₂' : α) (hp₁ : p₁ ∈ A) (hp₁' : p₁' ∈ A)
    (hp₂ : p₂ ∈ A) (hp₂' : p₂' ∈ A) (hd : [p₁, p₁', p₂, p₂'].Nodup) :
    ∃ c : α → Color, (∀ γ, (A.filter (fun q => c q = γ)).card = 4) ∧ c p₁ = c p₁' ∧
      c p₂ = c p₂' ∧ ∀ γ, 1 ≤ (X.filter (fun q => c q = γ)).card ∧
        (X.filter (fun q => c q = γ)).card ≤ 2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hd
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6, -⟩ := hd
  let P : Finset α := {p₁, p₁', p₂, p₂'}
  let c₀ : α → Color := fun q => if q = p₁ ∨ q = p₁' then (0, true) else (0, false)
  have key : ∀ (Y : Finset α) (γ : Color),
      ((Y ∩ P).filter (fun q => c₀ q = γ)).card ≤ if γ.1 = 0 then 2 else 0 := by
    intro Y γ
    have : (Y ∩ P).filter (fun q => c₀ q = γ) ⊆
        if γ = (0, true) then {p₁, p₁'} else if γ = (0, false) then {p₂, p₂'} else ∅ := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_inter, P, Finset.mem_insert,
        Finset.mem_singleton, c₀] at hq
      obtain ⟨⟨-, h1⟩, h2⟩ := hq
      split_ifs at h2 with h3
      · subst h2; simpa using h3
      · subst h2
        simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, ite_false, ite_true]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    refine (Finset.card_le_card this).trans ?_
    split_ifs with h1 h2 h3 h4 <;> first | exact Finset.card_le_two | simp_all
  obtain ⟨c, h1, h2, h3⟩ := exists_quota_two A X P hX c₀ cnt₁ cnt₂ (by rw [hX8]; decide)
    (by rw [hX8, hA]; decide)
    (fun γ => (key X γ).trans (by unfold cnt₁; split_ifs <;> simp))
    (fun γ => (key _ γ).trans (by unfold cnt₂; split_ifs <;> simp))
  refine ⟨c, fun γ => ?_, ?_, ?_, fun γ => ?_⟩
  · rw [h3]; revert γ; decide
  · rw [h1 _ hp₁ (by simp [P]), h1 _ hp₁' (by simp [P])]; simp [c₀]
  · rw [h1 _ hp₂ (by simp [P]), h1 _ hp₂' (by simp [P])]
    simp [c₀, Ne.symm d2, Ne.symm d3, Ne.symm d4, Ne.symm d5]
  · rw [h2]; revert γ; decide

theorem coloring_two {α : Type} [DecidableEq α] (A X V : Finset α) (hA : A.card = 24)
    (hX : X ⊆ A) (hX8 : X.card = 8) (p₁ p₁' p₂ p₂' : α) (hp₁ : p₁ ∈ A) (hp₁' : p₁' ∈ A)
    (hp₂ : p₂ ∈ A) (hp₂' : p₂' ∈ A) (hd : [p₁, p₁', p₂, p₂'].Nodup) (h₁ : p₁ ∉ X) (h₂ : p₂ ∉ X)
    (hV : V ⊆ X) (hV3 : V.card = 3) (hV₁ : p₁' ∉ V) (hV₂ : p₂' ∉ V) :
    ∃ c : α → Color, (∀ γ, (A.filter (fun q => c q = γ)).card = 4) ∧ c p₁ = c p₁' ∧
      c p₂ = c p₂' ∧ ∀ q ∈ X, ∀ q' ∈ X, q ≠ q' → c q = c q' → q ∈ V ∧ q' ∈ V := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hd
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6, -⟩ := hd
  have v1 : p₁ ∉ V := fun h => h₁ (hV h)
  have v2 : p₂ ∉ V := fun h => h₂ (hV h)
  let P : Finset α := {p₁, p₁', p₂, p₂'} ∪ V
  let c₀ : α → Color := fun q => if q ∈ V then (1, true) else
    if q = p₁ ∨ q = p₁' then (0, true) else (0, false)
  have sub : ∀ (Y : Finset α) (γ : Color), (Y ∩ P).filter (fun q => c₀ q = γ) ⊆
      if γ = (1, true) then Y ∩ V else if γ = (0, true) then Y ∩ {p₁, p₁'} else
        if γ = (0, false) then Y ∩ {p₂, p₂'} else ∅ := by
    intro Y γ q hq
    simp only [Finset.mem_filter, Finset.mem_inter, P, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton, c₀] at hq
    obtain ⟨⟨h0, h1⟩, h2⟩ := hq
    split_ifs at h2 with h3 h4
    · subst h2; simp [h0, h3]
    · subst h2; simpa [h0] using h4
    · subst h2
      simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, ite_false, ite_true, zero_ne_one,
        false_and, Finset.mem_inter, h0, Finset.mem_insert, Finset.mem_singleton]
      tauto
  obtain ⟨c, h1, h2, h3⟩ := exists_quota_two A X P hX c₀ cnt₃ cnt₄ (by rw [hX8]; decide)
    (by rw [hX8, hA]; decide)
    (fun γ => by
      refine (Finset.card_le_card (sub X γ)).trans ?_
      unfold cnt₃
      split_ifs with g1 g2 g3
      · exact (Finset.card_le_card Finset.inter_subset_right).trans hV3.le
      · refine (Finset.card_le_card (t := {p₁'}) ?_).trans (by simp)
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with ⟨hq, rfl | rfl⟩
        · exact absurd hq h₁
        · rfl
      · refine (Finset.card_le_card (t := {p₂'}) ?_).trans (by simp)
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with ⟨hq, rfl | rfl⟩
        · exact absurd hq h₂
        · rfl
      · simp)
    (fun γ => by
      refine (Finset.card_le_card (sub _ γ)).trans ?_
      unfold cnt₄
      split_ifs with g1 g2 g3
      · have : (A \ X) ∩ V = ∅ := by
          ext q
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, h⟩, h'⟩
          exact h (hV h')
        simp [this]
      · exact (Finset.card_le_card Finset.inter_subset_right).trans
          (Finset.card_le_two.trans (by norm_num))
      · exact (Finset.card_le_card Finset.inter_subset_right).trans
          (Finset.card_le_two.trans (by norm_num))
      · simp)
  have hVc : ∀ q ∈ V, c q = (1, true) := fun q hq => by
    rw [h1 q (hX (hV hq)) (by simp [P, hq])]; simp [c₀, hq]
  refine ⟨c, fun γ => ?_, ?_, ?_, ?_⟩
  · rw [h3]; revert γ; decide
  · rw [h1 _ hp₁ (by simp [P]), h1 _ hp₁' (by simp [P])]; simp [c₀, v1, hV₁]
  · rw [h1 _ hp₂ (by simp [P]), h1 _ hp₂' (by simp [P])]
    simp [c₀, v2, hV₂, Ne.symm d2, Ne.symm d3, Ne.symm d4, Ne.symm d5]
  · intro q hq q' hq' hne heq
    by_cases hγ : c q = (1, true)
    · have hVe : V = X.filter (fun q => c q = (1, true)) := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp [hV hz, hVc z hz]
        · rw [h2, hV3]; decide
      rw [hVe]
      simp [hq, hq', hγ, ← heq]
    · exfalso
      have h4 := h2 (c q)
      have h5 : cnt₃ (c q) = 1 := by simp [cnt₃, hγ]
      rw [h5, Finset.card_eq_one] at h4
      obtain ⟨z, hz⟩ := h4
      have a1 : q ∈ ({z} : Finset α) := by rw [← hz]; simp [hq]
      have a2 : q' ∈ ({z} : Finset α) := by rw [← hz]; simp [hq', heq]
      rw [Finset.mem_singleton] at a1 a2
      exact hne (a1.trans a2.symm)

theorem exists_three {α : Type} [DecidableEq α] (B : Finset α) (f : α → Color) (hB : 5 ≤ B.card)
    (h : ∀ γ, (B.filter (fun q => f q = γ)).card ≤ 2) :
    ∃ V ⊆ B, V.card = 3 ∧ ∀ q ∈ V, ∀ q' ∈ V, f q = f q' → q = q' := by
  have h1 : B.card ≤ 2 * (B.image f).card :=
    Finset.card_le_mul_card_image B 2 (fun γ _ => h γ)
  obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (B.image f).card by omega)
  have h2 : ∀ γ : T, ∃ q ∈ B, f q = γ := fun γ => by simpa using hT γ.2
  choose g hg hg' using h2
  have ginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg', hab, hg'])
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hq
    exact hg γ
  · rw [Finset.card_image_of_injective _ ginj]; simp [hT3]
  · intro q hq q' hq' he
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨γ', -, rfl⟩ := Finset.mem_image.1 hq'
    rw [hg', hg'] at he
    rw [Subtype.ext he]

/-! ### The finite obstruction -/

theorem perm_inv_self {α : Type} (a : Equiv.Perm α) (q : α) : a (a⁻¹ q) = q :=
  Equiv.apply_symm_apply a q

/-- Four cells of every colour in both clusters. -/
def Balanced (s : LocCell → Color) : Prop :=
  ∀ (o : Bool) (γ : Color), (Finset.univ.filter (fun q => ori q = o ∧ s q = γ)).card = 4

/-- Balanced and invariant under the half-turn of the right face. -/
def Good (s : LocCell → Color) : Prop := Balanced s ∧ ∀ q, s (Rsq q) = s q

/-- The cells of one cluster. -/
def cl (o : Bool) : Finset LocCell := Finset.univ.filter (fun q => ori q = o)

theorem Balanced.comp {s : LocCell → Color} (hs : Balanced s) (π : Equiv.Perm LocCell)
    (hπ : ∀ q, ori (π q) = ori q) : Balanced (s ∘ π) := by
  intro o γ
  rw [← hs o γ]
  refine Finset.card_bij (fun q _ => π q) ?_ ?_ ?_
  · intro q hq; simpa [hπ] using hq
  · intro a _ b _ h; exact π.injective h
  · intro b hb
    refine ⟨π.symm b, ?_, by simp⟩
    have := hπ (π.symm b)
    rw [Equiv.apply_symm_apply] at this
    simpa [← this] using hb

theorem Balanced.five {s : LocCell → Color} (hs : Balanced s) (l : List LocCell) (hl : l.Nodup)
    (h5 : 5 ≤ l.length) (o : Bool) (γ : Color) (h : ∀ q ∈ l, ori q = o ∧ s q = γ) : False := by
  have h1 : l.toFinset ⊆ Finset.univ.filter (fun q => ori q = o ∧ s q = γ) := by
    intro q hq
    simpa using h q (by simpa using hq)
  have h2 := Finset.card_le_card h1
  rw [hs, List.toFinset_card_of_nodup hl] at h2
  omega

theorem count_ge {s : LocCell → Color} (X : Finset LocCell) (l : List LocCell) (hl : l.Nodup)
    (γ : Color) (h : ∀ q ∈ l, q ∈ X ∧ s q = γ) :
    l.length ≤ (X.filter (fun q => s q = γ)).card := by
  rw [← List.toFinset_card_of_nodup hl]
  refine Finset.card_le_card fun q hq => ?_
  simpa using h q (by simpa using hq)

theorem coloring_cl_one (o : Bool) (X : Finset LocCell) (hX : X ⊆ cl o) (hX8 : X.card = 8) :
    ∃ c : LocCell → Color, (∀ γ, ((cl o).filter (fun q => c q = γ)).card = 4) ∧
      (∀ q, ori q = o → c (Rsq q) = c q) ∧ ∀ γ, 1 ≤ (X.filter (fun q => c q = γ)).card ∧
        (X.filter (fun q => c q = γ)).card ≤ 2 := by
  obtain ⟨p₁, p₂, h1, h2, h3, h4⟩ := exists_pairs o
  obtain ⟨c, a, b, d, e⟩ := coloring_one (cl o) X (card_ori o) hX hX8 p₁ (Rsq p₁) p₂ (Rsq p₂)
    (by simp [cl, h1]) (by simp [cl, h1, ori_Rsq]) (by simp [cl, h2]) (by simp [cl, h2, ori_Rsq]) h3
  refine ⟨c, a, fun q hq => ?_, e⟩
  rcases h4 q hq with h | h | h | h | h
  · rw [h]
  · rw [h, b]
  · rw [h, Rsq_Rsq, b]
  · rw [h, d]
  · rw [h, Rsq_Rsq, d]

theorem assemble (c : Bool → LocCell → Color)
    (h : ∀ o γ, ((cl o).filter (fun q => c o q = γ)).card = 4)
    (h' : ∀ o q, ori q = o → c o (Rsq q) = c o q) : Good (fun q => c (ori q) q) := by
  constructor
  · intro o γ
    rw [← h o γ, cl, Finset.filter_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
  · intro q
    simp only [ori_Rsq]
    exact h' _ q rfl

/-- The cells of the first cluster with `c` on the axis `w`. -/
def Xw (w : Fin 3) : Finset LocCell := Finset.univ.filter (fun q => ori q = true ∧ cax q = w)

theorem card_Xw (w : Fin 3) : (Xw w).card = 8 := by
  rw [Xw]; exact card_cax w

theorem card_cl (o : Bool) : (cl o).card = 24 := by
  rw [cl]; exact card_ori o

theorem image_card (π : Equiv.Perm LocCell) (X : Finset LocCell) : (X.image π).card = X.card :=
  Finset.card_image_of_injective _ π.injective

theorem count_image (π : Equiv.Perm LocCell) (X : Finset LocCell) (c : LocCell → Color)
    (γ : Color) : ((X.image π).filter (fun q => c q = γ)).card
      = (X.filter (fun q => c (π q) = γ)).card := by
  rw [Finset.filter_image, image_card]

set_option maxHeartbeats 1000000 in
/-- First colouring: every colour occurs once or twice in `Xw x`. -/
theorem state_one (π : Equiv.Perm LocCell) (hπ : ∀ q, ori (π q) = ori q) (x : Fin 3) :
    ∃ s, Good s ∧ ∀ γ, 1 ≤ ((Xw x).filter (fun q => s (π q) = γ)).card ∧
      ((Xw x).filter (fun q => s (π q) = γ)).card ≤ 2 := by
  have hX : (Xw x).image π ⊆ cl true := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [cl, hπ, hu.1]
  obtain ⟨c, h1, h2, h3⟩ := coloring_cl_one true _ hX (by rw [image_card, card_Xw])
  obtain ⟨u, hu, hu8⟩ := Finset.exists_subset_card_eq (s := cl false) (n := 8)
    (by rw [card_cl]; norm_num)
  obtain ⟨d, k1, k2, -⟩ := coloring_cl_one false u hu hu8
  refine ⟨fun q => (fun o => if o = true then c else d) (ori q) q, assemble (fun o => if o = true then c else d) ?_ ?_, ?_⟩
  · intro o γ; cases o
    · simpa using k1 γ
    · simpa using h1 γ
  · intro o q hq; cases o
    · simpa using k2 q hq
    · simpa using h2 q hq
  · intro γ
    have := h3 γ
    rw [count_image] at this
    have e : (Xw x).filter (fun q => (fun q => (fun o => if o = true then c else d) (ori q) q)
        (π q) = γ) = (Xw x).filter (fun q => c (π q) = γ) := by
      refine Finset.filter_congr fun q hq => ?_
      simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [hπ, hq.1]
    rw [e]; exact this

/-- `phi` as a permutation. -/
def phiP : Equiv.Perm LocCell := ⟨phi, phi, phi_phi, phi_phi⟩

set_option maxHeartbeats 1000000 in
/-- Second colouring: on some `Xw w` at most three cells of the first cluster share a colour with
another one, and none of these coincidences also holds in the second cluster. -/
theorem state_two (π : Equiv.Perm LocCell) (hπ : ∀ q, ori (π q) = ori q) :
    ∃ s, Good s ∧ ∃ w, ∃ V : Finset LocCell, V.card = 3 ∧
      (∀ q ∈ Xw w, ∀ q' ∈ Xw w, q ≠ q' → s (π q) = s (π q') → q ∈ V ∧ q' ∈ V) ∧
      ∀ q ∈ V, ∀ q' ∈ V, s (π (phi q)) = s (π (phi q')) → q = q' := by
  obtain ⟨p₁, p₂, h1, h2, h3, h4⟩ := exists_pairs true
  obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin 3, w ≠ cax (π.symm p₁) ∧ w ≠ cax (π.symm p₂) := by
    generalize cax (π.symm p₁) = a
    generalize cax (π.symm p₂) = b
    revert a b; decide
  have hXsub : (Xw w).image π ⊆ cl true := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [cl, hπ, hu.1]
  have hYsub : (Xw w).image (phiP.trans π) ⊆ cl false := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [cl, hπ, phiP, ori_phi, hu.1]
  obtain ⟨d, k1, k2, k3⟩ := coloring_cl_one false _ hYsub (by rw [image_card, card_Xw])
  let B : Finset LocCell := (Xw w) \ {π.symm (Rsq p₁), π.symm (Rsq p₂)}
  have hB : 5 ≤ B.card := by
    have e1 := Finset.le_card_sdiff ({π.symm (Rsq p₁), π.symm (Rsq p₂)} : Finset LocCell) (Xw w)
    have e2 : ({π.symm (Rsq p₁), π.symm (Rsq p₂)} : Finset LocCell).card ≤ 2 :=
      Finset.card_le_two
    have e3 : (Xw w).card = 8 := card_Xw w
    show 5 ≤ ((Xw w) \ {π.symm (Rsq p₁), π.symm (Rsq p₂)}).card
    omega
  obtain ⟨V, hVB, hV3, hVi⟩ := exists_three B (fun q => d (π (phi q))) hB (by
    intro γ
    refine le_trans ?_ (k3 γ).2
    rw [count_image]
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
  have hVX : V ⊆ Xw w := hVB.trans Finset.sdiff_subset
  have notin : ∀ p, w ≠ cax (π.symm p) → p ∉ (Xw w).image π := by
    intro p hp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [hu.2] at hp
  have notV : ∀ p, π.symm p ∈ ({π.symm (Rsq p₁), π.symm (Rsq p₂)} : Finset LocCell) →
      p ∉ V.image π := by
    intro p hp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    rw [Equiv.symm_apply_apply] at hp
    exact (Finset.mem_sdiff.1 (hVB hu)).2 hp
  obtain ⟨c, a1, a2, a3, a4⟩ := coloring_two (cl true) ((Xw w).image π) (V.image π)
    (card_cl true) hXsub (by rw [image_card, card_Xw]) p₁ (Rsq p₁) p₂ (Rsq p₂)
    (by simp [cl, h1]) (by simp [cl, h1, ori_Rsq]) (by simp [cl, h2]) (by simp [cl, h2, ori_Rsq]) h3
    (notin _ hw1) (notin _ hw2) (Finset.image_subset_image hVX) (by rw [image_card, hV3])
    (notV _ (by simp)) (notV _ (by simp))
  have cR : ∀ q, ori q = true → c (Rsq q) = c q := by
    intro q hq
    rcases h4 q hq with h | h | h | h | h
    · rw [h]
    · rw [h, a2]
    · rw [h, Rsq_Rsq, a2]
    · rw [h, a3]
    · rw [h, Rsq_Rsq, a3]
  have o1 : ∀ q ∈ Xw w, ori q = true := fun q hq => by
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hq.1
  refine ⟨fun q => (fun o => if o = true then c else d) (ori q) q, assemble (fun o => if o = true then c else d) ?_ ?_, w, V, hV3,
    ?_, ?_⟩
  · intro o γ; cases o
    · simpa using k1 γ
    · simpa using a1 γ
  · intro o q hq; cases o
    · simpa using k2 q hq
    · simpa using cR q hq
  · intro q hq q' hq' hne he
    simp only [hπ, o1 q hq, o1 q' hq', ite_true] at he
    have := a4 (π q) (Finset.mem_image_of_mem _ hq) (π q') (Finset.mem_image_of_mem _ hq')
      (fun h => hne (π.injective h)) he
    simpa using this
  · intro q hq q' hq' he
    simp only [hπ, ori_phi, o1 q (hVX hq), o1 q' (hVX hq'), Bool.not_true, Bool.false_eq_true,
      ite_false] at he
    exact hVi q hq q' hq' he

/-- Invariance of a colouring of the local model under the twists that are used infinitely often:
`S` (`O`) are the slices twisted infinitely often (by odd powers), `F` (`G`) the faces. -/
structure Inv (S O F G : Color → Prop) (e : LocCell → Color) : Prop where
  s0 : ∀ t, S t → ∀ q, e ((ltw 0 t.1 t.2 ^ 2) q) = e q
  s1 : ∀ t, S t → ∀ q, e ((ltw 1 t.1 t.2 ^ 2) q) = e q
  o0 : ∀ t, O t → ∀ q, e (ltw 0 t.1 t.2 q) = e q
  o1 : ∀ t, O t → ∀ q, e (ltw 1 t.1 t.2 q) = e q
  f : ∀ t, F t → ∀ q, e ((ltw 2 t.1 t.2 ^ 2) q) = e q
  g : ∀ t, G t → ∀ q, e (ltw 2 t.1 t.2 q) = e q

/-- The motions available late in the block. -/
def gens (S O F G : Color → Prop) : Set (Equiv.Perm LocCell) :=
  {μ | (∃ t : Color, μ = ltw 1 t.1 t.2) ∨ (∃ t : Color, O t ∧ μ = ltw 0 t.1 t.2) ∨
    (∃ t : Color, S t ∧ μ = ltw 0 t.1 t.2 ^ 2) ∨ (∃ t : Color, G t ∧ μ = ltw 2 t.1 t.2) ∨
    (∃ t : Color, F t ∧ μ = ltw 2 t.1 t.2 ^ 2)}

theorem ori_ltw_sq (k i : Fin 3) (s : Bool) (q : LocCell) :
    ori ((ltw k i s ^ 2) q) = ori q := by
  rw [pow_two, Equiv.Perm.mul_apply, ori_ltw, ori_ltw]

theorem closure_pres {β : Type} (g : LocCell → β) (A : Set (Equiv.Perm LocCell))
    (h : ∀ μ ∈ A, ∀ q, g (μ q) = g q) (ν : Equiv.Perm LocCell) (hν : ν ∈ Subgroup.closure A) :
    ∀ q, g (ν q) = g q := by
  induction hν using Subgroup.closure_induction with
  | mem μ hμ => exact h μ hμ
  | one => intro q; rfl
  | mul a b _ _ ha hb => intro q; rw [Equiv.Perm.mul_apply, ha, hb]
  | inv a _ ha => intro q; rw [← ha (a⁻¹ q), perm_inv_self]

theorem gens_ori (S O F G : Color → Prop) : ∀ μ ∈ gens S O F G, ∀ q, ori (μ q) = ori q := by
  rintro μ (⟨t, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) q <;>
    first | exact ori_ltw _ _ _ _ | exact ori_ltw_sq _ _ _ _

theorem mem_Xw {w : Fin 3} {q : LocCell} : q ∈ Xw w ↔ ori q = true ∧ cax q = w := by simp [Xw]

theorem obstruct (S O F G : Color → Prop) (t₀ : Color) (hS : S t₀) (hOS : ∀ t, O t → S t)
    (π : Equiv.Perm LocCell) (hπ : ∀ q, ori (π q) = ori q) :
    ∃ s, Good s ∧ ∀ ν ∈ Subgroup.closure (gens S O F G),
      ¬ Inv S O F G (fun q => s (π (ν q))) := by
  obtain ⟨⟨x, z⟩, hx, hxO⟩ : ∃ t, S t ∧ ((∃ t', O t') → O t) := by
    by_cases h : ∃ t', O t'
    · obtain ⟨t', h'⟩ := h
      exact ⟨t', hOS _ h', fun _ => h'⟩
    · exact ⟨t₀, hS, fun h' => absurd h' h⟩
  have bal : ∀ s, Good s → ∀ ν ∈ Subgroup.closure (gens S O F G),
      Balanced (fun q => s (π (ν q))) := by
    intro s hs ν hν
    exact (hs.1.comp π hπ).comp ν (closure_pres ori _ (gens_ori S O F G) ν hν)
  by_cases hbad : ∃ t, (O t ∨ G t) ∧ t.1 ≠ x
  · refine ⟨solQ, ⟨solQ_balanced, solQ_Rsq⟩, fun ν hν hI => ?_⟩
    have hb := bal solQ ⟨solQ_balanced, solQ_Rsq⟩ ν hν
    obtain ⟨⟨y, z'⟩, h | h, hy⟩ := hbad
    · obtain ⟨u, h1, h2⟩ := geo_c2 x z y z' hy
      refine hb.five _ h2 (by simp) true (solQ (π (ν u))) ?_
      have i1 := hI.o1 _ h
      have i2 := hI.o0 _ (hxO ⟨_, h⟩)
      simp only at i1 i2
      simp [ori_ltw, h1, i1, i2]
    · obtain ⟨u, h1, h2⟩ := geo_c1 x z y z' hy
      refine hb.five _ h2 (by simp) true (solQ (π (ν u))) ?_
      have i1 := hI.g _ h
      have i2 := hI.s0 _ hx
      simp only at i1 i2
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ori_ltw, ori_ltw_sq, h1, i1, i2, and_self]
  have hOx : ∀ t, O t → t.1 = x := fun t h => by_contra fun h' => hbad ⟨t, Or.inl h, h'⟩
  have hGx : ∀ t, G t → t.1 = x := fun t h => by_contra fun h' => hbad ⟨t, Or.inr h, h'⟩
  by_cases hA : (∃ t, O t) ∨ (∃ t, G t) ∨ ∃ t, F t ∧ t.1 ≠ x
  · obtain ⟨s, hs, hcount⟩ := state_one π hπ x
    refine ⟨s, hs, fun ν hν hI => ?_⟩
    have po := closure_pres ori _ (gens_ori S O F G) ν hν
    have pc : ∀ q, (cax (ν q) = x) = (cax q = x) := by
      refine closure_pres (fun q => cax q = x) _ ?_ ν hν
      rintro μ (⟨t, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩) q
      · simp only [cax_ltw_one]
      · rw [← hOx t h]; exact propext (cax_ltw_same _ _ _ _)
      · simp only [cax_ltw_sq]
      · rw [← hGx t h]; exact propext (cax_ltw_same _ _ _ _)
      · simp only [cax_ltw_sq]
    have hcount' : ∀ γ, 1 ≤ ((Xw x).filter (fun q => s (π (ν q)) = γ)).card ∧
        ((Xw x).filter (fun q => s (π (ν q)) = γ)).card ≤ 2 := by
      intro γ
      have e : (Xw x).image ν = Xw x := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
          rw [mem_Xw] at hu ⊢
          exact ⟨by rw [po, hu.1], by rw [pc]; exact hu.2⟩
        · rw [image_card]
      have := count_image ν (Xw x) (fun q => s (π q)) γ
      rw [e] at this
      rw [← this]
      exact hcount γ
    rcases hA with hA | ⟨⟨y, z'⟩, h⟩ | ⟨⟨y, z'⟩, h, hy⟩
    · obtain ⟨u, h1, h2, h3⟩ := geo_ring x z
      have i1 := hI.o1 _ (hxO hA)
      simp only at i1
      have := count_ge (s := fun q => s (π (ν q))) (Xw x) _ h3 (s (π (ν u))) (by
        simp [mem_Xw, ori_ltw, cax_ltw_one, h1, h2, i1])
      have h4 := (hcount' (s (π (ν u)))).2
      simp only [List.length_cons, List.length_nil] at this
      omega
    · have hy : y = x := hGx _ h
      subst hy
      obtain ⟨u, h1, h2, h3⟩ := geo_face y z'
      have i1 := hI.g _ h
      simp only at i1
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (hcount' (s (π (ν u)))).1
      rw [Finset.mem_filter, mem_Xw] at hv
      have nx : ∀ q, cax q ≠ y → cax (ltw 2 y z' q) ≠ y := fun q hq h' =>
        hq ((cax_ltw_same _ _ _ _).1 h')
      have n0 : ∀ q, cax q ≠ y → v ≠ q := fun q hq h' => hq (h' ▸ hv.1.2)
      refine (bal s hs ν hν).five (v :: _) (List.nodup_cons.2 ⟨?_, h3⟩) (by simp) true
        (s (π (ν u))) ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨n0 _ h2, n0 _ (nx _ h2), n0 _ (nx _ (nx _ h2)), n0 _ (nx _ (nx _ (nx _ h2)))⟩
      · simp [ori_ltw, h1, i1, hv.1.1, hv.2]
    · obtain ⟨u, h1, h2, h3⟩ := geo_t x z y z' hy
      have i1 := hI.s1 _ hx
      have i2 := hI.f _ h
      simp only at i1 i2
      have := count_ge (s := fun q => s (π (ν q))) (Xw x) _ h3 (s (π (ν u))) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          mem_Xw, ori_ltw_sq, cax_ltw_sq, h1, h2, i1, i2, and_self])
      have h4 := (hcount' (s (π (ν u)))).2
      simp only [List.length_cons, List.length_nil] at this
      omega
  · simp only [not_or, not_exists, not_and, not_not] at hA
    obtain ⟨hO, hG, hF⟩ := hA
    obtain ⟨s, hs, w, V, hV3, hV, hV'⟩ := state_two π hπ
    refine ⟨s, hs, fun ν hν hI => ?_⟩
    have po := closure_pres ori _ (gens_ori S O F G) ν hν
    have pc : ∀ q, cax (ν q) = cax q := by
      refine closure_pres cax _ ?_ ν hν
      rintro μ (⟨t, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩) q
      · exact cax_ltw_one _ _ _
      · exact absurd h (hO t)
      · exact cax_ltw_sq _ _ _ _
      · exact absurd h (hG t)
      · exact cax_ltw_sq _ _ _ _
    have pX : ∀ q, ori q = true → cax q = w → ν q ∈ Xw w := fun q h1 h2 => by
      rw [mem_Xw, po, pc]; exact ⟨h1, h2⟩
    -- two disjoint pairs of equal colours are impossible
    have two : ∀ a b c d : LocCell, [a, b, c, d].Nodup → ori a = true → ori b = true →
        ori c = true → ori d = true → cax a = w → cax b = w → cax c = w → cax d = w →
        s (π (ν a)) = s (π (ν b)) → s (π (ν c)) = s (π (ν d)) → False := by
      intro a b c d hn a1 b1 c1 d1 a2 b2 c2 d2 e1 e2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hn
      obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hn
      have v1 := hV _ (pX a a1 a2) _ (pX b b1 b2) (fun h => n1 (ν.injective h)) e1
      have v2 := hV _ (pX c c1 c2) _ (pX d d1 d2) (fun h => n6 (ν.injective h)) e2
      have hl : [ν a, ν b, ν c, ν d].Nodup := by
        simp [n1, n2, n3, n4, n5, n6]
      have : [ν a, ν b, ν c, ν d].toFinset ⊆ V := by
        intro q hq
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        exacts [v1.1, v1.2, v2.1, v2.2]
      have := Finset.card_le_card this
      rw [List.toFinset_card_of_nodup hl, hV3] at this
      simp at this
    by_cases hw : w = x
    · subst hw
      obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := geo_dx w z
      have i1 := hI.s1 _ hx
      exact two _ _ _ _ h5 h1 (by rw [ori_ltw_sq, h1]) h2 (by rw [ori_ltw_sq, h2]) h3
        (by rw [cax_ltw_sq, h3]) h4 (by rw [cax_ltw_sq, h4]) (i1 u).symm (i1 v).symm
    · by_cases hF' : ∃ t, F t
      · obtain ⟨⟨y, z'⟩, h⟩ := hF'
        have hy : y = x := hF _ h
        subst hy
        obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := geo_dw y z w z' hw
        have i1 := hI.s0 _ hx
        have i2 := hI.f _ h
        exact two _ _ _ _ h5 h1 (by rw [ori_ltw_sq, h1]) h2 (by rw [ori_ltw_sq, h2]) h3
          (by rw [cax_ltw_sq, h3]) h4 (by rw [cax_ltw_sq, h4]) (i1 u).symm (i2 v).symm
      · have pp : ∀ q, ν (phi q) = phi (ν q) := by
          have sq : ∀ (k i : Fin 3) (b : Bool), k ≠ 2 → ∀ q,
              (ltw k i b ^ 2) (phi q) = phi ((ltw k i b ^ 2) q) := by
            intro k i b hk q
            simp only [pow_two, Equiv.Perm.mul_apply, phi_ltw _ _ _ _ hk]
          clear pX two po pc hI
          induction hν using Subgroup.closure_induction with
          | mem μ hμ =>
            rcases hμ with ⟨t, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, h, rfl⟩
            · intro q; exact (phi_ltw _ _ _ _ (by decide)).symm
            · exact absurd h (hO t)
            · exact sq _ _ _ (by decide)
            · exact absurd h (hG t)
            · exact absurd ⟨t, h⟩ hF'
          | one => intro q; rfl
          | mul a b _ _ ha hb => intro q; rw [Equiv.Perm.mul_apply, hb, ha]; rfl
          | inv a _ ha =>
            intro q
            rw [Equiv.Perm.inv_eq_iff_eq, ha, perm_inv_self]
        obtain ⟨u, h1, h2, h3⟩ := geo_p x z w hw
        have i1 := hI.s0 _ hx
        have v1 := hV _ (pX u h1 h2) _ (pX ((ltw 0 x z ^ 2) u) (by rw [ori_ltw_sq, h1])
          (by rw [cax_ltw_sq, h2])) (fun h => h3 (ν.injective h)) (i1 u).symm
        refine h3 (ν.injective (hV' _ v1.1 _ v1.2 ?_))
        have e1 : phi ((ltw 0 x z ^ 2) u) = (ltw 0 x z ^ 2) (phi u) := by
          simp only [pow_two, Equiv.Perm.mul_apply, phi_ltw _ _ _ _ (show (0 : Fin 3) ≠ 2 by decide)]
        rw [← pp, ← pp, e1]
        exact (i1 (phi u)).symm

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
      ext x
      by_cases x1 : x = p
      · subst x1; simp [Equiv.swap_apply_of_ne_of_ne a2.symm h01, Equiv.swap_apply_of_ne_of_ne h01 a2.symm]
      · by_cases x2 : x = q
        · subst x2; simp [Equiv.swap_apply_of_ne_of_ne h01.symm a4.symm]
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
        ext x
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
          ext x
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
    ext x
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
