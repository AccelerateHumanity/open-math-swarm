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

/-! ### The lower bound -/

section Lower

variable {L : Type}

theorem ltw_four (k i : Fin 3) (s : Bool) : ltw k i s ^ 4 = 1 := by
  revert k i s; decide +kernel

/-- `blk σ f i t` is the configuration `t` steps into the `i`-th block of length `ω`. -/
noncomputable def blk (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i t : ℕ) : Config L :=
  run σ f (ω * (i : Ordinal) + t)

/-- The twist at time `t` of block `i`. -/
noncomputable def btw (σ : Ordinal.{0} → BasicTwist L) (i t : ℕ) : BasicTwist L :=
  σ (ω * (i : Ordinal) + t)

theorem blk_succ (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i t : ℕ) :
    blk σ f i (t + 1) = (btw σ i t).act (blk σ f i t) := by
  unfold blk btw
  rw [← run_succ]
  push_cast
  rw [add_assoc]

theorem blk_limit (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (c : Cell L)
    (γ : Color) : blk σ f (i + 1) 0 c = some γ ↔ ∃ T, ∀ t, T ≤ t → blk σ f i t c = some γ := by
  unfold blk
  rw [← run_block]
  simp

/-- Accumulated inverse motion on the clusters of `a, c` during `t` steps of block `i`. -/
noncomputable def acc (tw : ℕ → BasicTwist L) (a c : L) : ℕ → Equiv.Perm LocCell
  | 0 => 1
  | t + 1 => acc tw a c t * (loc a c (tw t))⁻¹

theorem res_acc (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (a c : L) (hac : a ≠ c)
    (t : ℕ) : res a c (blk σ f i t) = res a c (blk σ f i 0) ∘ acc (btw σ i) a c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [blk_succ, res_act a c hac, ih]
    rfl

theorem acc_ori (tw : ℕ → BasicTwist L) (a c : L) (t : ℕ) (q : LocCell) :
    ori (acc tw a c t q) = ori q := by
  have h1 : ∀ i X q, ori (locQ a c i X q) = ori q := by
    intro i X q
    unfold locQ
    split
    · rfl
    · exact ori_ltw _ _ _ _
  have h2 : ∀ b q, ori (loc a c b q) = ori q := by
    intro b q
    unfold loc
    generalize b.pow.val + 1 = n
    induction n generalizing q with
    | zero => rfl
    | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, h1]
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [acc, Equiv.Perm.mul_apply, ih, ← h2 (tw t), perm_inv_self]

/-- The local configuration stabilises before a legal limit. -/
theorem stab (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (a c : L)
    (h : ∀ q, res a c (blk σ f (i + 1) 0) q ≠ none) :
    ∃ T, ∀ t, T ≤ t → res a c (blk σ f i t) = res a c (blk σ f (i + 1) 0) := by
  have h1 : ∀ q, ∃ T, ∀ t, T ≤ t → res a c (blk σ f i t) q = res a c (blk σ f (i + 1) 0) q := by
    intro q
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (h q)
    obtain ⟨T, hT⟩ := (blk_limit σ f i _ γ).1 hγ
    exact ⟨T, fun t ht => (hT t ht).trans hγ.symm⟩
  choose T hT using h1
  exact ⟨Finset.univ.sup T, fun t ht => funext fun q =>
    hT q t ((Finset.le_sup (Finset.mem_univ q)).trans ht)⟩

theorem legal_back (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (a c : L) (hac : a ≠ c) (n : ℕ)
    (h : ∀ q, res a c (blk σ f n 0) q ≠ none) (i : ℕ) (hi : i ≤ n) :
    ∀ q, res a c (blk σ f i 0) q ≠ none := by
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ i _ ih =>
    obtain ⟨T, hT⟩ := stab σ f i a c ih
    intro q hq
    have h1 := hT T le_rfl
    rw [res_acc σ f i a c hac] at h1
    refine ih ((acc (btw σ i) a c T)⁻¹ q) ?_
    rw [← h1, Function.comp, perm_inv_self, hq]

/-- The layer `X` on axis `x` is twisted at time `t`. -/
def Hits (b : BasicTwist L) (x : Fin 3) (X : Coord L) : Prop := b.axis = x ∧ b.layer = X

/-- Twisted infinitely often. -/
def Unl (tw : ℕ → BasicTwist L) (x : Fin 3) (X : Coord L) : Prop :=
  {t | Hits (tw t) x X}.Infinite

/-- Twisted infinitely often by odd multiples of a quarter-turn. -/
def UnlO (tw : ℕ → BasicTwist L) (x : Fin 3) (X : Coord L) : Prop :=
  {t | Hits (tw t) x X ∧ (tw t).pow ≠ 1}.Infinite

theorem UnlO.unl {tw : ℕ → BasicTwist L} {x : Fin 3} {X : Coord L} (h : UnlO tw x X) :
    Unl tw x X := by
  unfold Unl; unfold UnlO at h; exact Set.Infinite.mono (fun _ ht => And.left ht) h

theorem inv_pow {β : Type} (e : LocCell → β) (μ : Equiv.Perm LocCell) (h : ∀ q, e (μ q) = e q)
    (n : ℕ) : ∀ q, e ((μ ^ n) q) = e q := by
  induction n with
  | zero => intro q; rfl
  | succ n ih => intro q; rw [pow_succ, Equiv.Perm.mul_apply, ih, h]

theorem limit_inv (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (a c : L) (hac : a ≠ c)
    (h : ∀ q, res a c (blk σ f (i + 1) 0) q ≠ none) (x : Fin 3) (X : Coord L) (k : Fin 3)
    (s : Bool) (hX : kindOf a c X = some (k, s)) :
    (Unl (btw σ i) x X → ∀ q, res a c (blk σ f (i + 1) 0) ((ltw k x s ^ 2) q) =
      res a c (blk σ f (i + 1) 0) q) ∧
    (UnlO (btw σ i) x X → ∀ q, res a c (blk σ f (i + 1) 0) (ltw k x s q) =
      res a c (blk σ f (i + 1) 0) q) := by
  obtain ⟨T, hT⟩ := stab σ f i a c h
  generalize hE : res a c (blk σ f (i + 1) 0) = E at *
  have key : ∀ t, T ≤ t → Hits (btw σ i t) x X → ∀ q,
      E ((ltw k x s ^ ((btw σ i t).pow.val + 1)) q) = E q := by
    rintro t ht ⟨h1, h2⟩ q
    have h3 := hT (t + 1) (by omega)
    rw [blk_succ, res_act a c hac, hT t ht] at h3
    have h4 : loc a c (btw σ i t) = ltw k x s ^ ((btw σ i t).pow.val + 1) := by
      unfold loc locQ; rw [h1, h2, hX]
    rw [← h4]
    have := congrFun h3 (loc a c (btw σ i t) q)
    simpa using this.symm
  have p6 : ltw k x s ^ 6 = ltw k x s ^ 2 := by
    rw [show 6 = 4 + 2 from rfl, pow_add, ltw_four, one_mul]
  have p9 : ltw k x s ^ 9 = ltw k x s := by
    rw [show 9 = 4 + 4 + 1 from rfl, pow_add, pow_add, ltw_four, one_mul, one_mul, pow_one]
  constructor
  · intro hU q
    obtain ⟨t, ht, ht'⟩ := hU.exists_gt T
    have h1 := key t ht'.le ht
    generalize (btw σ i t).pow = p at h1
    fin_cases p
    · exact inv_pow E (ltw k x s) (by simpa using h1) 2 q
    · simpa using h1 q
    · have := inv_pow E _ h1 2 q
      rw [← pow_mul] at this
      rw [← p6]; exact this
  · intro hU q
    obtain ⟨t, ⟨ht, hp⟩, ht'⟩ := hU.exists_gt T
    have h1 := key t ht'.le ht
    generalize (btw σ i t).pow = p at h1 hp
    fin_cases p
    · simpa using h1 q
    · exact absurd rfl hp
    · have := inv_pow E _ h1 3 q
      rw [← pow_mul] at this
      have h9 : ltw k x s ^ 9 = ltw k x s := p9
      nth_rewrite 1 [← h9]; exact this

/-- The late part of the accumulated motion. -/
theorem acc_tail (tw : ℕ → BasicTwist L) (a c : L) (T : ℕ) (H : Subgroup (Equiv.Perm LocCell))
    (h : ∀ t, T ≤ t → loc a c (tw t) ∈ H) (t : ℕ) (ht : T ≤ t) :
    ∃ ν ∈ H, acc tw a c t = acc tw a c T * ν := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨1, H.one_mem, by simp⟩
  | succ t ht ih =>
    obtain ⟨ν, h1, h2⟩ := ih
    exact ⟨ν * (loc a c (tw t))⁻¹, H.mul_mem h1 (H.inv_mem (h t ht)), by rw [acc, h2, mul_assoc]⟩

theorem kindOf_congr (a c c' : L) (X : Coord L) (h : ∀ s, X ≠ .lay s c) (h' : ∀ s, X ≠ .lay s c') :
    kindOf a c X = kindOf a c' X := by
  cases X with
  | inf s => rfl
  | mid => rfl
  | lay s l =>
    have h1 : l ≠ c := fun h1 => h s (by rw [h1])
    have h2 : l ≠ c' := fun h1 => h' s (by rw [h1])
    simp [kindOf, h1, h2]

theorem kindOf_congr' (a a' c : L) (X : Coord L) (h : ∀ s, X ≠ .lay s a)
    (h' : ∀ s, X ≠ .lay s a') : kindOf a c X = kindOf a' c X := by
  cases X with
  | inf s => rfl
  | mid => rfl
  | lay s l =>
    have h1 : l ≠ a := fun h1 => h s (by rw [h1])
    have h2 : l ≠ a' := fun h1 => h' s (by rw [h1])
    simp [kindOf, h1, h2]

/-- Before the row `c` is touched, the motion on the clusters of `a, c` does not depend on `c`. -/
theorem acc_early (tw : ℕ → BasicTwist L) (a c c' : L) (T : ℕ)
    (h : ∀ t < T, ∀ s, (tw t).layer ≠ .lay s c) (h' : ∀ t < T, ∀ s, (tw t).layer ≠ .lay s c') :
    acc tw a c T = acc tw a c' T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [acc, acc, ih (fun t ht => h t (by omega)) (fun t ht => h' t (by omega))]
    unfold loc locQ
    rw [kindOf_congr a c c' _ (h T (by omega)) (h' T (by omega))]

/-- Rows not twisted late move in parallel. -/
theorem acc_parallel (tw : ℕ → BasicTwist L) (a a' c : L) (T t : ℕ) (ht : T ≤ t)
    (h : ∀ t, T ≤ t → ∀ s, (tw t).layer ≠ .lay s a)
    (h' : ∀ t, T ≤ t → ∀ s, (tw t).layer ≠ .lay s a') :
    (acc tw a c T)⁻¹ * acc tw a c t = (acc tw a' c T)⁻¹ * acc tw a' c t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [acc, acc, ← mul_assoc, ← mul_assoc, ih]
    unfold loc locQ
    rw [kindOf_congr' a a' c _ (h t ht) (h' t ht)]

theorem not_infinite_bound {P : ℕ → Prop} (h : ¬ {t | P t}.Infinite) : ∃ T, ∀ t, T ≤ t → ¬ P t := by
  rw [Set.not_infinite] at h
  obtain ⟨T, hT⟩ := h.bddAbove
  exact ⟨T + 1, fun t ht hP => absurd (hT hP) (by omega)⟩

/-- After some time only layers which are twisted infinitely often are twisted. -/
theorem late (tw : ℕ → BasicTwist L) (A : Finset (Coord L)) :
    ∃ T, ∀ t, T ≤ t → (tw t).layer ∈ A →
      Unl tw (tw t).axis (tw t).layer ∧
        ((tw t).pow ≠ 1 → UnlO tw (tw t).axis (tw t).layer) := by
  classical
  have h1 : ∀ p : Fin 3 × Coord L, ∃ T, ∀ t, T ≤ t → Hits (tw t) p.1 p.2 →
      Unl tw p.1 p.2 ∧ ((tw t).pow ≠ 1 → UnlO tw p.1 p.2) := by
    intro p
    by_cases h : Unl tw p.1 p.2
    · by_cases h' : UnlO tw p.1 p.2
      · exact ⟨0, fun t _ _ => ⟨h, fun _ => h'⟩⟩
      · obtain ⟨T, hT⟩ := not_infinite_bound h'
        exact ⟨T, fun t ht hh => ⟨h, fun hp => absurd ⟨hh, hp⟩ (hT t ht)⟩⟩
    · obtain ⟨T, hT⟩ := not_infinite_bound h
      exact ⟨T, fun t ht hh => absurd hh (hT t ht)⟩
  choose T hT using h1
  refine ⟨((Finset.univ : Finset (Fin 3)) ×ˢ A).sup T, fun t ht hA => ?_⟩
  exact hT ((tw t).axis, (tw t).layer) t
    ((Finset.le_sup (f := T) (Finset.mem_product.2 ⟨Finset.mem_univ _, hA⟩)).trans ht) ⟨rfl, rfl⟩

/-- Far rows are not touched before a given time. -/
theorem untouched (e : ℕ ≃ L) (tw : ℕ → BasicTwist L) (T : ℕ) :
    ∃ N, ∀ c, N < c → ∀ t < T, ∀ s, (tw t).layer ≠ .lay s (e c) := by
  have h1 : ∀ t, ∃ N, ∀ c, N < c → ∀ s, (tw t).layer ≠ .lay s (e c) := by
    intro t
    cases h : (tw t).layer with
    | inf s => exact ⟨0, fun c _ s' h => by cases h⟩
    | mid => exact ⟨0, fun c _ s' h => by cases h⟩
    | lay s l =>
      refine ⟨e.symm l, fun c hc s' h => ?_⟩
      simp only [Coord.lay.injEq] at h
      rw [h.2] at hc
      simp at hc
  choose N hN using h1
  exact ⟨(Finset.range T).sup N, fun c hc t ht =>
    hN t c ((Finset.le_sup (f := N) (Finset.mem_range.2 ht)).trans_lt hc)⟩

/-- The type of good local colourings. -/
abbrev GoodSt : Type := {s : LocCell → Color // Good s}

/-- Every finite pattern of good colourings occurs in infinitely many columns. -/
def Rich (P : ℕ → ℕ → GoodSt) : Prop :=
  ∀ (K : Finset ℕ) (u : ℕ → GoodSt) (N : ℕ), ∃ c, N < c ∧ (∀ a ∈ K, a < c) ∧ ∀ a ∈ K, P a c = u a

/-- Indivisibility: one class of a finite partition of the rows is again rich. -/
theorem Rich.partition {P : ℕ → ℕ → GoodSt} (hP : Rich P) {κ : Type} [Finite κ] (χ : ℕ → κ) :
    ∃ k, ∀ (K : Finset ℕ), (∀ a ∈ K, χ a = k) → ∀ (u : ℕ → GoodSt) (N : ℕ),
      ∃ c, N < c ∧ χ c = k ∧ (∀ a ∈ K, a < c) ∧ ∀ a ∈ K, P a c = u a := by
  classical
  by_contra hcon
  push Not at hcon
  choose K hK u N hN using hcon
  have := Fintype.ofFinite κ
  obtain ⟨c, h1, h2, h3⟩ := hP (Finset.univ.biUnion K) (fun a => u (χ a) a) (Finset.univ.sup N)
  obtain ⟨a, ha, h4⟩ := hN (χ c) c ((Finset.le_sup (Finset.mem_univ _)).trans_lt h1) rfl
    (fun a ha => h2 a (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ha⟩))
  apply h4
  rw [h3 a (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ha⟩), hK _ a ha]

/-- Another good colouring. -/
def solQ' (q : LocCell) : Color := ((solQ q).1, !(solQ q).2)

theorem solQ'_good : Good solQ' := by
  constructor
  · unfold Balanced; decide +kernel
  · decide +kernel

theorem solQ_good : Good solQ := ⟨solQ_balanced, solQ_Rsq⟩

/-- In the part of the run where the rows of the class `k` are only twisted finitely often in every
block, they move in parallel. -/
theorem parallel (e : ℕ ≃ L) (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (n : ℕ)
    (hleg : ∀ a c, a ≠ c → ∀ i ≤ n, ∀ q, res (e a) (e c) (blk σ f i 0) q ≠ none)
    (C : ℕ → Prop) (i : ℕ) (hin : i ≤ n)
    (hC : ∀ i' < i, ∀ a, C a → ∀ x s, ¬ Unl (btw σ i') x (.lay s (e a))) :
    ∃ E : Type, Finite E ∧ ∀ K : Finset ℕ, (∀ a ∈ K, C a) →
      ∃ (N : ℕ) (ρ : ℕ → E → Equiv.Perm LocCell), (∀ a η q, ori (ρ a η q) = ori q) ∧
        ∀ c, N < c → (∀ a ∈ K, a < c) → ∃ η, ∀ a ∈ K,
          res (e a) (e c) (blk σ f i 0) = res (e a) (e c) (blk σ f 0 0) ∘ ρ a η := by
  classical
  induction i with
  | zero =>
    exact ⟨Unit, inferInstance, fun K _ => ⟨0, fun _ _ => 1, fun _ _ _ => rfl,
      fun c _ _ => ⟨(), fun a _ => rfl⟩⟩⟩
  | succ i ih =>
    obtain ⟨E, hE, hK⟩ := ih (by omega) (fun i' hi' => hC i' (by omega))
    refine ⟨E × {h : Equiv.Perm LocCell // ∀ q, ori (h q) = ori q}, inferInstance, fun K hKC => ?_⟩
    obtain ⟨N, ρ, hρ, hN⟩ := hK K hKC
    obtain ⟨T, hT⟩ := late (btw σ i) (K.biUnion fun a => {.lay true (e a), .lay false (e a)})
    have hT' : ∀ a ∈ K, ∀ t, T ≤ t → ∀ s, (btw σ i t).layer ≠ .lay s (e a) := by
      intro a ha t ht s hs
      have h1 := hT t ht (by
        rw [hs]
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨a, ha, by cases s <;> simp⟩)
      rw [hs] at h1
      exact hC i (by omega) a (hKC a ha) _ _ h1.1
    obtain ⟨N', hN'⟩ := untouched e (btw σ i) T
    let c₀ := N' + 1
    refine ⟨max N N', fun a η => ρ a η.1 * (acc (btw σ i) (e a) (e c₀) T * η.2.1), ?_, ?_⟩
    · intro a η q
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hρ, acc_ori, η.2.2]
    · intro c hc hac
      obtain ⟨η, hη⟩ := hN c ((le_max_left _ _).trans_lt hc) hac
      have st : ∀ a, ∃ t₀, a ∈ K → ∀ t, t₀ ≤ t → res (e a) (e c) (blk σ f i t)
          = res (e a) (e c) (blk σ f (i + 1) 0) := by
        intro a
        by_cases ha : a ∈ K
        · obtain ⟨t₀, h⟩ := stab σ f i (e a) (e c) (hleg a c (hac a ha).ne (i + 1) hin)
          exact ⟨t₀, fun _ => h⟩
        · exact ⟨0, fun h => absurd h ha⟩
      choose t₀ ht₀ using st
      let t₁ := max T (K.sup t₀)
      have hpar : ∃ h : {h : Equiv.Perm LocCell // ∀ q, ori (h q) = ori q}, ∀ a ∈ K,
          acc (btw σ i) (e a) (e c) t₁ = acc (btw σ i) (e a) (e c) T * h.1 := by
        rcases K.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
        · exact ⟨⟨1, fun _ => rfl⟩, by simp⟩
        · refine ⟨⟨(acc (btw σ i) (e a₀) (e c) T)⁻¹ * acc (btw σ i) (e a₀) (e c) t₁, ?_⟩, ?_⟩
          · intro q
            rw [Equiv.Perm.mul_apply]
            conv_rhs => rw [← acc_ori (btw σ i) (e a₀) (e c) t₁ q]
            conv_rhs => rw [← perm_inv_self (acc (btw σ i) (e a₀) (e c) T)
              (acc (btw σ i) (e a₀) (e c) t₁ q)]
            rw [acc_ori]
          · intro a ha
            show acc (btw σ i) (e a) (e c) t₁ = acc (btw σ i) (e a) (e c) T *
              ((acc (btw σ i) (e a₀) (e c) T)⁻¹ * acc (btw σ i) (e a₀) (e c) t₁)
            rw [← acc_parallel (btw σ i) (e a) (e a₀) (e c) T t₁ (le_max_left _ _) (hT' a ha)
              (hT' a₀ ha₀)]
            simp
      obtain ⟨h, hh⟩ := hpar
      refine ⟨(η, h), fun a ha => ?_⟩
      have hne : e a ≠ e c := fun h => (hac a ha).ne (e.injective h)
      rw [← ht₀ a ha t₁ ((Finset.le_sup (f := t₀) ha).trans (le_max_right _ _)),
        res_acc σ f i _ _ hne, hη a ha, hh a ha,
        acc_early (btw σ i) (e a) (e c) (e c₀) T (hN' c ((le_max_right _ _).trans_lt hc))
          (hN' c₀ (Nat.lt_succ_self _))]
      rfl

/-- A rich configuration cannot be solved at a stage `ω * n`. -/
theorem no_short (e : ℕ ≃ L) (σ : Ordinal.{0} → BasicTwist L) (f : Config L)
    (P : ℕ → ℕ → GoodSt) (hP : Rich P)
    (hf : ∀ a c, a < c → res (e a) (e c) f = fun q => some ((P a c).1 q)) (n : ℕ)
    (hsol : run σ f (ω * (n : Ordinal)) = solved L) : False := by
  classical
  have hn : blk σ f n 0 = solved L := by unfold blk; simpa using hsol
  have h0 : blk σ f 0 0 = f := by unfold blk; simp [run_zero]
  have hleg : ∀ a c, a ≠ c → ∀ i ≤ n, ∀ q, res (e a) (e c) (blk σ f i 0) q ≠ none := by
    intro a c hac i hi
    refine legal_back σ f _ _ (fun h => hac (e.injective h)) n ?_ i hi
    intro q
    rw [hn, res_solved]
    simp
  -- types of rows
  let χ : ℕ → (Fin n → Color → Prop × Prop) := fun a i t =>
    (Unl (btw σ i) t.1 (.lay t.2 (e a)), UnlO (btw σ i) t.1 (.lay t.2 (e a)))
  obtain ⟨k, hk⟩ := hP.partition χ
  have hinf : ∀ m : ℕ, ∃ K : Finset ℕ, (∀ a ∈ K, χ a = k) ∧ K.card = m := by
    intro m
    have : {a | χ a = k}.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro N
      obtain ⟨c, h1, h2, -⟩ := hk ∅ (by simp) (fun _ => ⟨solQ, solQ_good⟩) N
      exact ⟨c, h2, h1⟩
    obtain ⟨K, h1, h2⟩ := this.exists_subset_card_eq m
    exact ⟨K, fun a ha => h1 ha, h2⟩
  -- the diagonal argument
  have diag : ∀ (E : Type) [Finite E] (K : Finset ℕ), (∀ a ∈ K, χ a = k) → K.card = Nat.card E →
      ∀ (N : ℕ) (R : ℕ → ℕ → E → Prop), (∀ c, N < c → (∀ a ∈ K, a < c) → ∃ η, ∀ a ∈ K, R c a η) →
      ∃ a ∈ K, ∃ η, ∀ s : GoodSt, ∃ c, a < c ∧ N < c ∧ χ c = k ∧ P a c = s ∧ R c a η := by
    intro E _ K hK hcard N R hR
    by_contra hcon
    push Not at hcon
    have := Fintype.ofFinite E
    have hc : Fintype.card K = Fintype.card E := by simp [hcard]
    let κ := Fintype.equivOfCardEq hc
    have h1 : ∀ a : K, ∃ s : GoodSt, ∀ c, a.1 < c → N < c → χ c = k → P a c = s → ¬ R c a (κ a) :=
      fun a => hcon a.1 a.2 (κ a)
    choose u hu using h1
    obtain ⟨c, c1, c2, c3, c4⟩ := hk K hK
      (fun a => if h : a ∈ K then u ⟨a, h⟩ else ⟨solQ, solQ_good⟩) N
    obtain ⟨η, hη⟩ := hR c c1 c3
    have h2 := (κ.symm η).2
    refine hu (κ.symm η) c (c3 _ h2) c1 c2 ?_ ?_
    · rw [c4 _ h2]; simp
    · rw [Equiv.apply_symm_apply]; exact hη _ h2
  have hSk : ∀ a, χ a = k → ∀ (i : ℕ) (hi : i < n) (x : Fin 3) (s : Bool),
      (Unl (btw σ i) x (.lay s (e a)) ↔ (k ⟨i, hi⟩ (x, s)).1) ∧
      (UnlO (btw σ i) x (.lay s (e a)) ↔ (k ⟨i, hi⟩ (x, s)).2) := by
    rintro a rfl i hi x s
    exact ⟨Iff.rfl, Iff.rfl⟩
  by_cases hall : ∃ i, ∃ hi : i < n, ∃ t, (k ⟨i, hi⟩ t).1
  · -- first block in which the rows of the class are twisted infinitely often
    let j := Nat.find hall
    obtain ⟨hj, t₀, ht₀⟩ : ∃ hi : j < n, ∃ t, (k ⟨j, hi⟩ t).1 := Nat.find_spec hall
    have hmin : ∀ i < j, ∀ hi : i < n, ∀ t, ¬ (k ⟨i, hi⟩ t).1 := by
      intro i hi hi' t ht
      exact Nat.find_min hall hi ⟨hi', t, ht⟩
    obtain ⟨E, hE, hpar⟩ := parallel e σ f n hleg (fun a => χ a = k) j hj.le (by
      intro i hi a ha x s hu
      exact hmin i hi (by omega) (x, s) (((hSk a ha i (by omega) x s).1).1 hu))
    obtain ⟨K, hK, hKc⟩ := hinf (Nat.card E)
    obtain ⟨N, ρ, hρ, hN⟩ := hpar K hK
    obtain ⟨T, hT⟩ := late (btw σ j) ((K.biUnion fun a => {.lay true (e a), .lay false (e a)}) ∪
      {.inf true, .inf false})
    obtain ⟨N', hN'⟩ := untouched e (btw σ j) T
    let c₀ := N' + 1
    obtain ⟨a, ha, η, hη⟩ := diag E K hK hKc (max N N')
      (fun c a η => res (e a) (e c) (blk σ f j 0) = res (e a) (e c) (blk σ f 0 0) ∘ ρ a η)
      (fun c hc h => hN c ((le_max_left _ _).trans_lt hc) h)
    let S : Color → Prop := fun t => (k ⟨j, hj⟩ t).1
    let O : Color → Prop := fun t => (k ⟨j, hj⟩ t).2
    let F : Color → Prop := fun t => Unl (btw σ j) t.1 (.inf t.2)
    let G : Color → Prop := fun t => UnlO (btw σ j) t.1 (.inf t.2)
    have hak := hSk a (hK a ha) j hj
    obtain ⟨s, hs, hno⟩ := obstruct S O F G t₀ ht₀
      (fun t ht => ((hak t.1 t.2).1).1 (((hak t.1 t.2).2).2 ht).unl)
      (ρ a η * acc (btw σ j) (e a) (e c₀) T)
      (fun q => by rw [Equiv.Perm.mul_apply, hρ, acc_ori])
    obtain ⟨c, hac, hcN, hck, hPs, hres⟩ := hη ⟨s, hs⟩
    have hne : e a ≠ e c := fun h => hac.ne (e.injective h)
    have hck' := hSk c hck j hj
    have hl := hleg a c hac.ne (j + 1) hj
    obtain ⟨t₁, ht₁⟩ := stab σ f j (e a) (e c) hl
    have kinda : ∀ s, kindOf (e a) (e c) (.lay s (e a)) = some (0, s) := by simp [kindOf]
    have kindc : ∀ s, kindOf (e a) (e c) (.lay s (e c)) = some (1, s) := by
      simp [kindOf, hac.ne']
    have kindi : ∀ s, kindOf (e a) (e c) (.inf s) = some (2, s) := by simp [kindOf]
    have hmem : ∀ t, T ≤ t →
        loc (e a) (e c) (btw σ j t) ∈ Subgroup.closure (gens S O F G) := by
      intro t ht
      have pw : ∀ (kk x : Fin 3) (s : Bool) (p : Fin 3),
          (p ≠ 1 → ltw kk x s ∈ Subgroup.closure (gens S O F G)) →
          ltw kk x s ^ 2 ∈ Subgroup.closure (gens S O F G) →
          ltw kk x s ^ (p.val + 1) ∈ Subgroup.closure (gens S O F G) := by
        intro kk x s p h1 h2
        by_cases hp : p = 1
        · subst hp; exact h2
        · exact Subgroup.pow_mem _ (h1 hp) _
      cases hX : (btw σ j t).layer with
      | mid =>
        have : loc (e a) (e c) (btw σ j t) = 1 := by
          unfold loc locQ; rw [hX]; simp [kindOf]
        rw [this]; exact Subgroup.one_mem _
      | inf b =>
        have hh := hT t ht (by rw [hX]; cases b <;> simp)
        rw [hX] at hh
        have : loc (e a) (e c) (btw σ j t)
            = ltw 2 (btw σ j t).axis b ^ ((btw σ j t).pow.val + 1) := by
          unfold loc locQ; rw [hX, kindi]
        rw [this]
        refine pw _ _ _ _ (fun hp => Subgroup.subset_closure ?_) (Subgroup.subset_closure ?_)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨((btw σ j t).axis, b), hh.2 hp, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨((btw σ j t).axis, b), hh.1, rfl⟩)))
      | lay b l =>
        by_cases hla : l = e a
        · subst hla
          have hh := hT t ht (by
            rw [hX]
            refine Finset.mem_union_left _ ?_
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨a, ha, by cases b <;> simp⟩)
          rw [hX] at hh
          have : loc (e a) (e c) (btw σ j t)
              = ltw 0 (btw σ j t).axis b ^ ((btw σ j t).pow.val + 1) := by
            unfold loc locQ; rw [hX, kinda]
          rw [this]
          refine pw _ _ _ _ (fun hp => Subgroup.subset_closure ?_) (Subgroup.subset_closure ?_)
          · exact Or.inr (Or.inl ⟨((btw σ j t).axis, b), ((hak _ _).2).1 (hh.2 hp), rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨((btw σ j t).axis, b), ((hak _ _).1).1 hh.1, rfl⟩))
        · by_cases hlc : l = e c
          · subst hlc
            have : loc (e a) (e c) (btw σ j t)
                = ltw 1 (btw σ j t).axis b ^ ((btw σ j t).pow.val + 1) := by
              unfold loc locQ; rw [hX, kindc]
            rw [this]
            exact Subgroup.pow_mem _ (Subgroup.subset_closure
              (Or.inl ⟨((btw σ j t).axis, b), rfl⟩)) _
          · have : loc (e a) (e c) (btw σ j t) = 1 := by
              unfold loc locQ; rw [hX]; simp [kindOf, hla, hlc]
            rw [this]; exact Subgroup.one_mem _
    obtain ⟨ν, hν, hν'⟩ := acc_tail (btw σ j) (e a) (e c) T _ hmem (max T t₁) (le_max_left _ _)
    have hfin : res (e a) (e c) (blk σ f (j + 1) 0) = fun q =>
        some (s ((ρ a η * acc (btw σ j) (e a) (e c₀) T) (ν q))) := by
      rw [← ht₁ (max T t₁) (le_max_right _ _), res_acc σ f j _ _ hne, hres, hν', h0, hf a c hac, hPs,
        acc_early (btw σ j) (e a) (e c) (e c₀) T (hN' c ((le_max_right _ _).trans_lt hcN))
          (hN' c₀ (Nat.lt_succ_self _))]
      rfl
    refine hno ν hν ?_
    have li := limit_inv σ f j (e a) (e c) hne hl
    rw [hfin] at li
    constructor
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 0 t.2 (kinda t.2)).1 (((hak t.1 t.2).1).2 ht) q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 1 t.2 (kindc t.2)).1 (((hck' t.1 t.2).1).2 ht) q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 0 t.2 (kinda t.2)).2 (((hak t.1 t.2).2).2 ht) q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 1 t.2 (kindc t.2)).2 (((hck' t.1 t.2).2).2 ht) q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 2 t.2 (kindi t.2)).1 ht q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 2 t.2 (kindi t.2)).2 ht q)
  · obtain ⟨E, hE, hpar⟩ := parallel e σ f n hleg (fun a => χ a = k) n le_rfl (by
      intro i hi a ha x s hu
      exact hall ⟨i, hi, (x, s), ((hSk a ha i hi x s).1).1 hu⟩)
    obtain ⟨K, hK, hKc⟩ := hinf (Nat.card E)
    obtain ⟨N, ρ, hρ, hN⟩ := hpar K hK
    obtain ⟨a, ha, η, hη⟩ := diag E K hK hKc N
      (fun c a η => res (e a) (e c) (blk σ f n 0) = res (e a) (e c) (blk σ f 0 0) ∘ ρ a η) hN
    have key : ∀ s : GoodSt, ∀ q, solQ q = s.1 (ρ a η q) := by
      intro s q
      obtain ⟨c, hac, _, _, hPs, hres⟩ := hη s
      rw [hn, res_solved, h0, hf a c hac, hPs] at hres
      exact Option.some.inj (congrFun hres q)
    have q₀ : LocCell := ⟨((0, true), (1, true), (2, true)), by decide⟩
    have k1 := key ⟨solQ, solQ_good⟩ q₀
    have k2 := key ⟨solQ', solQ'_good⟩ q₀
    rw [k1] at k2
    simp only [solQ'] at k2
    have := congrArg Prod.snd k2
    simp at this

/-- Continuing with twists of a face keeps the cube solved. -/
theorem solved_face (x : Fin 3) (s : Bool) (p : Fin 3) :
    (BasicTwist.mk x (.inf s) p : BasicTwist L).act (solved L) = solved L := by
  have h1 : ∀ c : Cell L, solved L (quarterTwist x (.inf s) c) = solved L c := by
    intro c
    by_cases h : c.1 x = .inf s
    · have h2 : (quarterTwist x (.inf s) c).1 = rotate x c.1 := by simp [quarterTwist, h]
      have hu := c.2
      obtain ⟨j, hj, hj'⟩ := hu
      have hx : x = j := hj' x (by show (c.1 x).IsInf; rw [h]; trivial)
      subst hx
      have hn : ∀ y, y ≠ x → ∀ b, c.1 y ≠ .inf b := fun y hy b hb =>
        hy (hj' y (by show (c.1 y).IsInf; rw [hb]; trivial))
      have f1 : ∀ v : Fin 3 → Coord L, v x = .inf s → (∀ y, y ≠ x → ∀ b, v y ≠ .inf b) →
          faceOf v = (x, s) := by
        intro v hv hv'
        unfold faceOf
        fin_cases x
        · simp only [Fin.zero_eta] at hv; simp [hv]
        · have := hv' 0 (by decide)
          simp only [Fin.mk_one] at hv
          rcases h0 : v 0 with b | _ | ⟨b, l⟩
          · exact absurd h0 (this b)
          · simp [hv]
          · simp [hv]
        · have a0 := hv' 0 (by decide)
          have a1 := hv' 1 (by decide)
          simp only [Fin.reduceFinMk] at hv
          rcases h0 : v 0 with b | _ | ⟨b, l⟩
          · exact absurd h0 (a0 b)
          all_goals
            rcases h1 : v 1 with b' | _ | ⟨b', l'⟩
            · exact absurd h1 (a1 b')
            · simp [hv]
            · simp [hv]
      simp only [solved, h2]
      rw [f1 c.1 h hn, f1 (rotate x c.1) (by rw [rotate_same, h])]
      intro y hy b hb
      have hu2 := rotate_isInf x c.1 c.2
      obtain ⟨z, hz, hz'⟩ := hu2
      have e1 := hz' y (by show (rotate x c.1 y).IsInf; rw [hb]; trivial)
      have e2 := hz' x (by show (rotate x c.1 x).IsInf; rw [rotate_same, h]; trivial)
      exact hy (e1.trans e2.symm)
    · have h2 : quarterTwist x (.inf s) c = c := by simp [quarterTwist, h]
      rw [h2]
  have h3 : ∀ (n : ℕ) (c : Cell L), solved L ((quarterTwist x (.inf s) ^ n) c) = solved L c := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [pow_succ, Equiv.Perm.mul_apply, ih, h1]
  funext c
  unfold BasicTwist.act BasicTwist.perm
  rw [← h3 (p.val + 1), Equiv.apply_symm_apply]

theorem lower_bound (e : ℕ ≃ L) (f : Config L) (P : ℕ → ℕ → GoodSt) (hP : Rich P)
    (hf : ∀ a c, a < c → res (e a) (e c) f = fun q => some ((P a c).1 q))
    (θ : Ordinal.{0}) (h : SolvableIn f θ) : ω ^ 2 ≤ θ := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨i, t, rfl⟩ := lt_omega_sq hlt
  let τ : Ordinal.{0} → BasicTwist L := fun η =>
    if η < ω * (i : Ordinal) + t then σ η else ⟨0, .inf true, 0⟩
  have h1 : ∀ η, ω * (i : Ordinal.{0}) + t ≤ η → run τ f η = solved L := by
    intro η
    induction η using Ordinal.limitRecOn with
    | zero =>
      intro h
      have h0 : ω * (i : Ordinal.{0}) + t = 0 := le_antisymm h zero_le
      rw [← hσ, h0, run_zero, run_zero]
    | add_one o ih =>
      intro h
      rcases h.eq_or_lt with h | h
      · rw [← h, ← hσ]
        exact run_congr _ _ _ _ fun η hη => by simp [τ, hη]
      · have ho : ω * (i : Ordinal.{0}) + t ≤ o := Order.lt_add_one_iff.1 h
        rw [run_succ, ih ho]
        have : τ o = ⟨0, .inf true, 0⟩ := by simp [τ, not_lt.2 ho]
        rw [this, solved_face]
    | limit o ho ih =>
      intro h
      rcases h.eq_or_lt with h | h
      · rw [← h, ← hσ]
        exact run_congr _ _ _ _ fun η hη => by simp [τ, hη]
      · funext c
        exact (run_limit τ f o ho c _).2 ⟨_, h, fun η hη hb => by rw [ih η hη hb]; rfl⟩
  exact no_short e τ f P hP hf (i + 1) (h1 _ (block_lt i t).le)

end Lower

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
