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

def ori (q : LocCell) : Bool :=
  (decide (q.1.2.1.1 = q.1.1.1 + 1)) ^^ (q.1.1.2 ^^ (q.1.2.1.2 ^^ q.1.2.2.2))
example : ∃ u : LocCell, ori u = true := by decide +kernel
example : ∃ u : LocCell, [u, ltw 1 0 true u].Nodup := by decide +kernel
example : ∀ x : Fin 3,∃ u : LocCell, [u, ltw 1 x true u].Nodup := by decide +kernel
set_option synthInstance.maxSize 1000 in
example : ∀ x : Fin 3,∃ u : LocCell, ori u = true ∧ [u, ltw 1 x true u].Nodup := by decide +kernel
#synth ∀ p : LocCell → Prop, ∀ [DecidablePred p], Decidable (∃ x, p x)
end Swarm
