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

end Swarm
