import Mathlib

namespace Swarm

/-- The layers of the odd edgeless cube `Q_L` along one axis: `center` is the layer `0`,
`slice true l` is `l ∈ L`, `slice false l` is its copy `-l ∈ -L`, and `face true`, `face false`
are `+∞` and `-∞`. -/
inductive Layer (L : Type) : Type
  | center : Layer L
  | slice : Bool → L → Layer L
  | face : Bool → Layer L
  deriving DecidableEq

/-- The reflection `a ↦ -a` of the layers (`-0 = 0`, `-(±∞) = ∓∞`). -/
def Layer.neg {L : Type} : Layer L → Layer L
  | .center => .center
  | .slice s l => .slice (!s) l
  | .face s => .face (!s)

/-- The layer is `+∞` or `-∞`. -/
def Layer.isFace {L : Type} : Layer L → Bool
  | .face _ => true
  | _ => false

/-- The three coordinate axes. -/
inductive Axis : Type
  | x | y | z
  deriving DecidableEq

/-- A point `(x, y, z)` of the ambient space, all coordinates being layers. -/
@[ext] structure Point (L : Type) : Type where
  /-- first coordinate -/
  x : Layer L
  /-- second coordinate -/
  y : Layer L
  /-- third coordinate -/
  z : Layer L
  deriving DecidableEq

/-- The coordinate of a point along an axis. -/
def Point.coord {L : Type} (p : Point L) : Axis → Layer L
  | .x => p.x
  | .y => p.y
  | .z => p.z

/-- The rotation of the ambient space by a quarter turn about an axis, right-hand rule. For example
it sends `(a, b, +∞)` to `(a, -∞, b)` for the `x`-axis. -/
def Point.rot {L : Type} : Axis → Point L → Point L
  | .x, p => ⟨p.x, p.z.neg, p.y⟩
  | .y, p => ⟨p.z, p.y, p.x.neg⟩
  | .z, p => ⟨p.y.neg, p.x, p.z⟩

/-- A point is a cell of the edgeless cube if exactly one of its coordinates is `±∞`. -/
def Point.IsCell {L : Type} (p : Point L) : Prop :=
  (p.x.isFace = true ∧ p.y.isFace = false ∧ p.z.isFace = false) ∨
  (p.x.isFace = false ∧ p.y.isFace = true ∧ p.z.isFace = false) ∨
  (p.x.isFace = false ∧ p.y.isFace = false ∧ p.z.isFace = true)

instance {L : Type} (p : Point L) : Decidable p.IsCell := by
  unfold Point.IsCell; infer_instance

/-- The cells of the odd edgeless cube `Q_L`. -/
abbrev Cell (L : Type) : Type := {p : Point L // p.IsCell}

theorem Layer.neg_neg {L : Type} (a : Layer L) : a.neg.neg = a := by
  cases a <;> simp [Layer.neg]

@[simp] theorem Layer.isFace_neg {L : Type} (a : Layer L) : a.neg.isFace = a.isFace := by
  cases a <;> rfl

theorem Point.isCell_rot {L : Type} (i : Axis) (p : Point L) (h : p.IsCell) :
    (p.rot i).IsCell := by
  cases i <;> simp only [Point.IsCell, Point.rot, Layer.isFace_neg] at * <;> tauto

@[simp] theorem Point.coord_rot {L : Type} (i : Axis) (p : Point L) :
    (p.rot i).coord i = p.coord i := by
  cases i <;> rfl

theorem Point.rot_four {L : Type} (i : Axis) (p : Point L) :
    (((p.rot i).rot i).rot i).rot i = p := by
  cases i <;> simp [Point.rot, Layer.neg_neg]

/-- The rotation of the cells by a quarter turn about an axis. -/
def Cell.rot {L : Type} (i : Axis) (c : Cell L) : Cell L := ⟨c.1.rot i, c.1.isCell_rot i c.2⟩

/-- The coordinate of a cell along an axis. -/
def Cell.coord {L : Type} (c : Cell L) (i : Axis) : Layer L := c.1.coord i

@[simp] theorem Cell.coord_rot {L : Type} (i : Axis) (c : Cell L) :
    (c.rot i).coord i = c.coord i := Point.coord_rot i c.1

theorem Cell.rot_four {L : Type} (i : Axis) (c : Cell L) :
    (((c.rot i).rot i).rot i).rot i = c := Subtype.ext (Point.rot_four i c.1)

open Classical in
/-- The permutation of the cells which rotates by a quarter turn about the axis `i` all the cells
whose `i`-coordinate lies in the set `Y` of layers and fixes all other cells. -/
noncomputable def turn {L : Type} (i : Axis) (Y : Set (Layer L)) : Equiv.Perm (Cell L) where
  toFun c := if c.coord i ∈ Y then c.rot i else c
  invFun c := if c.coord i ∈ Y then ((c.rot i).rot i).rot i else c
  left_inv c := by
    by_cases h : c.coord i ∈ Y <;> simp [h, Cell.rot_four]
  right_inv c := by
    by_cases h : c.coord i ∈ Y <;> simp [h, Cell.rot_four]

/-- The quarter-turn twist `T_{i,a}` of the single layer `a` about the axis `i`. -/
noncomputable def quarterTurn {L : Type} (i : Axis) (a : Layer L) : Equiv.Perm (Cell L) :=
  turn i {a}

/-- The rotation of the whole cube by a quarter turn about the axis `i`. -/
noncomputable def cubeRotation {L : Type} (i : Axis) : Equiv.Perm (Cell L) :=
  turn i Set.univ

/-- The basic twists: `T`, `T ^ 2`, `T ^ 3` for the quarter-turn twists `T` of single layers. -/
def IsBasicTwist {L : Type} (σ : Equiv.Perm (Cell L)) : Prop :=
  ∃ (i : Axis) (a : Layer L), σ = quarterTurn i a ∨ σ = quarterTurn i a ^ 2 ∨
    σ = quarterTurn i a ^ 3

/-- The six colours. -/
inductive Color : Type
  | red | white | green | orange | yellow | blue
  deriving DecidableEq

/-- A configuration gives every cell a colour or `none` ("not a colour"). -/
abbrev Config (L : Type) : Type := Cell L → Option Color

/-- A configuration is legal if every cell has a colour. -/
def IsLegal {L : Type} (f : Config L) : Prop := ∀ c, f c ≠ none

/-- The action of a permutation of the cells on configurations, `(σ f)(c) = f (σ⁻¹ c)`. -/
def act {L : Type} (σ : Equiv.Perm (Cell L)) (f : Config L) : Config L := fun c => f (σ⁻¹ c)

/-- The colour in the solved configuration of a point lying in a face: red, blue, white for
`x = +∞`, `y = +∞`, `z = +∞` and orange, green, yellow for `x = -∞`, `y = -∞`, `z = -∞`. -/
def Point.solvedColor {L : Type} (p : Point L) : Color :=
  match p.x, p.y, p.z with
  | .face true, _, _ => .red
  | .face false, _, _ => .orange
  | _, .face true, _ => .blue
  | _, .face false, _ => .green
  | _, _, .face true => .white
  | _, _, _ => .yellow

/-- The solved configuration. -/
def solved (L : Type) : Config L := fun c => some c.1.solvedColor

/-- `F` is the sequence of configurations `⟨f_η : η ≤ θ⟩` obtained by applying the sequence of
permutations `⟨s_η : η < θ⟩`: at successor stages `f_{η+1} = s_η f_η`, and at a limit stage `μ` a
cell has the colour `γ` if and only if its colour has stabilised on `γ` before the stage `μ`
(so it has no colour if its colours do not stabilise). -/
def IsRun {L : Type} (θ : Ordinal.{0}) (s : Ordinal.{0} → Equiv.Perm (Cell L))
    (F : Ordinal.{0} → Config L) : Prop :=
  (∀ η < θ, F (η + 1) = act (s η) (F η)) ∧
  ∀ μ ≤ θ, Order.IsSuccLimit μ → ∀ (c : Cell L) (γ : Color),
    F μ c = some γ ↔ ∃ β < μ, ∀ η, β ≤ η → η < μ → F η c = some γ

/-- A configuration is accessible (from the solved configuration) if it is legal and is the
terminal configuration of some transfinite sequence of basic twists applied to the solved
configuration. -/
def IsAccessible {L : Type} (f : Config L) : Prop :=
  IsLegal f ∧ ∃ (θ : Ordinal.{0}) (s : Ordinal.{0} → Equiv.Perm (Cell L))
    (F : Ordinal.{0} → Config L),
    (∀ η < θ, IsBasicTwist (s η)) ∧ F 0 = solved L ∧ IsRun θ s F ∧ F θ = f

/-- Two cells lie in the same cluster if finitely many quarter-turn twists carry one to the
other. -/
def SameCluster {L : Type} : Cell L → Cell L → Prop :=
  Relation.ReflTransGen fun c d => ∃ i a, d = quarterTurn i a c

/-- The six center cells: two coordinates are `0`. -/
def IsCenter {L : Type} (c : Cell L) : Prop :=
  (c.1.x = .center ∧ c.1.y = .center) ∨ (c.1.y = .center ∧ c.1.z = .center) ∨
    (c.1.x = .center ∧ c.1.z = .center)

/-- A configuration is standard if it is legal, each non-center cluster has exactly four cells of
each of the six colours, and the center cluster is coloured as in a global rotation of the solved
configuration. -/
def IsStandard {L : Type} (f : Config L) : Prop :=
  IsLegal f ∧
  (∀ c : Cell L, ¬ IsCenter c → ∀ γ : Color, {d | SameCluster c d ∧ f d = some γ}.ncard = 4) ∧
  ∃ ρ ∈ Subgroup.closure (Set.range (cubeRotation (L := L))),
    ∀ c, IsCenter c → f c = solved L (ρ c)

/-- Answer to question (2) of Section 6 of J. E. Tisdell, *Solving infinitary Rubik's cubes*,
arXiv:2502.01650: "In the countable edgeless case, `Q_{ℵ₀}`, is the inclusion `L[f_solved] ⊆ S`
proper? That is, are there inaccessible standard configurations?" The answer is no: for a
countably infinite set `L`, the configurations of the edgeless cube `Q_L` which are accessible from
the solved configuration are exactly the standard configurations. -/
def Statement : Prop :=
  ∀ (L : Type) [Countable L] [Infinite L], {f : Config L | IsAccessible f} = {f | IsStandard f}

/-! ### Elementary facts about the action -/

theorem act_mul {L : Type} (σ τ : Equiv.Perm (Cell L)) (f : Config L) :
    act (σ * τ) f = act σ (act τ f) := by
  funext c; simp [act]

@[simp] theorem act_one {L : Type} (f : Config L) : act 1 f = f := by
  funext c; simp [act]

theorem turn_apply_mem {L : Type} {i : Axis} {Y : Set (Layer L)} {c : Cell L}
    (h : c.coord i ∈ Y) : turn i Y c = c.rot i := by simp [turn, h]

theorem turn_apply_not_mem {L : Type} {i : Axis} {Y : Set (Layer L)} {c : Cell L}
    (h : c.coord i ∉ Y) : turn i Y c = c := by simp [turn, h]

theorem turn_inv_apply_mem {L : Type} {i : Axis} {Y : Set (Layer L)} {c : Cell L}
    (h : c.coord i ∈ Y) : (turn i Y)⁻¹ c = ((c.rot i).rot i).rot i := by
  rw [Equiv.Perm.inv_eq_iff_eq]; rw [turn_apply_mem (by simpa using h), Cell.rot_four]

theorem turn_inv_apply_not_mem {L : Type} {i : Axis} {Y : Set (Layer L)} {c : Cell L}
    (h : c.coord i ∉ Y) : (turn i Y)⁻¹ c = c := by
  rw [Equiv.Perm.inv_eq_iff_eq, turn_apply_not_mem h]

theorem turn_inv {L : Type} (i : Axis) (Y : Set (Layer L)) : (turn i Y)⁻¹ = turn i Y ^ 3 := by
  ext1 c
  by_cases h : c.coord i ∈ Y
  · simp [pow_succ, turn_inv_apply_mem h, turn_apply_mem h, turn_apply_mem, h]
  · simp [pow_succ, turn_inv_apply_not_mem h, turn_apply_not_mem h]

theorem turn_empty {L : Type} (i : Axis) : turn i (∅ : Set (Layer L)) = 1 := by
  ext1 c; simp [turn_apply_not_mem]

/-! ### Maps between cubes -/

/-- The map on layers induced by a map of index sets. -/
def Layer.map {M L : Type} (e : M → L) : Layer M → Layer L
  | .center => .center
  | .slice s l => .slice s (e l)
  | .face s => .face s

@[simp] theorem Layer.isFace_map {M L : Type} (e : M → L) (a : Layer M) :
    (a.map e).isFace = a.isFace := by cases a <;> rfl

theorem Layer.map_neg {M L : Type} (e : M → L) (a : Layer M) :
    a.neg.map e = (a.map e).neg := by cases a <;> rfl

theorem Layer.map_injective {M L : Type} {e : M → L} (he : Function.Injective e) :
    Function.Injective (Layer.map e) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Layer.map, he.eq_iff]

/-- The map on points induced by a map of index sets. -/
def Point.map {M L : Type} (e : M → L) (p : Point M) : Point L :=
  ⟨p.x.map e, p.y.map e, p.z.map e⟩

theorem Point.isCell_map {M L : Type} (e : M → L) (p : Point M) :
    (p.map e).IsCell ↔ p.IsCell := by simp [Point.IsCell, Point.map]

/-- The map on cells induced by a map of index sets. -/
def Cell.map {M L : Type} (e : M → L) (c : Cell M) : Cell L :=
  ⟨c.1.map e, (Point.isCell_map e c.1).2 c.2⟩

theorem Cell.map_injective {M L : Type} {e : M → L} (he : Function.Injective e) :
    Function.Injective (Cell.map e) := by
  intro a b h
  have h1 := congrArg Subtype.val h
  simp only [Cell.map, Point.map, Point.mk.injEq] at h1
  exact Subtype.ext (Point.ext (Layer.map_injective he h1.1) (Layer.map_injective he h1.2.1)
    (Layer.map_injective he h1.2.2))

theorem Cell.map_rot {M L : Type} (e : M → L) (i : Axis) (c : Cell M) :
    (c.rot i).map e = (c.map e).rot i := by
  apply Subtype.ext
  cases i <;> simp [Cell.map, Cell.rot, Point.map, Point.rot, Layer.map_neg]

theorem Cell.coord_map {M L : Type} (e : M → L) (i : Axis) (c : Cell M) :
    (c.map e).coord i = (c.coord i).map e := by
  cases i <;> rfl

theorem turn_map {M L : Type} (e : M → L) (i : Axis) (Y : Set (Layer L)) (c : Cell M) :
    turn i Y (c.map e) = (turn i (Layer.map e ⁻¹' Y) c).map e := by
  by_cases h : (c.map e).coord i ∈ Y
  · rw [turn_apply_mem h, turn_apply_mem (by simpa [Cell.coord_map] using h), Cell.map_rot]
  · rw [turn_apply_not_mem h, turn_apply_not_mem (by simpa [Cell.coord_map] using h)]

theorem turn_inv_map {M L : Type} (e : M → L) (i : Axis) (Y : Set (Layer L)) (c : Cell M) :
    (turn i Y)⁻¹ (c.map e) = ((turn i (Layer.map e ⁻¹' Y))⁻¹ c).map e := by
  rw [Equiv.Perm.inv_eq_iff_eq, turn_map]; simp

/-- The restriction of a configuration along a map of index sets. -/
def pull {M L : Type} (e : M → L) (f : Config L) : Config M := fun c => f (c.map e)

theorem pull_turn {M L : Type} (e : M → L) (i : Axis) (Y : Set (Layer L)) (f : Config L) :
    pull e (act (turn i Y) f) = act (turn i (Layer.map e ⁻¹' Y)) (pull e f) := by
  funext c; simp only [pull, act, turn_inv_map]

/-! ### Runs -/

/-- `g` is reached from `f` by a transfinite sequence of basic twists during which the cells in `U`
never change. -/
def Run {L : Type} (U : Set (Cell L)) (f g : Config L) : Prop :=
  ∃ (θ : Ordinal.{0}) (F : Ordinal.{0} → Config L), F 0 = f ∧ F θ = g ∧
    (∀ η < θ, ∃ σ, IsBasicTwist σ ∧ F (η + 1) = act σ (F η)) ∧
    (∀ μ ≤ θ, Order.IsSuccLimit μ → ∀ (c : Cell L) (γ : Color),
      F μ c = some γ ↔ ∃ β < μ, ∀ η, β ≤ η → η < μ → F η c = some γ) ∧
    ∀ η ≤ θ, ∀ c ∈ U, F η c = f c

theorem Run.agree {L : Type} {U : Set (Cell L)} {f g : Config L} (h : Run U f g) :
    ∀ c ∈ U, g c = f c := by
  obtain ⟨θ, F, h0, h1, -, -, h4⟩ := h
  intro c hc; rw [← h1]; exact h4 θ le_rfl c hc

theorem Run.mono {L : Type} {U V : Set (Cell L)} {f g : Config L} (hUV : V ⊆ U)
    (h : Run U f g) : Run V f g := by
  obtain ⟨θ, F, h0, h1, h2, h3, h4⟩ := h
  exact ⟨θ, F, h0, h1, h2, h3, fun η hη c hc => h4 η hη c (hUV hc)⟩

theorem Run.refl {L : Type} (U : Set (Cell L)) (f : Config L) : Run U f f := by
  refine ⟨0, fun _ => f, rfl, rfl, ?_, ?_, ?_⟩
  · intro η hη; exact absurd hη (not_lt_bot (a := η))
  · intro μ hμ hl
    have : μ = 0 := le_antisymm hμ zero_le
    subst this
    exact absurd isMin_bot hl.not_isMin
  · intros; rfl

theorem Run.single {L : Type} {U : Set (Cell L)} (f : Config L) {σ : Equiv.Perm (Cell L)}
    (hσ : IsBasicTwist σ) (hU : ∀ c ∈ U, act σ f c = f c) : Run U f (act σ f) := by
  classical
  refine ⟨1, fun η => if η = 0 then f else act σ f, by simp, by simp, ?_, ?_, ?_⟩
  · intro η hη
    have : η = 0 := by simpa using hη
    subst this
    exact ⟨σ, hσ, by simp⟩
  · intro μ hμ hl
    exfalso
    have h1 : (1 : Ordinal) < μ := by
      have h0 : 0 < μ := by
        rcases eq_or_ne μ 0 with h | h
        · subst h; exact absurd isMin_bot hl.not_isMin
        · exact pos_iff_ne_zero.2 h
      have := hl.succ_lt h0
      simpa using this
    exact absurd hμ (not_le.2 h1)
  · intro η _ c hc
    by_cases h : η = 0 <;> simp [h, hU c hc]

/-- Concatenation of `ω` many runs. -/
theorem run_omega {L : Type} (f : ℕ → Config L) (K : ℕ → Set (Cell L)) (hK : Monotone K)
    (hcov : ∀ c, ∃ n, c ∈ K n) (h : ∀ n, Run (K n) (f n) (f (n + 1))) (g : Config L)
    (hg : ∀ n, ∀ c ∈ K n, g c = f n c) : Run (K 0) (f 0) g := by
  classical
  choose θ G G0 G1 G2 G3 G4 using h
  let o : ℕ → Ordinal.{0} := fun n => Nat.rec 0 (fun k a => a + θ k) n
  have o0 : o 0 = 0 := rfl
  have oS : ∀ n, o (n + 1) = o n + θ n := fun n => rfl
  have omono : Monotone o := monotone_nat_of_le_succ fun n => by rw [oS]; exact le_self_add
  let F : Ordinal.{0} → Config L := fun η =>
    if hη : ∃ n, η ≤ o (n + 1) then G (Nat.find hη) (η - o (Nat.find hη)) else g
  -- constant blocks
  have hconst : ∀ n m, n ≤ m → o n = o m → f n = f m := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro _; rfl
    | succ m hnm ih =>
      intro he
      have h1 : o n = o m := le_antisymm (omono hnm) (he ▸ omono (Nat.le_succ m))
      have h2 : θ m = 0 := by
        have : o m + θ m = o m + 0 := by rw [← oS, ← he, h1, add_zero]
        exact (add_right_inj _).1 this
      rw [ih h1, ← G1 m, h2, G0]
  have key : ∀ n η, o n ≤ η → η ≤ o (n + 1) → F η = G n (η - o n) := by
    intro n η h1 h2
    have hη : ∃ n, η ≤ o (n + 1) := ⟨n, h2⟩
    have hF : F η = G (Nat.find hη) (η - o (Nat.find hη)) := by simp only [F, dite_eq_left hη]
    rw [hF]
    set N := Nat.find hη with hN
    have hN1 : η ≤ o (N + 1) := Nat.find_spec hη
    have hN2 : N ≤ n := Nat.find_min' hη h2
    rcases hN2.eq_or_lt with h3 | h3
    · rw [h3]
    · have e1 : o (N + 1) = o n := le_antisymm (omono h3) (h1.trans hN1)
      have e2 : η = o n := le_antisymm (hN1.trans e1.le) h1
      have e3 : η - o N = θ N := by
        rw [e2, ← e1, oS]; exact Ordinal.add_sub_cancel _ _
      rw [e3, G1, hconst _ _ h3 e1, e2, Ordinal.sub_self, G0]
  have keep : ∀ n m, n ≤ m → ∀ c ∈ K n, f m c = f n c := by
    intro n m hnm c hc
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => rw [← ih, ← G1 m]; exact G4 m _ le_rfl c (hK hnm hc)
  -- values on `K n` after `o n`
  have stay : ∀ n η, o n ≤ η → ∀ c ∈ K n, F η c = f n c := by
    intro n η h1 c hc
    by_cases hη : ∃ m, η ≤ o (m + 1)
    · obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, n ≤ m ∧ o m ≤ η ∧ η ≤ o (m + 1) := by
        by_cases h2 : η ≤ o (n + 1)
        · exact ⟨n, le_rfl, h1, h2⟩
        · push Not at h2
          refine ⟨Nat.find hη, ?_, ?_, Nat.find_spec hη⟩
          · by_contra h3
            push Not at h3
            exact absurd ((Nat.find_spec hη).trans (omono (Nat.succ_le_of_lt h3)))
              (not_le.2 (lt_of_le_of_lt (omono (Nat.le_succ n)) h2))
          · rcases Nat.eq_zero_or_pos (Nat.find hη) with h3 | h3
            · rw [h3, o0]; exact zero_le
            · have h4 := Nat.find_min hη (Nat.sub_lt h3 one_pos)
              rw [show Nat.find hη - 1 + 1 = Nat.find hη from Nat.sub_add_cancel h3] at h4
              exact (not_le.1 h4).le
      rw [key m η hm2 hm3, G4 m _ _ c (hK hm1 hc), keep n m hm1 c hc]
      rw [Ordinal.sub_le, ← oS]; exact hm3
    · have : F η = g := by simp only [F, dite_eq_right hη]
      rw [this, hg n c hc]
  -- position of a stage
  have loc : ∀ η : Ordinal.{0}, (∃ m : ℕ, η < o m) → ∃ n, o n ≤ η ∧ η < o (n + 1) := by
    rintro η ⟨m, hm⟩
    induction m with
    | zero => rw [o0] at hm; exact absurd hm (not_lt_bot (a := η))
    | succ k ih =>
      rcases lt_or_ge η (o k) with h | h
      · exact ih h
      · exact ⟨k, h, hm⟩
  have loc' : ∀ η : Ordinal.{0}, 0 < η → (∃ m : ℕ, η ≤ o m) →
      ∃ n, o n < η ∧ η ≤ o (n + 1) := by
    rintro η h0 ⟨m, hm⟩
    induction m with
    | zero => rw [o0] at hm; exact absurd hm (not_le.2 h0)
    | succ k ih =>
      rcases le_or_gt η (o k) with h | h
      · exact ih h
      · exact ⟨k, h, hm⟩
  have step : ∀ η : Ordinal.{0}, (∃ m : ℕ, η < o m) → ∃ σ, IsBasicTwist σ ∧ F (η + 1) = act σ (F η) := by
    intro η hη
    obtain ⟨n, h1, h2⟩ := loc η hη
    have h3 : η - o n < θ n := by rw [Ordinal.sub_lt_of_le h1, ← oS]; exact h2
    obtain ⟨σ, hσ, he⟩ := G2 n _ h3
    refine ⟨σ, hσ, ?_⟩
    have h5 : η + 1 ≤ o (n + 1) := by
      simpa using Order.succ_le_of_lt h2
    rw [key n η h1 h2.le, key n (η + 1) (h1.trans le_self_add) h5, ← he]
    congr 1
    have h6 : η = o n + (η - o n) := (Ordinal.add_sub_cancel_of_le h1).symm
    conv_lhs => rw [h6, add_assoc, Ordinal.add_sub_cancel]
  have limb : ∀ μ, (∃ m, μ ≤ o m) → Order.IsSuccLimit μ → ∀ (c : Cell L) (γ : Color),
      F μ c = some γ ↔ ∃ β < μ, ∀ η, β ≤ η → η < μ → F η c = some γ := by
    intro μ hμ hl c γ
    have h0 : 0 < μ := by
      rcases eq_or_ne μ 0 with h | h
      · subst h; exact absurd isMin_bot hl.not_isMin
      · exact pos_iff_ne_zero.2 h
    obtain ⟨n, h1, h2⟩ := loc' μ h0 hμ
    have h3 : μ - o n ≤ θ n := by rw [Ordinal.sub_le, ← oS]; exact h2
    have hl' : Order.IsSuccLimit (μ - o n) := Ordinal.isSuccLimit_sub hl.isSuccPrelimit h1
    rw [key n μ h1.le h2, G3 n _ h3 hl' c γ]
    constructor
    · rintro ⟨β, hβ, H⟩
      refine ⟨o n + β, Ordinal.lt_sub.1 hβ, fun η h5 h6 => ?_⟩
      have h7 : o n ≤ η := le_self_add.trans h5
      rw [key n η h7 (h6.le.trans h2)]
      refine H _ ?_ ?_
      · rw [Ordinal.le_sub_of_le h7]; exact h5
      · rw [Ordinal.lt_sub, Ordinal.add_sub_cancel_of_le h7]; exact h6
    · rintro ⟨β, hβ, H⟩
      refine ⟨β - o n, ?_, fun η h5 h6 => ?_⟩
      · rcases le_total (o n) β with h7 | h7
        · rw [Ordinal.lt_sub, Ordinal.add_sub_cancel_of_le h7]; exact hβ
        · rw [Ordinal.sub_eq_zero_iff_le.2 h7, Ordinal.lt_sub, add_zero]; exact h1
      · have h8 : o n + η < μ := Ordinal.lt_sub.1 h6
        have h9 := H (o n + η) (Ordinal.sub_le.1 h5) h8
        rwa [key n _ le_self_add (h8.le.trans h2), Ordinal.add_sub_cancel] at h9
  have F0 : F 0 = f 0 := by
    rw [key 0 0 (by rw [o0]) zero_le, o0, Ordinal.sub_self, G0]
  rcases Classical.em (∃ n : ℕ, ∀ m : ℕ, o m ≤ o n) with hatt | hatt
  · obtain ⟨n, hn⟩ := hatt
    refine ⟨o n, F, F0, ?_, ?_, ?_, ?_⟩
    · funext c
      obtain ⟨m, hm⟩ := hcov c
      rw [stay (max n m) (o n) (hn _) c (hK (le_max_right _ _) hm),
        hg (max n m) c (hK (le_max_right _ _) hm)]
    · exact fun η hη => step η ⟨n, hη⟩
    · exact fun μ hμ => limb μ ⟨n, hμ⟩
    · intro η _ c hc; exact stay 0 η (by rw [o0]; exact zero_le) c hc
  · push Not at hatt
    have hlt : ∀ n, o n < ⨆ n, o n := fun n => by
      obtain ⟨m, hm⟩ := hatt n
      exact hm.trans_le (Ordinal.le_iSup o m)
    refine ⟨⨆ n, o n, F, F0, ?_, ?_, ?_, ?_⟩
    · have : ¬ ∃ n, (⨆ n, o n) ≤ o (n + 1) := by
        rintro ⟨n, hn⟩; exact absurd (hlt (n + 1)) (not_lt.2 hn)
      simp only [F, dite_eq_right this]
    · intro η hη; exact step η (Ordinal.lt_iSup_iff.1 hη)
    · intro μ hμ hl c γ
      rcases hμ.lt_or_eq with h1 | h1
      · obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 h1
        exact limb μ ⟨m, hm.le⟩ hl c γ
      · obtain ⟨n, hn⟩ := hcov c
        have hF : ∀ η, o n ≤ η → F η c = f n c := fun η hη => stay n η hη c hn
        rw [hF μ (h1 ▸ (hlt n).le)]
        constructor
        · intro hv; exact ⟨o n, h1 ▸ hlt n, fun η h2 _ => by rw [hF η h2, hv]⟩
        · rintro ⟨β, hβ, H⟩
          have := H (max β (o n)) (le_max_left _ _) (max_lt hβ (h1 ▸ hlt n))
          rwa [hF _ (le_max_right _ _)] at this
    · intro η _ c hc; exact stay 0 η (by rw [o0]; exact zero_le) c hc

theorem Run.trans {L : Type} {U : Set (Cell L)} {f g h : Config L} (h1 : Run U f g)
    (h2 : Run U g h) : Run U f h := by
  refine run_omega (fun n => if n = 0 then f else if n = 1 then g else h)
    (fun n => if n ≤ 1 then U else Set.univ) ?_ ?_ ?_ h ?_
  · intro a b hab
    by_cases hb : b ≤ 1
    · simp [hb, hab.trans hb]
    · simp [hb]
  · intro c; exact ⟨2, by simp⟩
  · intro n
    match n with
    | 0 => simpa using h1
    | 1 => simpa using h2
    | n + 2 => simpa using Run.refl _ h
  · intro n c hc
    match n with
    | 0 =>
      have hc : c ∈ U := by simpa using hc
      simp [h2.agree c hc, h1.agree c hc]
    | 1 =>
      have hc : c ∈ U := by simpa using hc
      simp [h2.agree c hc]
    | n + 2 => simp

theorem act_turn_of_not_mem {L : Type} {i : Axis} {Y : Set (Layer L)} {c : Cell L}
    (h : c.coord i ∉ Y) (f : Config L) : act (turn i Y) f c = f c := by
  simp only [act, turn_inv_apply_not_mem h]

/-- Any set of parallel layers can be turned at once. -/
theorem run_turn {L : Type} [Countable L] (i : Axis) (Y : Set (Layer L)) (f : Config L) :
    Run {c | c.coord i ∉ Y} f (act (turn i Y) f) := by
  classical
  have : Countable (Layer L) := by
    let φ : Layer L → Option (Option Bool) × Option (Bool × L) := fun a => match a with
      | .center => (none, none)
      | .slice s l => (some none, some (s, l))
      | .face s => (some (some s), none)
    have : Function.Injective φ := by
      intro a b h
      cases a <;> cases b <;> simp_all [φ]
    exact this.countable
  obtain ⟨φ, hφ⟩ := exists_injective_nat (Layer L)
  have hr := run_omega (fun n => act (turn i (Y ∩ {a | φ a < n})) f)
    (fun n => {c | c.coord i ∈ Y → φ (c.coord i) < n}) ?_ ?_ ?_ (act (turn i Y) f) ?_
  · have h0 : (Y ∩ {a | φ a < 0}) = ∅ := by ext a; simp
    simpa [h0, turn_empty] using hr
  · intro a b hab c hc h; exact (hc h).trans_le hab
  · intro c; exact ⟨φ (c.coord i) + 1, fun _ => Nat.lt_succ_self _⟩
  · intro n
    by_cases hn : ∃ a ∈ Y, φ a = n
    · obtain ⟨a, haY, han⟩ := hn
      have he : act (turn i (Y ∩ {a | φ a < n + 1})) f
          = act (quarterTurn i a) (act (turn i (Y ∩ {a | φ a < n})) f) := by
        rw [← act_mul]
        congr 1
        ext1 c
        rw [Equiv.Perm.mul_apply, quarterTurn]
        by_cases h1 : c.coord i = a
        · rw [turn_apply_mem (by simp [h1, haY, han]),
            turn_apply_not_mem (c := c) (by simp [h1, han]), turn_apply_mem (by simp [h1])]
        · by_cases h2 : c.coord i ∈ Y ∩ {a | φ a < n}
          · rw [turn_apply_mem (Y := Y ∩ {a | φ a < n + 1}) ⟨h2.1, Nat.lt_succ_of_lt h2.2⟩,
              turn_apply_mem h2, turn_apply_not_mem (by simpa using h1)]
          · have h3 : c.coord i ∉ Y ∩ {a | φ a < n + 1} := by
              rintro ⟨h4, h5⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 h5 with h6 | h6
              · exact h2 ⟨h4, h6⟩
              · exact h1 (hφ (h6.trans han.symm))
            rw [turn_apply_not_mem h3, turn_apply_not_mem h2,
              turn_apply_not_mem (by simpa using h1)]
      show Run _ _ (act (turn i (Y ∩ {a | φ a < n + 1})) f)
      rw [he]
      refine Run.single _ ⟨i, a, Or.inl rfl⟩ ?_
      intro c hc
      apply act_turn_of_not_mem
      intro h1
      have h1 : c.coord i = a := h1
      have := hc (h1 ▸ haY)
      rw [h1, han] at this
      exact lt_irrefl _ this
    · have he : (Y ∩ {a | φ a < n + 1}) = Y ∩ {a | φ a < n} := by
        ext a
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
        intro ha
        have : φ a ≠ n := fun h => hn ⟨a, ha, h⟩
        omega
      show Run _ _ (act (turn i (Y ∩ {a | φ a < n + 1})) f)
      rw [he]; exact Run.refl _ _
  · intro n c hc
    by_cases h1 : c.coord i ∈ Y
    · simp only [act]
      rw [turn_inv_apply_mem h1,
        turn_inv_apply_mem (show c.coord i ∈ Y ∩ {a | φ a < n} from ⟨h1, hc h1⟩)]
    · rw [act_turn_of_not_mem h1, act_turn_of_not_mem
        (show c.coord i ∉ Y ∩ {a | φ a < n} from fun h => h1 h.1)]
