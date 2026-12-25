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

/-! ### Families of permutations of restricted cubes that can be realised simultaneously -/

instance : Fintype Axis := ⟨{.x, .y, .z}, fun a => by cases a <;> simp⟩

deriving instance Fintype for Layer
deriving instance Fintype for Point

theorem inv_mem_of_finite {J P : Type} [Group P] [Finite P] (S : Submonoid (J → P)) {κ : J → P}
    (h : κ ∈ S) : κ⁻¹ ∈ S := by
  have h1 : κ ^ Nat.card P = 1 := by
    funext j; simp [pow_card_eq_one']
  have h2 : κ⁻¹ = κ ^ (Nat.card P - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel Nat.card_pos, h1]
  rw [h2]; exact pow_mem h _

/-- The families `κ` of permutations of the small cubes `Q_M`, such that from every configuration
one can reach another one, not changing the cells in `U` on the way, for which the restriction along
each `p j` is changed by `κ j`. -/
def ClsM {L M J : Type} (p : J → M → L) (U : Set (Cell L)) :
    Submonoid (J → Equiv.Perm (Cell M)) where
  carrier := {κ | ∀ f, ∃ g, Run U f g ∧ ∀ j, pull (p j) g = act (κ j) (pull (p j) f)}
  one_mem' f := ⟨f, Run.refl _ _, fun j => by simp⟩
  mul_mem' {a b} ha hb f := by
    obtain ⟨g, h1, h2⟩ := hb f
    obtain ⟨h, h3, h4⟩ := ha g
    exact ⟨h, h1.trans h3, fun j => by rw [h4, h2, Pi.mul_apply, act_mul]⟩

/-- `ClsM` as a subgroup. -/
def Cls {L M J : Type} [Fintype M] (p : J → M → L) (U : Set (Cell L)) :
    Subgroup (J → Equiv.Perm (Cell M)) where
  toSubmonoid := ClsM p U
  inv_mem' h := inv_mem_of_finite _ h

theorem turn_mem_cls {L M J : Type} [Countable L] [Fintype M] (p : J → M → L)
    {U : Set (Cell L)} (i : Axis) (Y : Set (Layer L)) (hU : ∀ c ∈ U, c.coord i ∉ Y) :
    (fun j => turn i (Layer.map (p j) ⁻¹' Y)) ∈ Cls p U :=
  fun f => ⟨act (turn i Y) f, (run_turn i Y f).mono (fun c hc => hU c hc), fun _ => pull_turn _ _ _ _⟩

open Classical in
/-- The family with value `r` on `E` and `1` elsewhere. -/
noncomputable def ind {J P : Type} [Group P] (E : Set J) (r : P) : J → P :=
  fun j => if j ∈ E then r else 1

theorem ind_mul {J P : Type} [Group P] (E : Set J) (r s : P) :
    ind E (r * s) = ind E r * ind E s := by
  funext j; by_cases h : j ∈ E <;> simp [ind, h]

theorem ind_inv {J P : Type} [Group P] (E : Set J) (r : P) : ind E r⁻¹ = (ind E r)⁻¹ := by
  funext j; by_cases h : j ∈ E <;> simp [ind, h]

/-- The elements which can be put on every subset of `S`. -/
def Rep {J P : Type} [Group P] (C : Subgroup (J → P)) (S : Set J) : Subgroup P where
  carrier := {r | ∀ E ⊆ S, ind E r ∈ C}
  one_mem' E _ := by
    have : ind E (1 : P) = 1 := by funext j; simp [ind]
    rw [this]; exact C.one_mem
  mul_mem' ha hb E hE := by rw [ind_mul]; exact C.mul_mem (ha E hE) (hb E hE)
  inv_mem' ha E hE := by rw [ind_inv]; exact C.inv_mem (ha E hE)

theorem rep_conj {J P : Type} [Group P] {C : Subgroup (J → P)} {S : Set J} {κ : J → P}
    (hκ : κ ∈ C) {τ : P} (hτ : ∀ j ∈ S, κ j = τ) {r : P} (hr : r ∈ Rep C S) :
    τ * r * τ⁻¹ ∈ Rep C S := by
  intro E hE
  have : ind E (τ * r * τ⁻¹) = κ * ind E r * κ⁻¹ := by
    funext j
    by_cases h : j ∈ E
    · simp [ind, h, hτ j (hE h)]
    · simp [ind, h]
  rw [this]; exact C.mul_mem (C.mul_mem hκ (hr E hE)) (C.inv_mem hκ)

theorem mem_of_values {J P : Type} [Group P] [Finite P] (C : Subgroup (J → P)) (S : Set J)
    (κ : J → P) (h1 : ∀ j ∈ S, κ j ∈ Rep C S) (h2 : ∀ j ∉ S, κ j = 1) : κ ∈ C := by
  classical
  have key : ∀ (s : Finset P) (S' : Set J), S' ⊆ S → ∀ κ : J → P,
      (∀ j ∈ S', κ j ∈ Rep C S ∧ κ j ∈ s) → (∀ j ∉ S', κ j = 1) → κ ∈ C := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro S' _ κ h1 h2
      have : κ = 1 := by
        funext j
        by_cases h : j ∈ S'
        · exact absurd (h1 j h).2 (Finset.notMem_empty _)
        · exact h2 j h
      rw [this]; exact C.one_mem
    | insert r s _ ih =>
      intro S' hS' κ h1 h2
      let E : Set J := {j | j ∈ S' ∧ κ j = r}
      have hE : ind E r ∈ C := by
        by_cases hne : ∃ j, j ∈ E
        · obtain ⟨j, hj⟩ := hne
          have := (h1 j hj.1).1
          rw [hj.2] at this
          exact this E (fun x hx => hS' hx.1)
        · have : ind E r = 1 := by
            funext j; exact ite_eq_right fun h => hne ⟨j, h⟩
          rw [this]; exact C.one_mem
      have hdec : κ = ind E r * (fun j => if j ∈ E then 1 else κ j) := by
        funext j
        by_cases h : j ∈ E
        · simp [ind, h, h.2]
        · simp [ind, h]
      rw [hdec]
      refine C.mul_mem hE (ih (S' \ E) (fun x hx => hS' hx.1) _ ?_ ?_)
      · intro j hj
        have h3 := h1 j hj.1
        have h4 : κ j ≠ r := fun h => hj.2 ⟨hj.1, h⟩
        simp only [hj.2, ite_false]
        exact ⟨h3.1, (Finset.mem_insert.1 h3.2).resolve_left h4⟩
      · intro j hj
        by_cases h : j ∈ E
        · simp [h]
        · simp only [h, ite_false]
          exact h2 j fun h5 => hj ⟨h5, h⟩
  have := Fintype.ofFinite P
  exact key Finset.univ S (fun _ h => h) κ (fun j hj => ⟨h1 j hj, Finset.mem_univ _⟩) h2

/-! ### Words and three-cycles -/

/-- One quarter turn acting on points. -/
def st {M : Type} [DecidableEq M] (l : Axis × Layer M) (p : Point M) : Point M :=
  if p.coord l.1 = l.2 then p.rot l.1 else p

/-- A word (first letter applied first) acting on points. -/
def ev {M : Type} [DecidableEq M] (w : List (Axis × Layer M)) (p : Point M) : Point M :=
  w.foldl (fun q l => st l q) p

/-- The permutation of the cells given by a word (first letter applied first). -/
noncomputable def wp {M : Type} : List (Axis × Layer M) → Equiv.Perm (Cell M)
  | [] => 1
  | l :: w => wp w * quarterTurn l.1 l.2

theorem quarterTurn_val {M : Type} [DecidableEq M] (l : Axis × Layer M) (c : Cell M) :
    (quarterTurn l.1 l.2 c).1 = st l c.1 := by
  by_cases h : c.coord l.1 = l.2
  · rw [quarterTurn, turn_apply_mem (by simpa using h)]
    have h' : c.1.coord l.1 = l.2 := h
    simp [st, h', Cell.rot]
  · rw [quarterTurn, turn_apply_not_mem (by simpa using h)]
    have h' : c.1.coord l.1 ≠ l.2 := h
    simp [st, h']

theorem wp_val {M : Type} [DecidableEq M] (w : List (Axis × Layer M)) (c : Cell M) :
    (wp w c).1 = ev w c.1 := by
  induction w generalizing c with
  | nil => rfl
  | cons l w ih =>
    simp only [wp, Equiv.Perm.mul_apply, ih, quarterTurn_val]; rfl

theorem wp_append {M : Type} (u v : List (Axis × Layer M)) : wp (u ++ v) = wp v * wp u := by
  induction u with
  | nil => simp [wp]
  | cons l u ih => simp [wp, ih, mul_assoc]

/-- The inverse word. -/
def iw {M : Type} : List (Axis × Layer M) → List (Axis × Layer M)
  | [] => []
  | l :: w => iw w ++ [l, l, l]

theorem wp_iw {M : Type} (w : List (Axis × Layer M)) : wp (iw w) = (wp w)⁻¹ := by
  induction w with
  | nil => simp [iw, wp]
  | cons l w ih =>
    rw [iw, wp_append, ih, show wp (l :: w) = wp w * quarterTurn l.1 l.2 from rfl, mul_inv_rev,
      quarterTurn, turn_inv]
    simp [wp, quarterTurn, pow_succ, mul_assoc]

/-- The word of the commutator `u v u⁻¹ v⁻¹`. -/
def commW {M : Type} (u v : List (Axis × Layer M)) : List (Axis × Layer M) :=
  iw v ++ iw u ++ v ++ u

/-- The word of the conjugate `h v h⁻¹`. -/
def conjW {M : Type} (h v : List (Axis × Layer M)) : List (Axis × Layer M) :=
  iw h ++ v ++ h

theorem wp_commW {M : Type} (u v : List (Axis × Layer M)) :
    wp (commW u v) = wp u * wp v * (wp u)⁻¹ * (wp v)⁻¹ := by
  simp [commW, wp_append, wp_iw, mul_assoc]

theorem wp_conjW {M : Type} (h v : List (Axis × Layer M)) :
    wp (conjW h v) = wp h * wp v * (wp h)⁻¹ := by
  simp [conjW, wp_append, wp_iw, mul_assoc]

theorem conj_wp_mem {M : Type} {G : Subgroup (Equiv.Perm (Cell M))}
    (S : Set (Axis × Layer M))
    (h : ∀ l ∈ S, ∀ r ∈ G, quarterTurn l.1 l.2 * r * (quarterTurn l.1 l.2)⁻¹ ∈ G)
    (w : List (Axis × Layer M)) (hw : ∀ l ∈ w, l ∈ S) :
    ∀ r ∈ G, wp w * r * (wp w)⁻¹ ∈ G := by
  induction w with
  | nil => intro r hr; simpa [wp] using hr
  | cons l w ih =>
    intro r hr
    have := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) _ (h l (hw l List.mem_cons_self) r hr)
    simpa [wp, mul_assoc] using this

open Classical in
/-- The three-cycle `x ↦ y ↦ z ↦ x`. -/
noncomputable def cyc3 {X : Type} (x y z : X) : Equiv.Perm X := Equiv.swap x y * Equiv.swap y z

theorem cyc3_inv {X : Type} (x y z : X) : (cyc3 x y z)⁻¹ = cyc3 z y x := by
  classical
  simp [cyc3, Equiv.swap_comm]

theorem cyc3_conj {X : Type} (σ : Equiv.Perm X) (x y z : X) :
    σ * cyc3 x y z * σ⁻¹ = cyc3 (σ x) (σ y) (σ z) := by
  classical
  have h : ∀ a b, σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b) := fun a b =>
    (Equiv.swap_apply_apply σ a b).symm
  rw [cyc3, cyc3, ← h x y, ← h y z]; group

open Classical in
theorem cyc3_apply {X : Type} {x y z : X} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) (a : X) :
    cyc3 x y z a = if a = x then y else if a = y then z else if a = z then x else a := by
  simp only [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem cyc3_rot {X : Type} {x y z : X} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) :
    cyc3 y z x = cyc3 x y z := by
  classical
  ext1 a
  rw [cyc3_apply h1 h2 h3, cyc3_apply h2 h3.symm h1.symm]
  split_ifs <;> simp_all

theorem cyc_all {X : Type} (R : Subgroup (Equiv.Perm X)) (C : Set X) {a b : X} (hab : a ≠ b)
    (hb : b ∈ C) (h : ∀ x ∈ C, x ≠ a → x ≠ b → cyc3 a b x ∈ R) :
    ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z → cyc3 x y z ∈ R := by
  classical
  have conj : ∀ {x y z : X} {σ : Equiv.Perm X}, σ ∈ R → cyc3 x y z ∈ R →
      cyc3 (σ x) (σ y) (σ z) ∈ R := by
    intro x y z σ h1 h2
    rw [← cyc3_conj]; exact R.mul_mem (R.mul_mem h1 h2) (R.inv_mem h1)
  have hinv : ∀ {x y z : X}, cyc3 x y z ∈ R → cyc3 z y x ∈ R := by
    intro x y z h1; rw [← cyc3_inv]; exact R.inv_mem h1
  have Q : ∀ x ∈ C, ∀ y ∈ C, x ≠ b → y ≠ b → x ≠ y → cyc3 b x y ∈ R := by
    intro x hx y hy hxb hyb hxy
    by_cases hxa : x = a
    · subst hxa
      have h1 := hinv (h y hy hxy.symm hyb)
      rwa [← cyc3_rot hyb hab.symm hxy.symm] at h1
    · by_cases hya : y = a
      · subst hya
        have h1 := h x hx hxa hxb
        rwa [← cyc3_rot hab hxb.symm (Ne.symm hxa)] at h1
      · have h1 := conj (h x hx hxa hxb) (h y hy hya hyb)
        have e := cyc3_apply hab hxb.symm (Ne.symm hxa)
        rw [e, e, e] at h1
        simpa [hab.symm, hya, hyb, hxy.symm] using h1
  intro x hx y hy z hz h1 h2 h3
  by_cases hxb : x = b
  · subst hxb; exact Q y hy z hz h1.symm h3.symm h2
  by_cases hyb : y = b
  · subst hyb
    have := Q z hz x hx h2.symm h1 h3.symm
    rwa [cyc3_rot h1 h2 h3] at this
  by_cases hzb : z = b
  · subst hzb
    have := Q x hx y hy h3 h2 h1
    rwa [← cyc3_rot h1 h2 h3, ← cyc3_rot h2 h3.symm h1.symm]
  · have h4 := conj (Q x hx y hy hxb hyb h1) (Q x hx z hz hxb hzb h3)
    have e := cyc3_apply (Ne.symm hxb) h1 (Ne.symm hyb)
    rw [e, e, e] at h4
    simpa [hxb, hyb, hzb, h1, h2, h3, h1.symm, h2.symm, h3.symm] using h4

/-- Conjugating words for the diagonal cluster of `Q_1`. -/
def diagWords : List (List (Axis × Layer (Fin 1))) := [[(.z, .slice true 0), (.y, .slice true 0)],
  [(.y, .face true), (.z, .slice false 0), (.y, .slice true 0), (.y, .slice true 0),
    (.y, .slice true 0)],
  [(.z, .slice true 0), (.y, .slice true 0), (.y, .slice true 0), (.y, .slice true 0),
    (.z, .face false), (.z, .face false)],
  [],
  [(.y, .face true)],
  [(.z, .slice true 0), (.x, .face false), (.z, .slice true 0)],
  [(.y, .face true), (.y, .face true), (.z, .slice false 0), (.z, .slice false 0)],
  [(.y, .face true), (.z, .slice false 0), (.y, .slice true 0)],
  [(.z, .slice true 0), (.y, .slice true 0), (.y, .slice true 0), (.y, .slice true 0)],
  [(.z, .slice true 0), (.y, .slice true 0), (.y, .slice true 0), (.y, .slice true 0),
    (.z, .face false)],
  [(.y, .face true), (.y, .face true), (.y, .face true)],
  [(.y, .face true), (.y, .face true)],
  [(.z, .slice true 0), (.z, .slice true 0)],
  [(.y, .face true), (.z, .slice false 0), (.z, .slice false 0)],
  [(.y, .face true), (.z, .slice false 0), (.y, .slice true 0), (.y, .slice true 0)],
  [(.z, .slice true 0), (.y, .slice true 0), (.y, .slice true 0)],
  [(.z, .slice true 0), (.z, .slice true 0), (.z, .slice true 0)],
  [(.y, .face true), (.z, .slice false 0), (.z, .slice false 0), (.z, .slice false 0)],
  [(.z, .slice true 0)],
  [(.y, .face true), (.z, .slice false 0)],
  [(.z, .slice true 0), (.x, .face false)],
  [(.y, .face true), (.y, .face true), (.z, .slice false 0)]]

/-- Conjugating words for the cross cluster of `Q_1`. -/
def crossWords : List (List (Axis × Layer (Fin 1))) := [[(.x, .face false), (.y, .center),
    (.z, .face true)],
  [(.x, .face false), (.x, .face false), (.y, .slice false 0)],
  [(.z, .center), (.z, .center), (.y, .slice false 0)],
  [(.x, .face false), (.y, .center), (.y, .center), (.z, .slice false 0)],
  [(.z, .center), (.y, .face false)],
  [(.x, .face false), (.x, .face false), (.x, .face false), (.z, .slice false 0)],
  [(.x, .face false), (.y, .center)],
  [(.x, .face false), (.x, .face false), (.z, .center), (.x, .slice true 0)],
  [(.z, .center), (.z, .center), (.z, .center)],
  [(.x, .face false), (.x, .face false), (.z, .center)],
  [(.x, .face false), (.x, .face false), (.x, .face false), (.y, .center)],
  [(.z, .center), (.x, .slice false 0)],
  [(.z, .center), (.x, .slice false 0), (.x, .slice false 0)],
  [(.z, .center)],
  [(.x, .face false), (.x, .face false), (.x, .face false), (.y, .center), (.y, .center)],
  [(.x, .face false), (.y, .center), (.y, .center)],
  [(.x, .face false), (.x, .face false), (.z, .center), (.z, .center)],
  [(.z, .center), (.z, .center)],
  [(.x, .face false)],
  [(.x, .face false), (.x, .face false), (.x, .face false)],
  [],
  [(.x, .face false), (.x, .face false)]]

/-- Conjugating slice words for the cluster of `(1, 2, +∞)`. -/
def posWords : List (List (Axis × Layer (Fin 2))) := [[(.y, .slice true 1), (.y, .slice true 1),
    (.z, .slice true 0)],
  [(.x, .slice true 0), (.y, .slice true 1), (.y, .slice true 1), (.z, .slice true 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.x, .slice false 0), (.z, .slice true 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.z, .slice true 0), (.y, .slice true 1)],
  [(.y, .slice true 1), (.z, .slice false 0), (.y, .slice true 1), (.z, .slice true 0)],
  [(.z, .slice false 0), (.x, .slice false 1), (.x, .slice false 1), (.y, .slice true 1)],
  [(.x, .slice true 0), (.x, .slice true 0), (.y, .slice true 1), (.y, .slice true 1),
    (.z, .slice true 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.x, .slice false 0), (.x, .slice false 0),
    (.z, .slice true 0)],
  [(.y, .slice true 1), (.z, .slice false 0), (.x, .slice false 1), (.y, .slice true 1),
    (.z, .slice true 0)],
  [(.y, .slice true 1), (.z, .slice false 0), (.y, .slice true 1), (.z, .slice true 0),
    (.z, .slice false 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.x, .slice true 0), (.y, .slice true 1),
    (.y, .slice true 1), (.z, .slice true 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.y, .slice false 1), (.z, .slice false 0),
    (.x, .slice false 1), (.x, .slice false 1)],
  [(.x, .slice true 0), (.y, .slice true 1), (.y, .slice true 1), (.z, .slice true 0),
    (.z, .slice true 1), (.y, .slice true 0)],
  [(.y, .slice true 1), (.x, .slice true 0), (.y, .slice true 1), (.x, .slice false 0),
    (.z, .slice true 0), (.z, .slice true 1)],
  [(.y, .slice true 1), (.y, .slice true 1), (.x, .slice false 0), (.x, .slice false 0),
    (.x, .slice false 0), (.z, .slice true 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.x, .slice false 0), (.x, .slice false 0),
    (.y, .slice false 1), (.z, .slice true 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.x, .slice false 0), (.x, .slice false 0),
    (.z, .slice true 0), (.y, .slice false 1)],
  [(.x, .slice true 0), (.x, .slice true 0), (.x, .slice true 0), (.y, .slice true 1),
    (.y, .slice true 1), (.z, .slice true 0), (.z, .slice false 1)],
  [(.y, .slice true 1), (.x, .slice true 0), (.y, .slice true 1), (.x, .slice false 0),
    (.z, .slice true 0), (.z, .slice true 1), (.y, .slice false 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.x, .slice false 0), (.x, .slice false 0),
    (.x, .slice false 0), (.z, .slice true 0), (.z, .slice false 1)],
  [(.y, .slice true 1), (.z, .slice false 0), (.x, .slice false 1), (.x, .slice false 1),
    (.x, .slice false 1), (.y, .slice true 1), (.z, .slice true 0)]]

/-- Conjugating slice words for the cluster of `(2, 1, +∞)`. -/
def negWords : List (List (Axis × Layer (Fin 2))) := [[(.x, .slice true 0), (.y, .slice true 1),
    (.z, .slice true 1), (.y, .slice true 0)],
  [(.x, .slice true 0), (.y, .slice false 1), (.z, .slice false 0), (.x, .slice true 1)],
  [(.y, .slice true 1), (.y, .slice true 1), (.z, .slice true 1), (.y, .slice true 0)],
  [(.y, .slice true 1), (.z, .slice false 0), (.z, .slice true 1), (.y, .slice true 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.y, .slice false 1), (.z, .slice false 0),
    (.x, .slice true 1)],
  [(.x, .slice true 0), (.y, .slice true 1), (.y, .slice false 1), (.z, .slice true 1),
    (.y, .slice true 0)],
  [(.x, .slice true 0), (.y, .slice false 1), (.z, .slice false 0), (.x, .slice true 1),
    (.x, .slice false 1)],
  [(.x, .slice true 0), (.y, .slice false 1), (.z, .slice false 0), (.z, .slice true 1),
    (.y, .slice true 0)],
  [(.x, .slice true 0), (.z, .slice false 0), (.x, .slice false 1), (.y, .slice true 0),
    (.y, .slice true 0)],
  [(.y, .slice true 1), (.x, .slice false 0), (.y, .slice true 1), (.z, .slice true 1),
    (.y, .slice true 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.z, .slice true 0), (.z, .slice true 1),
    (.y, .slice true 0)],
  [(.y, .slice true 1), (.z, .slice false 0), (.z, .slice true 1), (.x, .slice false 0),
    (.y, .slice true 0)],
  [(.z, .slice false 0), (.x, .slice false 1), (.z, .slice true 1), (.x, .slice true 0),
    (.y, .slice true 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.y, .slice false 1), (.z, .slice false 0),
    (.x, .slice true 1), (.z, .slice false 1)],
  [(.x, .slice true 0), (.y, .slice true 1), (.y, .slice false 1), (.y, .slice false 1),
    (.z, .slice true 1), (.y, .slice true 0)],
  [(.y, .slice true 1), (.x, .slice false 0), (.y, .slice true 1), (.z, .slice true 1),
    (.y, .slice true 0), (.y, .slice false 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.z, .slice true 0), (.x, .slice false 1),
    (.z, .slice true 1), (.y, .slice true 0)],
  [(.y, .slice true 1), (.y, .slice true 1), (.z, .slice true 0), (.z, .slice true 0),
    (.z, .slice true 1), (.y, .slice true 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.y, .slice false 1), (.z, .slice false 0),
    (.x, .slice true 1), (.z, .slice false 1), (.z, .slice false 1)],
  [(.x, .slice true 0), (.y, .slice false 1), (.z, .slice false 0), (.x, .slice true 1),
    (.x, .slice true 1), (.z, .slice true 1), (.y, .slice true 0)],
  [(.y, .slice true 1), (.x, .slice false 0), (.y, .slice true 1), (.z, .slice true 1),
    (.y, .slice true 0), (.y, .slice false 0), (.y, .slice false 0)]]

/-- Words reaching every cell from a representative of its cluster. -/
def reachWords : List (List (Axis × Layer (Fin 2))) := [[],
  [(.x, .slice true 0)],
  [(.y, .center)],
  [(.z, .face true)],
  [(.x, .slice true 0), (.x, .slice true 0)],
  [(.x, .slice true 0), (.y, .face false)],
  [(.x, .slice true 0), (.z, .center)],
  [(.y, .center), (.y, .center)],
  [(.y, .center), (.z, .slice false 0)],
  [(.z, .face true), (.x, .center)],
  [(.z, .face true), (.z, .face true)],
  [(.x, .slice true 0), (.x, .slice true 0), (.x, .slice true 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.y, .center)],
  [(.x, .slice true 0), (.x, .slice true 0), (.z, .face false)],
  [(.x, .slice true 0), (.y, .face false), (.y, .face false)],
  [(.x, .slice true 0), (.z, .center), (.x, .face true)],
  [(.x, .slice true 0), (.z, .center), (.z, .center)],
  [(.y, .center), (.y, .center), (.y, .center)],
  [(.y, .center), (.y, .center), (.z, .face false)],
  [(.z, .face true), (.z, .face true), (.z, .face true)],
  [(.x, .slice true 0), (.x, .slice true 0), (.x, .slice true 0), (.z, .center)],
  [(.x, .slice true 0), (.x, .slice true 0), (.z, .face false), (.x, .center)],
  [(.x, .slice true 0), (.y, .face false), (.y, .face false), (.z, .center)],
  [(.x, .slice true 0), (.z, .center), (.z, .center), (.z, .center)],
  [(.x, .slice true 1)],
  [(.x, .slice true 1), (.x, .slice true 1)],
  [(.x, .slice true 1), (.y, .face false)],
  [(.x, .slice true 1), (.z, .center)],
  [(.y, .center), (.z, .slice false 1)],
  [(.x, .slice true 1), (.x, .slice true 1), (.x, .slice true 1)],
  [(.x, .slice true 1), (.x, .slice true 1), (.y, .center)],
  [(.x, .slice true 1), (.x, .slice true 1), (.z, .face false)],
  [(.x, .slice true 1), (.y, .face false), (.y, .face false)],
  [(.x, .slice true 1), (.z, .center), (.x, .face true)],
  [(.x, .slice true 1), (.z, .center), (.z, .center)],
  [(.x, .slice true 1), (.x, .slice true 1), (.x, .slice true 1), (.z, .center)],
  [(.x, .slice true 1), (.x, .slice true 1), (.z, .face false), (.x, .center)],
  [(.x, .slice true 1), (.y, .face false), (.y, .face false), (.z, .center)],
  [(.x, .slice true 1), (.z, .center), (.z, .center), (.z, .center)],
  [(.y, .slice true 0)],
  [(.x, .slice true 0), (.z, .slice true 0)],
  [(.y, .slice true 0), (.y, .slice true 0)],
  [(.y, .slice true 0), (.z, .slice false 0)],
  [(.z, .face true), (.x, .slice false 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.y, .slice false 0)],
  [(.x, .slice true 0), (.z, .slice true 0), (.x, .face true)],
  [(.x, .slice true 0), (.z, .slice true 0), (.z, .slice true 0)],
  [(.y, .slice true 0), (.y, .slice true 0), (.y, .slice true 0)],
  [(.y, .slice true 0), (.y, .slice true 0), (.z, .face false)],
  [(.x, .slice true 0), (.x, .slice true 0), (.x, .slice true 0), (.z, .slice false 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.z, .face false), (.x, .slice true 0)],
  [(.x, .slice true 0), (.y, .face false), (.y, .face false), (.z, .slice false 0)],
  [(.x, .slice true 0), (.z, .slice true 0), (.z, .slice true 0), (.z, .slice true 0)],
  [(.y, .slice true 1)],
  [(.x, .slice true 1), (.z, .slice true 1)],
  [(.y, .slice true 1), (.y, .slice true 1)],
  [(.y, .slice true 1), (.z, .slice false 1)],
  [(.z, .face true), (.x, .slice false 1)],
  [(.x, .slice true 1), (.x, .slice true 1), (.y, .slice false 1)],
  [(.x, .slice true 1), (.z, .slice true 1), (.x, .face true)],
  [(.x, .slice true 1), (.z, .slice true 1), (.z, .slice true 1)],
  [(.y, .slice true 1), (.y, .slice true 1), (.y, .slice true 1)],
  [(.y, .slice true 1), (.y, .slice true 1), (.z, .face false)],
  [(.x, .slice true 1), (.x, .slice true 1), (.x, .slice true 1), (.z, .slice false 1)],
  [(.x, .slice true 1), (.x, .slice true 1), (.z, .face false), (.x, .slice true 1)],
  [(.x, .slice true 1), (.y, .face false), (.y, .face false), (.z, .slice false 1)],
  [(.x, .slice true 1), (.z, .slice true 1), (.z, .slice true 1), (.z, .slice true 1)],
  [(.x, .slice true 0), (.z, .slice true 1)],
  [(.y, .slice true 1), (.z, .slice false 0)],
  [(.x, .slice true 0), (.x, .slice true 0), (.y, .slice false 1)],
  [(.x, .slice true 0), (.z, .slice true 1), (.x, .face true)],
  [(.x, .slice true 0), (.z, .slice true 1), (.z, .slice true 1)],
  [(.x, .slice true 0), (.x, .slice true 0), (.x, .slice true 0), (.z, .slice false 1)],
  [(.x, .slice true 0), (.x, .slice true 0), (.z, .face false), (.x, .slice true 1)],
  [(.x, .slice true 0), (.y, .face false), (.y, .face false), (.z, .slice false 1)],
  [(.x, .slice true 0), (.z, .slice true 1), (.z, .slice true 1), (.z, .slice true 1)],
  [(.x, .slice true 1), (.z, .slice true 0)],
  [(.y, .slice true 0), (.z, .slice false 1)],
  [(.x, .slice true 1), (.x, .slice true 1), (.y, .slice false 0)],
  [(.x, .slice true 1), (.z, .slice true 0), (.x, .face true)],
  [(.x, .slice true 1), (.z, .slice true 0), (.z, .slice true 0)],
  [(.x, .slice true 1), (.x, .slice true 1), (.x, .slice true 1), (.z, .slice false 0)],
  [(.x, .slice true 1), (.x, .slice true 1), (.z, .face false), (.x, .slice true 0)],
  [(.x, .slice true 1), (.y, .face false), (.y, .face false), (.z, .slice false 0)],
  [(.x, .slice true 1), (.z, .slice true 0), (.z, .slice true 0), (.z, .slice true 0)]]

/-! ### Finite checks in the small cubes with `L = Fin 1` and `L = Fin 2` -/

/-- A numerical code of the layers. -/
def Layer.code {n : ℕ} : Layer (Fin n) → ℕ
  | .center => 0
  | .slice _ j => 1 + 4 * j.val
  | .face _ => 20

/-- The sign of a layer. -/
def Layer.sgn {n : ℕ} : Layer (Fin n) → Bool
  | .center => true
  | .slice s _ => s
  | .face s => s

/-- A label of the clusters of the small cubes: `20` center, `21` and `25` cross clusters, `22` and
`30` diagonal clusters, `26` and `126` the two clusters of type `(±1, ±2)`. -/
def lab {n : ℕ} (p : Point (Fin n)) : ℕ :=
  let a := p.x.code
  let b := p.y.code
  let c := p.z.code
  if a + b + c = 26 then
    if ((p.x.sgn ^^ (p.y.sgn ^^ p.z.sgn)) ^^
      (decide (a < b) ^^ (decide (b < c) ^^ decide (a < c)))) = true then 126 else 26
  else a + b + c

theorem lab_st_one : ∀ (l : Axis × Layer (Fin 1)) (p : Point (Fin 1)), p.IsCell →
    lab (st l p) = lab p := by decide +kernel

theorem lab_st_two : ∀ (l : Axis × Layer (Fin 2)) (p : Point (Fin 2)), p.IsCell →
    lab (st l p) = lab p := by decide +kernel

/-- `w` acts on the cells as the three-cycle `a ↦ b ↦ c ↦ a`. -/
def IsCyc {n : ℕ} (w : List (Axis × Layer (Fin n))) (a b c : Point (Fin n)) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ∀ p : Point (Fin n), p.IsCell →
    ev w p = if p = a then b else if p = b then c else if p = c then a else p

instance {n : ℕ} (w : List (Axis × Layer (Fin n))) (a b c : Point (Fin n)) :
    Decidable (IsCyc w a b c) := by unfold IsCyc; infer_instance

/-- first cell of the basic three-cycle in the diagonal cluster -/
def dA : Cell (Fin 1) := ⟨⟨.slice true 0, .slice false 0, .face true⟩, by decide⟩
/-- second cell -/
def dB : Cell (Fin 1) := ⟨⟨.slice false 0, .slice false 0, .face true⟩, by decide⟩
/-- third cell -/
def dC : Cell (Fin 1) := ⟨⟨.slice true 0, .face true, .slice true 0⟩, by decide⟩
/-- first cell of the basic three-cycle in the cross cluster -/
def cA : Cell (Fin 1) := ⟨⟨.center, .slice true 0, .face false⟩, by decide⟩
/-- second cell -/
def cB : Cell (Fin 1) := ⟨⟨.center, .face true, .slice true 0⟩, by decide⟩
/-- third cell -/
def cC : Cell (Fin 1) := ⟨⟨.face false, .slice true 0, .center⟩, by decide⟩
/-- first cell of the basic three-cycle in the cluster of `(1, 2, +∞)` -/
def pA : Cell (Fin 2) := ⟨⟨.slice true 0, .slice true 1, .face true⟩, by decide⟩
/-- second cell -/
def pB : Cell (Fin 2) := ⟨⟨.face true, .slice true 0, .slice true 1⟩, by decide⟩
/-- third cell -/
def pC : Cell (Fin 2) := ⟨⟨.slice false 1, .face false, .slice true 0⟩, by decide⟩
/-- first cell of the basic three-cycle in the cluster of `(2, 1, +∞)` -/
def nA : Cell (Fin 2) := ⟨⟨.slice true 0, .slice true 1, .face false⟩, by decide⟩
/-- second cell -/
def nB : Cell (Fin 2) := ⟨⟨.face false, .slice true 1, .slice false 0⟩, by decide⟩
/-- third cell -/
def nC : Cell (Fin 2) := ⟨⟨.slice true 1, .slice true 0, .face true⟩, by decide⟩

/-- commutator giving the diagonal three-cycle -/
def dW : List (Axis × Layer (Fin 1)) :=
  commW [(.x, .slice true 0)] (conjW [(.y, .face true)] [(.x, .slice false 0)])
/-- commutator giving the cross three-cycle -/
def cW : List (Axis × Layer (Fin 1)) :=
  commW (conjW [(.x, .center)] [(.y, .slice true 0)])
    (conjW [(.z, .center), (.y, .face true)] [(.y, .slice true 0)])
/-- basic commutator of slice twists -/
def sW : List (Axis × Layer (Fin 2)) := commW [(.x, .slice true 0)] [(.y, .slice true 1)]
/-- second commutator of slice twists -/
def pV : List (Axis × Layer (Fin 2)) := commW [(.y, .slice true 0)] [(.x, .slice false 1)]
/-- third commutator of slice twists -/
def nV : List (Axis × Layer (Fin 2)) := commW [(.z, .slice false 0)] [(.x, .slice true 1)]
/-- word of the three-cycle in the cluster of `(1, 2, +∞)` -/
def pW : List (Axis × Layer (Fin 2)) := commW pV (conjW [(.x, .face true)] sW)
/-- word of the three-cycle in the cluster of `(2, 1, +∞)` -/
def nW : List (Axis × Layer (Fin 2)) := commW nV (conjW [(.x, .face true)] sW)

theorem dW_cyc : IsCyc dW dA.1 dB.1 dC.1 := by decide +kernel
theorem cW_cyc : IsCyc cW cA.1 cB.1 cC.1 := by decide +kernel
theorem pW_cyc : IsCyc pW pA.1 pB.1 pC.1 := by decide +kernel
theorem nW_cyc : IsCyc nW nA.1 nB.1 nC.1 := by decide +kernel

theorem diag_words : ∀ p : Point (Fin 1), p.IsCell → lab p = 22 → p ≠ dA.1 → p ≠ dB.1 →
    ∃ w ∈ diagWords, ev w dA.1 = dA.1 ∧ ev w dB.1 = dB.1 ∧ ev w dC.1 = p := by decide +kernel
theorem cross_words : ∀ p : Point (Fin 1), p.IsCell → lab p = 21 → p ≠ cA.1 → p ≠ cB.1 →
    ∃ w ∈ crossWords, ev w cA.1 = cA.1 ∧ ev w cB.1 = cB.1 ∧ ev w cC.1 = p := by decide +kernel

/-- the letters which are slice twists -/
def IsSliceLetter {n : ℕ} (l : Axis × Layer (Fin n)) : Prop := l.2 ≠ .center ∧ l.2.isFace = false

instance {n : ℕ} (l : Axis × Layer (Fin n)) : Decidable (IsSliceLetter l) := by
  unfold IsSliceLetter; infer_instance

theorem pos_words : ∀ p : Point (Fin 2), p.IsCell → lab p = lab pA.1 → p ≠ pA.1 → p ≠ pB.1 →
    p ≠ pC.1 → ∃ w ∈ posWords, (∀ l ∈ w, IsSliceLetter l) ∧ ev (conjW w sW) pA.1 = pA.1 ∧
      ev (conjW w sW) pB.1 = pB.1 ∧ ev (conjW w sW) pC.1 = p := by decide +kernel
theorem neg_words : ∀ p : Point (Fin 2), p.IsCell → lab p = lab nA.1 → p ≠ nA.1 → p ≠ nB.1 →
    p ≠ nC.1 → ∃ w ∈ negWords, (∀ l ∈ w, IsSliceLetter l) ∧ ev (conjW w sW) nA.1 = nA.1 ∧
      ev (conjW w sW) nB.1 = nB.1 ∧ ev (conjW w sW) nC.1 = p := by decide +kernel

theorem lab_one : ∀ p : Point (Fin 1), p.IsCell → lab p = 20 ∨ lab p = 21 ∨ lab p = 22 := by
  decide +kernel
theorem lab_center_one : ∀ p : Point (Fin 1), p.IsCell → lab p = 20 →
    (p.x = .center ∧ p.y = .center) ∨ (p.y = .center ∧ p.z = .center) ∨
    (p.x = .center ∧ p.z = .center) := by decide +kernel

theorem lab_two : ∀ p : Point (Fin 2), p.IsCell → lab p ≠ lab pA.1 → lab p ≠ lab nA.1 →
    ∃ (j : Fin 2) (q : Point (Fin 1)), q.IsCell ∧ q.map (fun _ => j) = p := by decide +kernel
theorem lab_center_two : ∀ p : Point (Fin 2), p.IsCell →
    ((p.x = .center ∧ p.y = .center) ∨ (p.y = .center ∧ p.z = .center) ∨
    (p.x = .center ∧ p.z = .center)) → lab p ≠ lab pA.1 ∧ lab p ≠ lab nA.1 := by decide +kernel

/-- a representative of the cluster with a given label -/
def labRep (n : ℕ) : Point (Fin 2) :=
  if n = 21 then ⟨.slice true 0, .center, .face true⟩
  else if n = 25 then ⟨.slice true 1, .center, .face true⟩
  else if n = 22 then ⟨.slice true 0, .slice true 0, .face true⟩
  else if n = 30 then ⟨.slice true 1, .slice true 1, .face true⟩
  else if n = lab pA.1 then ⟨.slice true 0, .slice true 1, .face true⟩
  else ⟨.slice true 1, .slice true 0, .face true⟩

theorem reach_words : ∀ p : Point (Fin 2), p.IsCell → ¬ ((p.x = .center ∧ p.y = .center) ∨
    (p.y = .center ∧ p.z = .center) ∨ (p.x = .center ∧ p.z = .center)) →
    (labRep (lab p)).IsCell ∧ ∃ w ∈ reachWords, ev w (labRep (lab p)) = p := by decide +kernel

instance : Fintype Color :=
  ⟨{.red, .white, .green, .orange, .yellow, .blue}, fun a => by cases a <;> simp⟩

theorem solved_count : ∀ p : Point (Fin 2), p.IsCell → ¬ ((p.x = .center ∧ p.y = .center) ∨
    (p.y = .center ∧ p.z = .center) ∨ (p.x = .center ∧ p.z = .center)) → ∀ γ : Color,
    (Finset.univ.filter fun q : Point (Fin 2) =>
      q.IsCell ∧ lab q = lab p ∧ q.solvedColor = γ).card = 4 := by decide +kernel

theorem center_lab_two : ∀ p : Point (Fin 2), p.IsCell →
    ((p.x = .center ∧ p.y = .center) ∨ (p.y = .center ∧ p.z = .center) ∨
    (p.x = .center ∧ p.z = .center)) → lab p = 20 := by decide +kernel
theorem noncenter_lab_two : ∀ p : Point (Fin 2), p.IsCell →
    ¬ ((p.x = .center ∧ p.y = .center) ∨ (p.y = .center ∧ p.z = .center) ∨
    (p.x = .center ∧ p.z = .center)) → lab p ≠ 20 := by decide +kernel

/-! ### Clusters -/

theorem center_iff_map {M L : Type} (e : M → L) (c : Cell M) :
    IsCenter (c.map e) ↔ IsCenter c := by
  have h : ∀ a : Layer M, a.map e = .center ↔ a = .center := by
    intro a; cases a <;> simp [Layer.map]
  simp only [IsCenter, Cell.map, Point.map, h]

theorem sc_step {L : Type} (i : Axis) (a : Layer L) (c : Cell L) :
    SameCluster c (quarterTurn i a c) := Relation.ReflTransGen.single ⟨i, a, rfl⟩

theorem sc_trans {L : Type} {c d e : Cell L} (h1 : SameCluster c d) (h2 : SameCluster d e) :
    SameCluster c e := Relation.ReflTransGen.trans h1 h2

theorem sc_step_symm {L : Type} (i : Axis) (a : Layer L) (c : Cell L) :
    SameCluster (quarterTurn i a c) c := by
  have h : c = quarterTurn i a (quarterTurn i a (quarterTurn i a (quarterTurn i a c))) := by
    have h1 : (quarterTurn i a)⁻¹ = quarterTurn i a ^ 3 := turn_inv _ _
    have h2 : quarterTurn i a ^ 3 * quarterTurn i a = 1 := by rw [← h1]; simp
    have h3 := congrArg (fun σ : Equiv.Perm (Cell L) => σ c) h2
    simpa [pow_succ] using h3.symm
  conv_rhs => rw [h]
  exact sc_trans (sc_step i a _) (sc_trans (sc_step i a _) (sc_step i a _))

theorem sc_symm {L : Type} {c d : Cell L} (h : SameCluster c d) : SameCluster d c := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    exact sc_trans (sc_step_symm i a _) ih

theorem sc_center {L : Type} {c d : Cell L} (h : SameCluster c d) : IsCenter c → IsCenter d := by
  induction h with
  | refl => exact id
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    intro hc
    have := ih hc
    rename_i b _ _
    by_cases h : b.coord i ∈ ({a} : Set (Layer L))
    · rw [quarterTurn, turn_apply_mem h]
      have hn : ∀ x : Layer L, x.neg = .center ↔ x = .center := by
        intro x; cases x <;> simp [Layer.neg]
      cases i <;> simp only [IsCenter, Cell.rot, Point.rot, hn] at this ⊢ <;> tauto
    · rwa [quarterTurn, turn_apply_not_mem h]

theorem sc_map {M L : Type} (e : M → L) {c d : Cell M} (h : SameCluster c d) :
    SameCluster (c.map e) (d.map e) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    rename_i b _ _
    refine sc_trans ih ?_
    by_cases h : b.coord i = a
    · have h2 : (quarterTurn i a b).map e = quarterTurn i (a.map e) (b.map e) := by
        rw [quarterTurn, turn_apply_mem (by simpa using h), Cell.map_rot, quarterTurn,
          turn_apply_mem (by simp [Cell.coord_map, h])]
      rw [h2]; exact sc_step _ _ _
    · rw [quarterTurn, turn_apply_not_mem (by simpa using h)]
      exact Relation.ReflTransGen.refl

theorem sc_of_map {M L : Type} {e : M → L} (he : Function.Injective e) {c : Cell M} {d : Cell L}
    (h : SameCluster (c.map e) d) : ∃ d', d = d'.map e ∧ SameCluster c d' := by
  induction h with
  | refl => exact ⟨c, rfl, Relation.ReflTransGen.refl⟩
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    obtain ⟨b, rfl, hb⟩ := ih
    by_cases h : (b.map e).coord i = a
    · refine ⟨quarterTurn i (b.coord i) b, ?_, sc_trans hb (sc_step _ _ _)⟩
      rw [quarterTurn, turn_apply_mem (by simpa using h), quarterTurn,
        turn_apply_mem (by simp), Cell.map_rot]
    · refine ⟨b, ?_, hb⟩
      rw [quarterTurn, turn_apply_not_mem (by simpa using h)]

/-- Colour counts in clusters are preserved by restriction. -/
theorem count_pull {M L : Type} {e : M → L} (he : Function.Injective e) (f : Config L)
    (c : Cell M) (γ : Color) :
    {d | SameCluster c d ∧ pull e f d = some γ}.ncard =
      {d | SameCluster (c.map e) d ∧ f d = some γ}.ncard := by
  rw [← Set.ncard_image_of_injective _ (Cell.map_injective he)]
  congr 1
  ext d
  constructor
  · rintro ⟨d', ⟨h1, h2⟩, rfl⟩; exact ⟨sc_map e h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨d', rfl, h3⟩ := sc_of_map he h1
    exact ⟨d', ⟨h3, h2⟩, rfl⟩

theorem sc_lab_one {c d : Cell (Fin 1)} (h : SameCluster c d) : lab d.1 = lab c.1 := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    rename_i b _ _
    rw [← ih, quarterTurn_val (i, a) b, lab_st_one _ _ b.2]

theorem sc_lab_two {c d : Cell (Fin 2)} (h : SameCluster c d) : lab d.1 = lab c.1 := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    rename_i b _ _
    rw [← ih, quarterTurn_val (i, a) b, lab_st_two _ _ b.2]

theorem sc_wp {M : Type} (w : List (Axis × Layer M)) (c : Cell M) : SameCluster c (wp w c) := by
  induction w generalizing c with
  | nil => exact Relation.ReflTransGen.refl
  | cons l w ih => exact sc_trans (sc_step l.1 l.2 c) (ih _)

theorem sc_of_lab_two {c d : Cell (Fin 2)} (hc : ¬ IsCenter c) (hd : ¬ IsCenter d)
    (h : lab d.1 = lab c.1) : SameCluster c d := by
  obtain ⟨h1, w, -, hw⟩ := reach_words c.1 c.2 hc
  obtain ⟨-, w', -, hw'⟩ := reach_words d.1 d.2 hd
  have e1 : wp w ⟨_, h1⟩ = c := Subtype.ext (by rw [wp_val]; exact hw)
  have e2 : wp w' ⟨_, h1⟩ = d := Subtype.ext (by rw [wp_val, ← h]; exact hw')
  exact sc_trans (sc_symm (e1 ▸ sc_wp w _)) (e2 ▸ sc_wp w' _)

theorem solved_count_two (c : Cell (Fin 2)) (hc : ¬ IsCenter c) (γ : Color) :
    {d | SameCluster c d ∧ solved (Fin 2) d = some γ}.ncard = 4 := by
  classical
  rw [← solved_count c.1 c.2 hc γ, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
    solved, Option.some.injEq]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, rfl⟩; exact ⟨d.2, sc_lab_two h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨p, h1⟩, ⟨?_, h3⟩, rfl⟩
    by_cases hd : IsCenter (⟨p, h1⟩ : Cell (Fin 2))
    · -- a center cell has another label
      exfalso
      have h4 := center_lab_two p h1 hd
      have h5 := noncenter_lab_two c.1 c.2 hc
      omega
    · exact sc_of_lab_two hc hd h2

/-! ### Colourings with equal counts differ by three-cycles -/

theorem act_count {M : Type} (σ : Equiv.Perm (Cell M)) (hσ : ∀ d, SameCluster d (σ d))
    (f : Config M) (x : Cell M) (γ : Color) :
    {d | SameCluster x d ∧ act σ f d = some γ}.ncard =
      {d | SameCluster x d ∧ f d = some γ}.ncard := by
  rw [← Set.ncard_image_of_injective {d | SameCluster x d ∧ f d = some γ} σ.injective]
  congr 1
  ext d
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨σ⁻¹ d, ⟨sc_trans h1 (sc_symm ?_), h2⟩, by simp⟩
    simpa using hσ (σ⁻¹ d)
  · rintro ⟨d', ⟨h1, h2⟩, rfl⟩
    exact ⟨sc_trans h1 (hσ d'), by simpa [act] using h2⟩

theorem balance {M : Type} [Finite (Cell M)] (R : Subgroup (Equiv.Perm (Cell M)))
    (mov : Cell M → Prop)
    (hcyc : ∀ x y z, mov x → SameCluster x y → SameCluster x z → x ≠ y → y ≠ z → x ≠ z →
      cyc3 x y z ∈ R)
    (hmov : ∀ x y, SameCluster x y → mov x → mov y)
    (g : Config M) (hg : IsLegal g)
    (hgc : ∀ x, mov x → ∀ γ, {d | SameCluster x d ∧ g d = some γ}.ncard = 4) :
    ∀ (n : ℕ) (f : Config M), {x | f x ≠ g x}.ncard ≤ n → IsLegal f →
      (∀ x, mov x → ∀ γ, {d | SameCluster x d ∧ f d = some γ}.ncard = 4) →
      (∀ x, ¬ mov x → f x = g x) → ∃ σ ∈ R, g = act σ f := by
  classical
  intro n
  induction n with
  | zero =>
    intro f hf _ _ _
    refine ⟨1, R.one_mem, ?_⟩
    have h1 : {x | f x ≠ g x} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hf)
    funext x
    rw [act_one]
    by_contra h
    have : x ∈ {x | f x ≠ g x} := fun h2 => h h2.symm
    rw [h1] at this; exact this
  | succ n ih =>
    intro f hf hfl hfc hag
    by_cases hall : ∀ x, f x = g x
    · exact ⟨1, R.one_mem, by funext x; rw [act_one, hall]⟩
    push Not at hall
    obtain ⟨p, hp⟩ := hall
    have hpm : mov p := by by_contra h; exact hp (hag p h)
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (hg p)
    obtain ⟨δ, hδ⟩ := Option.ne_none_iff_exists'.1 (hfl p)
    have hγδ : γ ≠ δ := fun h => hp (by rw [hγ, hδ, h])
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ : ∃ q ∈ {d | SameCluster p d ∧ f d = some γ},
        q ∉ {d | SameCluster p d ∧ g d = some γ} := by
      by_contra hcon
      push Not at hcon
      have hsub : {d | SameCluster p d ∧ f d = some γ} ⊆ {d | SameCluster p d ∧ g d = some γ} :=
        hcon
      have heq := Set.eq_of_subset_of_ncard_le hsub
        (by rw [hfc p hpm, hgc p hpm]) (Set.toFinite _)
      have : p ∈ {d | SameCluster p d ∧ f d = some γ} := by
        rw [heq]; exact ⟨Relation.ReflTransGen.refl, hγ⟩
      exact hγδ (by simpa [hδ] using this.2.symm)
    have hq3 : g q ≠ some γ := fun h => hq3 ⟨hq1, h⟩
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ : ∃ r ∈ {d | SameCluster p d ∧ f d = some δ}, r ≠ p := by
      apply Set.exists_ne_of_one_lt_ncard
      rw [hfc p hpm]; norm_num
    have hpq : p ≠ q := by rintro rfl; exact hq3 hγ
    have hrq : r ≠ q := by
      rintro rfl; rw [hq2] at hr2; exact hγδ (by simpa using hr2)
    have hσ : cyc3 p q r ∈ R := hcyc p q r hpm hq1 hr1 hpq hrq.symm hr3.symm
    set τ := cyc3 p q r with hτ
    have hτa : ∀ a, τ a = if a = p then q else if a = q then r else if a = r then p else a :=
      cyc3_apply hpq hrq.symm hr3.symm
    have hτsc : ∀ d, SameCluster d (τ d) := by
      intro d
      rw [hτa]
      split_ifs with h1 h2 h3
      · subst h1; exact hq1
      · subst h2; exact sc_trans (sc_symm hq1) hr1
      · subst h3; exact sc_symm hr1
      · exact Relation.ReflTransGen.refl
    have hval : ∀ a, act τ⁻¹ f a = f (τ a) := fun a => by simp [act]
    have hinvsc : ∀ d, SameCluster d (τ⁻¹ d) := fun d => by
      have := hτsc (τ⁻¹ d)
      rw [Equiv.Perm.apply_inv_self] at this
      exact sc_symm this
    obtain ⟨σ, hσR, hσ2⟩ := ih (act τ⁻¹ f) ?_ ?_ ?_ ?_
    · exact ⟨σ * τ⁻¹, R.mul_mem hσR (R.inv_mem hσ), by rw [act_mul, hσ2]⟩
    · have hss : {x | act τ⁻¹ f x ≠ g x} ⊂ {x | f x ≠ g x} := by
        rw [Set.ssubset_iff_of_subset]
        · refine ⟨p, hp, ?_⟩
          simp only [Set.mem_ofPred_eq, not_not]
          rw [hval, hτa, ite_eq_left rfl, hq2, hγ]
        · intro x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [hval, hτa] at hx
          split_ifs at hx with h1 h2 h3
          · subst h1; exact hp
          · subst h2; rw [hq2]; exact hq3.symm
          · subst h3; rw [hδ] at hx; rwa [hr2]
          · exact hx
      have := Set.ncard_lt_ncard hss (Set.toFinite _)
      omega
    · intro c; rw [hval]; exact hfl _
    · intro x hx γ'; rw [act_count _ hinvsc]; exact hfc x hx γ'
    · intro x hx
      have h1 : x ≠ p := fun h => hx (h ▸ hpm)
      have h2 : x ≠ q := fun h => hx (h ▸ hmov _ _ hq1 hpm)
      have h3 : x ≠ r := fun h => hx (h ▸ hmov _ _ hr1 hpm)
      rw [hval, hτa]; simp only [h1, h2, h3, ite_false]; exact hag x hx

instance {M : Type} [Finite M] : Finite (Layer M) := by
  classical
  cases nonempty_fintype M
  infer_instance

instance {M : Type} [Finite M] : Finite (Cell M) := by
  classical
  cases nonempty_fintype M
  infer_instance
end Swarm
