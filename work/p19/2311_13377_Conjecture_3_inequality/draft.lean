import Mathlib

namespace Swarm

/-- A tournament on `Fin n`: an irreflexive relation such that any two distinct vertices
are joined by exactly one arc. `adj x y` means `x → y` (x dominates y). -/
def IsTournament {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  (∀ x, ¬ adj x x) ∧ (∀ x y, x ≠ y → (adj x y ∨ adj y x)) ∧ (∀ x y, adj x y → ¬ adj y x)

/-- `WalkLen adj k x y`: there is a directed walk with exactly `k` arcs from `x` to `y`. -/
def WalkLen {α : Type*} (adj : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, adj x z ∧ WalkLen adj k z y

/-- Strong connectivity: every vertex can reach every vertex by a directed walk. -/
def IsStrong {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  ∀ x y, Relation.ReflTransGen adj x y

/-- The diameter equals `d`: every directed distance is at most `d`, and some ordered pair
of vertices is at directed distance exactly `d` (no walk of length `< d` joins them). -/
def HasDiameter {n : ℕ} (adj : Fin n → Fin n → Prop) (d : ℕ) : Prop :=
  (∀ x y, ∃ k ≤ d, WalkLen adj k x y) ∧ ∃ x y, ∀ k < d, ¬ WalkLen adj k x y

/-- The number of directed cycles of length `l` (as subgraphs): the number of injective
cyclic sequences `f : Fin l → Fin n` with `f i → f (i+1 mod l)` for all `i`, divided by the
`l` rotations of each cycle. -/
noncomputable def numCycles {n : ℕ} (adj : Fin n → Fin n → Prop) (l : ℕ) : ℕ :=
  by classical exact
    (Finset.univ.filter (fun f : Fin l → Fin n =>
        Function.Injective f ∧ ∀ i, adj (f i) (f (finRotate l i)))).card / l

/-- Savchenko, arXiv:2311.13377, Conjecture 3 (inequality part): if `T` is a strongly
connected tournament of order `n ≥ 4` with diameter `d ≥ 3` and `2h ≤ n - d + 1`, then
`c_{n-h}(T) ≥ C(n-d+1, h)`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), 4 ≤ n → IsTournament adj → IsStrong adj →
    ∀ d h : ℕ, 3 ≤ d → HasDiameter adj d → 2 * h ≤ n - d + 1 →
      Nat.choose (n - d + 1) h ≤ numCycles adj (n - h)

theorem solution : Statement := by
  sorry

end Swarm
