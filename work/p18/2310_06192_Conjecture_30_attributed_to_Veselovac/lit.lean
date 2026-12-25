import Mathlib
namespace Swarm

/-- The complete binary tree `T_h` of depth `h`, with vertices numbered in heap order: the vertices are
`0, 1, ..., 2^(h+1) - 2`, the root is `0`, and the two children of `i` are `2i+1` and `2i+2`
(whenever these are smaller than `2^(h+1) - 1`). -/
def completeBinaryTree (h : ℕ) : SimpleGraph (Fin (2 ^ (h + 1) - 1)) :=
  SimpleGraph.fromRel fun u v => (v : ℕ) = 2 * (u : ℕ) + 1 ∨ (v : ℕ) = 2 * (u : ℕ) + 2

/-- A cup stacking move `u ↦ v` on configurations `C : V → ℕ` of cups on the graph `G`: both vertices carry
at least one cup, `dist(u,v) = C(u)`, and all cups of `u` are moved onto `v`. (As `C(u) ≥ 1`, `u ≠ v`.) -/
def Move {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C C' : V → ℕ) : Prop :=
  ∃ u v : V, 1 ≤ C u ∧ 1 ≤ C v ∧ G.dist u v = C u ∧
    C' = Function.update (Function.update C v (C u + C v)) u 0

/-- `G` is `r`-stackable: starting with one cup on every vertex, some finite sequence of moves
brings every cup onto `r`, i.e. leaves all vertices other than `r` empty. -/
def StackableOnto {V : Type*} [DecidableEq V] (G : SimpleGraph V) (r : V) : Prop :=
  ∃ C : V → ℕ, Relation.ReflTransGen (Move G) (fun _ => 1) C ∧ ∀ v, v ≠ r → C v = 0

/-- `G` is stackable: it is `r`-stackable for every vertex `r`. -/
def Stackable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop := ∀ r, StackableOnto G r

/-- Conjecture 30 of Fay, Hurlbert, Tennant, "Cup Stacking in Graphs" (arXiv:2310.06192), attributed there to
Veselovac, exactly as printed: the complete binary tree `T_h` with depth `h` is stackable for all `h ≥ 1`. -/
def Statement : Prop := ∀ h : ℕ, 1 ≤ h → Stackable (completeBinaryTree h)

end Swarm
