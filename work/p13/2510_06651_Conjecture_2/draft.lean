import Mathlib

namespace Swarm

open MvPolynomial Classical

/-- Edges of the Heegaard graph `G(p,q)` of the lens space `L(p,q)`: the edge `(0,i)` is the
arc of the meridian joining `i` to `i+1`, the edge `(1,i)` is the arc of the other curve joining
`i` to `i+q` (vertices are `ZMod p`, there are `2p` edges, counted as a multigraph). -/
abbrev HEdge (p : ℕ) := Fin 2 × ZMod p

/-- A dart (half-edge) of `G(p,q)`: an edge together with a side (`false` = the end `i`,
`true` = the other end). -/
abbrev HDart (p : ℕ) := HEdge p × Bool

/-- The vertex at which a dart sits. -/
def dartVertex (p : ℕ) (q : ZMod p) (d : HDart p) : ZMod p :=
  match d with
  | ((k, i), b) => if b then (if k = 0 then i + 1 else i + q) else i

/-- The edge involution `α` exchanging the two darts of an edge. -/
def alpha (p : ℕ) (d : HDart p) : HDart p := (d.1, !d.2)

/-- The rotation system of the cellular embedding of `G(p,q)` in the Heegaard torus
(image of the square grid in `ℝ² / {(a,b) : a + q b ≡ 0 mod p}`): around each vertex `v`
the darts appear in the cyclic order east `(0,v)`, north `(1,v)`, west `(0,v-1)`,
south `(1,v-q)`. -/
def rot (p : ℕ) (q : ZMod p) (d : HDart p) : HDart p :=
  let v := dartVertex p q d
  match d with
  | ((0, _), false) => ((1, v), false)
  | ((1, _), false) => ((0, v - 1), true)
  | ((0, _), true) => ((1, v - q), true)
  | ((1, _), true) => ((0, v), false)

/-- The rotation of the ribbon subgraph `G|A`: the next dart in the cyclic order whose
edge lies in `A`. -/
def rotA (p : ℕ) (q : ZMod p) (A : Finset (HEdge p)) (d : HDart p) : HDart p :=
  if (rot p q d).1 ∈ A then rot p q d
  else if (rot p q (rot p q d)).1 ∈ A then rot p q (rot p q d)
  else if (rot p q (rot p q (rot p q d))).1 ∈ A then rot p q (rot p q (rot p q d))
  else d

/-- The face (boundary-walk) permutation of the ribbon subgraph `G|A`. -/
def faceMap (p : ℕ) (q : ZMod p) (A : Finset (HEdge p)) (d : HDart p) : HDart p :=
  rotA p q A (alpha p d)

/-- Number of boundary components `f(A)` of the spanning ribbon subgraph `G|A`: the orbits
of the face permutation on darts of `A` (each orbit of size `m` is counted as `m` darts of
weight `1/m`), plus one boundary circle for each vertex not incident with `A`. -/
noncomputable def boundaryComponents (p : ℕ) [NeZero p] (q : ZMod p) (A : Finset (HEdge p)) : ℚ :=
  (∑ d ∈ (Finset.univ.filter (fun d : HDart p => d.1 ∈ A)),
      (1 : ℚ) / (Function.minimalPeriod (faceMap p q A) d : ℚ)) +
    ((Finset.univ.filter (fun v : ZMod p =>
      ∀ d : HDart p, d.1 ∈ A → dartVertex p q d ≠ v)).card : ℚ)

/-- The spanning subgraph `(ZMod p, A)` as a simple graph (loops and multiplicities do not
affect connectivity). -/
def spanning (p : ℕ) (q : ZMod p) (A : Finset (HEdge p)) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel (fun u v => ∃ e ∈ A,
    (dartVertex p q (e, false) = u ∧ dartVertex p q (e, true) = v))

/-- Number of connected components `k(A)` of the spanning subgraph. -/
noncomputable def numComponents (p : ℕ) (q : ZMod p) (A : Finset (HEdge p)) : ℕ :=
  Nat.card (spanning p q A).ConnectedComponent

/-- Rank `r(A) = |V| - k(A)`. -/
noncomputable def rk (p : ℕ) (q : ZMod p) (A : Finset (HEdge p)) : ℕ :=
  p - numComponents p q A

/-- Nullity `n(A) = |A| - r(A)`. -/
noncomputable def nullity (p : ℕ) (q : ZMod p) (A : Finset (HEdge p)) : ℕ :=
  A.card - rk p q A

/-- The Bollobás–Riordan polynomial (Definition 8 of arXiv:2510.06651) of the Heegaard
graph `G(p,q)`, in the variables `x = X 0`, `y = X 1`, `z = X 2`:
`R = Σ_A (x-1)^{r(G)-r(A)} y^{n(A)} z^{k(A)-f(A)+n(A)} w^{t(A)}`; every `G|A` is orientable,
so `t(A) = 0` and the variable `w` does not occur. The exponent `k - f + n` is `2·genus ≥ 0`. -/
noncomputable def BR (p : ℕ) [NeZero p] (q : ZMod p) : MvPolynomial (Fin 3) ℤ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (HEdge p))),
    (X 0 - 1) ^ (rk p q Finset.univ - rk p q A) * X 1 ^ (nullity p q A) *
      X 2 ^ (Int.toNat (((numComponents p q A : ℤ) + (nullity p q A : ℤ)) -
        ⌊boundaryComponents p q A⌋))

/-- Conjecture 2 of arXiv:2510.06651 (Frías, Gómez-Larrañaga, León-Medina,
Manjarrez-Gutiérrez, "3-manifold polynomials"): the Bollobás–Riordan polynomial of the
Heegaard graph is a complete invariant of lens spaces, i.e. for `p ≥ 3` and `q, q'` units
mod `p`, equal polynomials force `q' ≡ ±q^{±1} (mod p)` (the classification of lens spaces). -/
def Statement : Prop :=
  ∀ (p : ℕ) [NeZero p], 3 ≤ p → ∀ q q' : ZMod p, IsUnit q → IsUnit q' → BR p q = BR p q' →
    q' = q ∨ q' = -q ∨ q' = q⁻¹ ∨ q' = -q⁻¹

theorem solution : Statement := by
  sorry

end Swarm
