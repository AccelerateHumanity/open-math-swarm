import Mathlib

namespace Swarm

open scoped Matrix

/-- A presentation of a finite-dimensional `k`-algebra `L` as a bound path algebra `kQ/I`
with `I` admissible, expressed inside `L`: `V` is the vertex set, `arr i j` the set of arrows
from `i` to `j`, `e i` the image of the trivial path at `i`, `a x` the image of the arrow `x`.
The conditions say that the `e i` are nonzero orthogonal idempotents with sum `1`, that
`L / rad L` has dimension `|V|`, and that the arrows `i ⟶ j` lie in `e j * rad L * e i` and
induce a basis of `e j (rad L / rad² L) e i`. (Paths are composed from right to left.) -/
structure Presentation (k L : Type) [Field k] [Ring L] [Algebra k L] where
  V : Type
  [fintypeV : Fintype V]
  arr : V → V → Type
  [fintypeArr : ∀ i j, Fintype (arr i j)]
  e : V → L
  a : ∀ {i j : V}, arr i j → L
  e_ne : ∀ i, e i ≠ 0
  e_idem : ∀ i, e i * e i = e i
  e_orth : ∀ i j, i ≠ j → e i * e j = 0
  e_sum : ∑ i, e i = 1
  split : Module.finrank k (L ⧸ Ring.jacobson L) = Fintype.card V
  a_mem : ∀ {i j : V} (x : arr i j), a x ∈ Ring.jacobson L ∧ e j * a x * e i = a x
  a_indep : ∀ (i j : V) (c : arr i j → k),
    ∑ x, c x • a x ∈ (Ring.jacobson L) ^ 2 → c = 0
  a_span : ∀ (i j : V) (r : L), r ∈ Ring.jacobson L →
    ∃ c : arr i j → k, e j * r * e i - ∑ x, c x • a x ∈ (Ring.jacobson L) ^ 2

attribute [instance] Presentation.fintypeV Presentation.fintypeArr

/-- The two conditions of BHK, Definition 3.1, for a given presentation: at most two arrows
start and at most two end at each vertex, and every arrow `x` has at most one arrow `y` with
`y x ≠ 0` and at most one arrow `z` with `x z ≠ 0`. -/
def Presentation.IsSpecialBiserial {k L : Type} [Field k] [Ring L] [Algebra k L]
    (P : Presentation k L) : Prop :=
  (∀ i, Fintype.card (Σ j, P.arr i j) ≤ 2) ∧ (∀ j, Fintype.card (Σ i, P.arr i j) ≤ 2) ∧
  (∀ (i j : P.V) (x : P.arr i j) (y y' : Σ l, P.arr j l),
    P.a y.2 * P.a x ≠ 0 → P.a y'.2 * P.a x ≠ 0 → y = y') ∧
  (∀ (i j : P.V) (x : P.arr i j) (z z' : Σ l, P.arr l i),
    P.a x * P.a z.2 ≠ 0 → P.a x * P.a z'.2 ≠ 0 → z = z')

/-- `L` is special biserial if some presentation of `L` satisfies Definition 3.1. -/
def SpecialBiserial (k L : Type) [Field k] [Ring L] [Algebra k L] : Prop :=
  ∃ P : Presentation k L, P.IsSpecialBiserial

/-- A nonzero module that is not an internal direct sum of two nonzero submodules. -/
def Indecomposable (L M : Type) [Ring L] [AddCommGroup M] [Module L M] : Prop :=
  Nontrivial M ∧ ∀ A B : Submodule L M, IsCompl A B → A = ⊥ ∨ B = ⊥

/-- A finite complete irredundant list of the finitely generated indecomposable left
`L`-modules; `L` is representation-finite iff such a list exists. -/
structure IndecList (k L : Type) [Field k] [Ring L] [Algebra k L] where
  I : Type
  [fintypeI : Fintype I]
  [decI : DecidableEq I]
  M : I → Type
  [acg : ∀ i, AddCommGroup (M i)]
  [modk : ∀ i, Module k (M i)]
  [modL : ∀ i, Module L (M i)]
  [tower : ∀ i, IsScalarTower k L (M i)]
  finite : ∀ i, Module.Finite L (M i)
  indec : ∀ i, Indecomposable L (M i)
  irredundant : ∀ i j, Nonempty (M i ≃ₗ[L] M j) → i = j
  complete : ∀ (N : Type) [AddCommGroup N] [Module L N], Module.Finite L N →
    Indecomposable L N → ∃ i, Nonempty (N ≃ₗ[L] M i)

attribute [instance] IndecList.fintypeI IndecList.decI IndecList.acg IndecList.modk
  IndecList.modL IndecList.tower

/-- The similarity matrix `(dim_k Hom_L(M i, M j))` of the category of indecomposables. -/
noncomputable def IndecList.simMatrix {k L : Type} [Field k] [Ring L] [Algebra k L]
    (D : IndecList k L) : Matrix D.I D.I ℚ :=
  fun i j => (Module.finrank k (D.M i →ₗ[L] D.M j) : ℚ)

/-- Conjecture A of Børve, Horiatakis and Kalck, *Magnitude of module categories*,
arXiv:2607.07555, over an arbitrary field `k`: for a representation-finite bound path algebra
`L` of rank `n`, the similarity matrix of the indecomposables is invertible, its magnitude
(sum of the entries of the inverse) is at least `n`, and it equals `n` iff `L` is special
biserial. -/
def Statement : Prop :=
  ∀ (k L : Type) [Field k] [Ring L] [Algebra k L] [Module.Finite k L]
    (P : Presentation k L) (D : IndecList k L),
    IsUnit D.simMatrix ∧
    (Fintype.card P.V : ℚ) ≤ ∑ i, ∑ j, D.simMatrix⁻¹ i j ∧
    (∑ i, ∑ j, D.simMatrix⁻¹ i j = (Fintype.card P.V : ℚ) ↔ SpecialBiserial k L)

/- DRAFT: the statement only. The written proof is in writeup.md. A formal proof needs
almost split sequences, Iyama's radical layer and realization theorems, graded modules, base
change of almost split sequences, and Enomoto's theorem over an algebraically closed field. -/
theorem solution : Statement := by
  sorry

end Swarm
