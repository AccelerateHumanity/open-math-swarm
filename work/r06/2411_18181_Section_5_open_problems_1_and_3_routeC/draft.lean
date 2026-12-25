import Mathlib

namespace Swarm

open Set

/-- The signature with one unary function symbol. -/
inductive SuccFunc : ℕ → Type
  | succ : SuccFunc 1

/-- The first-order language of the structure `(ℤ, x ↦ x + 1)`. -/
def succLang : FirstOrder.Language.{0, 0} := ⟨SuccFunc, fun _ => Empty⟩

/-- The structure `(ℤ, x ↦ x + 1)`. -/
@[instance_reducible]
def succStructure : succLang.Structure ℤ where
  funMap | .succ => fun x => x 0 + 1
  RelMap := fun r => r.elim

/-- `s ⊆ ℤⁿ` is definable without parameters in `(ℤ, <)` (equivalently `(ℤ, ≤)`). -/
def DefinableInOrder {n : ℕ} (s : Set (Fin n → ℤ)) : Prop :=
  letI := FirstOrder.Language.orderStructure ℤ
  (∅ : Set ℤ).Definable FirstOrder.Language.order s

/-- `s ⊆ ℤⁿ` is definable without parameters in `(ℤ, x ↦ x + 1)`. -/
def DefinableInSucc {n : ℕ} (s : Set (Fin n → ℤ)) : Prop :=
  letI := succStructure
  (∅ : Set ℤ).Definable succLang s

/-- The structure given by `L` on `ℤ` is a reduct of `(ℤ, <)`: everything it defines without
parameters is definable without parameters in `(ℤ, <)`. The family of sets it defines is a
"definability space" of Semenov and Soprunov, and every such space arises in this way. -/
def IsOrderReduct (L : FirstOrder.Language.{0, 0}) [L.Structure ℤ] : Prop :=
  ∀ (n : ℕ) (s : Set (Fin n → ℤ)), (∅ : Set ℤ).Definable L s → DefinableInOrder s

/-- The 1-neighborhood relation `|x - y| = 1`. -/
def neighborhood : Set (Fin 2 → ℤ) := {v | |v 0 - v 1| = 1}

/-- Dichotomy for the lattice of reducts of the order of integers (the meaningful form of open
problem 3 of Semenov and Soprunov, arXiv:2411.18181, Section 5): a reduct of `(ℤ, <)` defines
the 1-neighborhood `|x - y| = 1`, or everything it defines is definable in `(ℤ, x + 1)`. -/
def Statement : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [L.Structure ℤ], IsOrderReduct L →
    (∅ : Set ℤ).Definable L neighborhood ∨
    ∀ (n : ℕ) (s : Set (Fin n → ℤ)), (∅ : Set ℤ).Definable L s → DefinableInSucc s

/- DRAFT. The complete paper proof is in writeup.md. Plan for the formalization:
 1. M = ℚ ×ₗ ℤ: quantifier elimination of (M, <) in the relations y - x ≥ k; ℤ ≡ M;
    hence every reduct structure on ℤ transfers to M (Sections 1 and 2).
 2. M is saturated and countable, so the transferred reduct is homogeneous, and a set definable
    in (M, <) and invariant under its automorphism group G is definable in it (Section 1).
 3. Lemmas 1 to 4 and Theorem A of the write-up, which only speak about the permutation group G,
    algebraic closure as finite orbits, and the boundary property of definable sets. -/
theorem solution : Statement := by
  sorry

end Swarm
