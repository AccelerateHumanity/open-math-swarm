import Mathlib

/-!
Draft (statement compiles; disproof not yet formalized).

Source: G. Bhatnagar, A. Prasad, "A bibasic double sum extension of a q-binomial theorem
arising out of subspace enumeration", arXiv:2605.01747, Conjecture 5 (Prasad and Ram), eq. (2.3).

Plan of the disproof (checked by computer, see writeup.md): take F = ZMod 2, m = 1,
T = the nilpotent Jordan block J₃ (T e₁ = 0, T e₂ = e₁, T e₃ = e₂).
* The T-invariant subspaces are exactly 0 ⊂ ⟨e₁⟩ ⊂ ⟨e₁,e₂⟩ ⊂ F³, so Y_j = 1 for all ten j.
* σ = 4: a line ⟨v⟩ works iff v ∉ ⟨e₁,e₂⟩ (4 such vectors, each its own line over F₂).
* The right-hand side is q^0 · (q + 1 + 1/q + ω + ω² + ω²/q + 3·(ω/q) ... ) = q = 2 ≠ 4.
-/

namespace Swarm

open Module

/-- `g(j₁,j₂,j₃)` from (1.2) of the source: `2 j₂ + j₃` if `j₂ + 2 j₃ ≡ 2 (mod 3)`,
and `j₂ + 2 j₃` otherwise. -/
def gfun (j : Fin 3 → ℕ) : ℕ :=
  if (j 1 + 2 * j 2) % 3 = 2 then 2 * j 1 + j 2 else j 1 + 2 * j 2

/-- `σ^T_{(m,m,m)}`: the number of `m`-dimensional subspaces `W` of `F^{3m}` with
`W ⊕ T W ⊕ T² W = F^{3m}` (internal direct sum). -/
noncomputable def sigmaMMM (F : Type*) [Field F] (m : ℕ)
    (T : Matrix (Fin (3 * m)) (Fin (3 * m)) F) : ℕ :=
  Nat.card {W : Submodule F (Fin (3 * m) → F) //
    finrank F W = m ∧
    DirectSum.IsInternal (fun i : Fin 3 => W.map ((Matrix.toLin' T) ^ (i : ℕ)))}

/-- `Y^T_j`: the number of flags `W₁ ⊆ W₂ ⊆ W₃` of `T`-invariant subspaces of `F^{3m}`
with `dim(Wᵢ / Wᵢ₋₁) = jᵢ` (`W₀ = 0`). -/
noncomputable def flagCount (F : Type*) [Field F] (m : ℕ)
    (T : Matrix (Fin (3 * m)) (Fin (3 * m)) F) (j : Fin 3 → ℕ) : ℕ :=
  Nat.card {W : Submodule F (Fin (3 * m) → F) × Submodule F (Fin (3 * m) → F) ×
      Submodule F (Fin (3 * m) → F) //
    W.1 ≤ W.2.1 ∧ W.2.1 ≤ W.2.2 ∧
    (∀ x ∈ W.1, Matrix.toLin' T x ∈ W.1) ∧
    (∀ x ∈ W.2.1, Matrix.toLin' T x ∈ W.2.1) ∧
    (∀ x ∈ W.2.2, Matrix.toLin' T x ∈ W.2.2) ∧
    finrank F W.1 = j 0 ∧
    finrank F W.2.1 = finrank F W.1 + j 1 ∧
    finrank F W.2.2 = finrank F W.2.1 + j 2}

/-- Conjecture 5 of arXiv:2605.01747 (Prasad and Ram), eq. (2.3), as printed:
for every finite field `F_q`, every `m` and every `T ∈ M_{3m}(F_q)`, and `ω` a primitive
cube root of unity,
`σ^T_{(m,m,m)} = q^{m²-m} ∑_{|j|=3m} q^{(1/3)(∑ C(jᵢ,2) - g(j))} Y^T_j ω^{j₂+2j₃}`. -/
def Statement : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ) (T : Matrix (Fin (3 * m)) (Fin (3 * m)) F)
    (ω : ℂ), IsPrimitiveRoot ω 3 →
    ((sigmaMMM F m T : ℕ) : ℂ) =
      ((Fintype.card F : ℂ) ^ (m ^ 2 - m)) *
        ∑ j ∈ Finset.Nat.antidiagonalTuple 3 (3 * m),
          (((Fintype.card F : ℝ) ^
              ((((j 0).choose 2 + (j 1).choose 2 + (j 2).choose 2 : ℕ) - (gfun j : ℝ)) / 3)
              : ℝ) : ℂ) *
            (flagCount F m T j : ℂ) * ω ^ (j 1 + 2 * j 2)

theorem solution : ¬ Statement := by
  sorry

end Swarm
