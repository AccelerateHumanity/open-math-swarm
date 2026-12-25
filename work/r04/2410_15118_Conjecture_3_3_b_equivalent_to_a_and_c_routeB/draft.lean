import Mathlib

namespace Swarm

open scoped Matrix

/-- The `l_p` norm `(∑ ‖x i‖^p)^(1/p)` of a finitely supported vector. -/
noncomputable def lpNorm {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] (p : ℝ) (x : ι → 𝕜) : ℝ :=
  (∑ i, ‖x i‖ ^ p) ^ (1 / p)

/-- The Schatten `r`-norm `(Tr (B* B)^(r/2))^(1/r)`, through the eigenvalues of `B* B`. -/
noncomputable def schattenNorm {𝕜 : Type} [RCLike 𝕜] {N d : ℕ} (r : ℝ)
    (B : Matrix (Fin N) (Fin d) 𝕜) : ℝ :=
  (∑ i, (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues i ^ (r / 2)) ^ (1 / r)

/-- The bound `‖B : l_2 → l_p‖ ≥ ‖B‖_{S_r}`, `r = 2p/(2-p)`, over the scalar field `𝕜`: every
constant `K` with `‖B x‖_p ≤ K ‖x‖_2` for all `x` satisfies `‖B‖_{S_r} ≤ K`. -/
def SchattenBound (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∀ (N d : ℕ) (B : Matrix (Fin N) (Fin d) 𝕜) (K : ℝ), 0 ≤ K →
    (∀ x : Fin d → 𝕜, lpNorm p (B *ᵥ x) ≤ K * lpNorm 2 x) →
    schattenNorm (2 * p / (2 - p)) B ≤ K

/-- Szarek and Wolff, arXiv:2410.15118, Conjecture 3.3 (b), for real and for complex matrices. -/
def Statement : Prop := SchattenBound ℝ ∧ SchattenBound ℂ

/- STATUS: statement only. `SchattenBound ℂ` is proved on paper (writeup.md, Theorem 1);
`SchattenBound ℝ` is proved on paper only for `p ≤ π/(π-1)` (Theorem 2) and is open beyond that. -/

end Swarm
