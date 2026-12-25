import Mathlib

namespace Swarm

open Polynomial Filter

/-- The integer polynomial `a_0 + a_1 x + ... + a_m x^m` with coefficient vector `a`. -/
noncomputable def polyOf {m : ℕ} (a : Fin (m + 1) → ℤ) : ℤ[X] :=
  ∑ i : Fin (m + 1), C (a i) * X ^ (i : ℕ)

/-- `f` and `g` are coprime in the sense of the paper (no common complex root),
equivalently coprime in `ℚ[x]`. -/
def NoCommonRoot (f g : ℤ[X]) : Prop :=
  IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))

/-- The Bézout denominator `B(f,g)`: the least positive integer `B` with
`P f + Q g = B` for integer polynomials `P, Q` with `deg P < deg g`, `deg Q < deg f`.
(Equivalently, the lcm of the denominators of the unique rational Bézout pair `p, q`
with `p f + q g = 1`, `deg p < deg g`, `deg q < deg f`.) -/
noncomputable def bezoutDen (f g : ℤ[X]) : ℕ :=
  sInf {b : ℕ | 0 < b ∧ ∃ P Q : ℤ[X], P.degree < g.degree ∧ Q.degree < f.degree ∧
    P * f + Q * g = C (b : ℤ)}

/-- The reduced resultant `r(f,g)`: the least positive integer in `f ℤ[x] + g ℤ[x]`. -/
noncomputable def reducedRes (f g : ℤ[X]) : ℕ :=
  sInf {b : ℕ | 0 < b ∧ (C (b : ℤ) : ℤ[X]) ∈ Ideal.span ({f, g} : Set ℤ[X])}

/-- The coefficient box for `S_{m,n}(H)`: leading coefficients in `[1,H]`,
all other coefficients in `[-H,H]`. -/
def coeffBox (m H : ℕ) : Finset (Fin (m + 1) → ℤ) :=
  Fintype.piFinset fun i => if (i : ℕ) = m then Finset.Icc 1 (H : ℤ)
    else Finset.Icc (-(H : ℤ)) H

/-- `S_{m,n}(H)` as a finite set of coefficient-vector pairs. -/
noncomputable def S (m n H : ℕ) : Finset ((Fin (m + 1) → ℤ) × (Fin (n + 1) → ℤ)) := by
  classical
  exact (coeffBox m H ×ˢ coeffBox n H).filter fun p => NoCommonRoot (polyOf p.1) (polyOf p.2)

/-- Conjecture 6.2 of Liu–Li–Liu–Sha, arXiv:2506.10838: for all positive integers
`m, n`, the natural density `ρ_{Br}(m,n)` of pairs in `S_{m,n}(H)` with
`B(f,g) = r(f,g)` exists and satisfies `6/π^2 < ρ_{Br}(m,n) < 1`. -/
def Statement : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∃ ρ : ℝ,
    Tendsto (fun H : ℕ =>
      (((S m n H).filter fun p => bezoutDen (polyOf p.1) (polyOf p.2) =
          reducedRes (polyOf p.1) (polyOf p.2)).card : ℝ) / ((S m n H).card : ℝ))
      atTop (nhds ρ) ∧ 6 / Real.pi ^ 2 < ρ ∧ ρ < 1

theorem solution : Statement := by
  sorry

end Swarm
