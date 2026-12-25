import Mathlib

namespace Swarm

/-!
Barry, *Integer sequences from elliptic curves*, arXiv:2306.05025, Conjectures 3 and 4
(corrected indices).

For `E : y² + a x y + b y = x³ + c x² + d x` with `P = (0,0)` of infinite order, the Jacobi
continued fraction of `g(x) = 2b⁴x/(√(Ax⁴+Bx³+Cx²+Dx+1) + Fx² + Gx − 1)` has
`α₀ = 1`, `β₁ = 1`, `αₙ = b yₙ/xₙ − (d+1)` (`n ≥ 1`, with `α₁ = −1`), `βₙ = −b² xₙ` (`n ≥ 2`),
where `(xₙ, yₙ) = nP`.  The paper's printed version uses `y_{n−1}/x_{n−1}` and `−b²x_{n−1}`,
which is off by one (and ill-defined: `x₁ = 0`).

This draft contains the key algebraic identities on the curve that drive the induction; the
full statement needs formal power series, a square root of a power series, Hankel determinants
and the Weierstrass group law at once, and is left as `sorry` for a Lean specialist.
-/

section Identities

variable {K : Type*} [Field K] {a b c d X Y : K}

/-- The `x`-coordinate of `Q + (0,0)` for `Q = (X,Y)` on `y²+axy+by = x³+cx²+dx`. -/
noncomputable def addX (a c X Y : K) : K := (Y/X)^2 + a*(Y/X) - c - X

/-- The `x`-coordinate of `Q - (0,0)`, i.e. of `Q + (0,-b)`. -/
noncomputable def subX (a b c X Y : K) : K := ((Y+b)/X)^2 + a*((Y+b)/X) - c - X

/-- Identity (IV): `x(Q+P)·x(Q)²·x(Q−P) = −b²x(Q) + (abd − b²c + d²)`.
    This is what makes the Hankel transform a `(b², abd−b²c+d²)` Somos-4 sequence. -/
theorem somos_identity (hX : X ≠ 0)
    (hc : Y^2 + a*X*Y + b*Y = X^3 + c*X^2 + d*X) :
    addX a c X Y * X^2 * subX a b c X Y = -b^2*X + (a*b*d - b^2*c + d^2) := by
  unfold addX subX
  field_simp
  linear_combination (Y^2 + a*X*Y + b*Y + a*b*X + d*X - c*X^2 - X^3) * hc

/-- `u* = ab(d+1) − b²c + (d+1)²`, the constant part of the quadratic numerator of a tail. -/
def ustar (a b c d : K) : K := a*b*(d+1) - b^2*c + (d+1)^2

/-- Identity (II): with `p_Q(t) = 1 + (D/2)t + (u* − 2b²X)t²`, `α = bλ − (d+1)`,
    `k = D + 2α` and `Q' = Q + (0,0)`, one has `p_Q + p_{Q'} = (1 − αt)(2 + kt)`.
    (`λ` is the slope of the line through `(0,0)` and `Q`; no curve relation is needed.) -/
theorem tail_numerator_sum (lam t : K) :
    (1 + (a*b + 2*(d+1))*t + (ustar a b c d - 2*b^2*X)*t^2)
      + (1 + (a*b + 2*(d+1))*t + (ustar a b c d - 2*b^2*(lam^2 + a*lam - c - X))*t^2)
    = (1 - (b*lam - (d+1))*t)
        * (2 + (2*(a*b + 2*(d+1)) + 2*(b*lam - (d+1)))*t) := by
  unfold ustar; ring

end Identities

-- NOTE: `Statement`/`solution` are deliberately absent: this file is a draft containing only
-- the proved algebraic core.  The full corrected Conjectures 3 and 4 (formal power series, a
-- square root of a power series, Hankel determinants, Mathlib's Weierstrass group law) are not
-- formalised here.

end Swarm
