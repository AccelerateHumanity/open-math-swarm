import Mathlib

/-!
Conjecture 6.1 of Batavia–Javadekar–Kumar, "The Betti numbers and Golodness of numerical
semigroup rings of Sally type", arXiv:2609.26752. Statement only; the mathematical proof is in
writeup.md (Koszul homology of the Apéry quotient K[S]/(t^m), a pencil-of-forms lemma).
-/

namespace Swarm

open CategoryTheory

universe u

/-- The minimal generators of `Γ_m(n,n+1)`: the integers `m, m+1, …, 2m-1` except `m+n, m+n+1`,
listed increasingly and indexed by `Fin (m-2)`: index `i` gives `m+i` for `i < n` and
`m+i+2` for `i ≥ n`. -/
def sallyGen (m n : ℕ) (i : Fin (m - 2)) : ℕ :=
  if (i : ℕ) < n then m + i else m + i + 2

/-- The defining (toric) ideal `I_S` of `S = Γ_m(n,n+1)` in `Q = K[x_0,…,x_{m-3}]`: the kernel of
`x_i ↦ t^{s_i}`, where `s_i` are the minimal generators. -/
noncomputable def sallyIdeal (K : Type*) [Field K] (m n : ℕ) :
    Ideal (MvPolynomial (Fin (m - 2)) K) :=
  RingHom.ker (MvPolynomial.aeval (R := K) (fun i => (Polynomial.X : Polynomial K) ^ sallyGen m n i)).toRingHom

/-- The `d`-th Betti number of a quotient `Q/I` of a polynomial ring `Q` over a field:
the length of `Tor_d^Q(Q/I, K)`, where `K = Q/(x_1,…,x_e)` is the residue field at the
homogeneous maximal ideal. (This equals `dim_K Tor_d^Q(Q/I, K)`.) -/
noncomputable def betti {K : Type u} [Field K] {σ : Type u} (I : Ideal (MvPolynomial σ K)) (d : ℕ) : ℕ∞ :=
  Module.length (MvPolynomial σ K)
    (((Tor (ModuleCat.{u} (MvPolynomial σ K)) d).obj
      (ModuleCat.of _ (MvPolynomial σ K ⧸ I))).obj
      (ModuleCat.of _ (MvPolynomial σ K ⧸ Ideal.span (Set.range (MvPolynomial.X (R := K) (σ := σ))))))

/-- Conjecture 6.1 of arXiv:2609.26752: for `4 ≤ n < m-1`, `S = Γ_m(n,n+1)` and any field `K`,
the Betti numbers of `Q/I_S` (`Q` a polynomial ring in `m-2` variables) are `β_0 = 1` and, for
`d ≥ 1`, `β_d = d·C(m-2,d+1) - 2·C(m-3,d-1) + (n-1)·C(m-n,d-n+2) - (n-3)·C(m-n-1,d-n+1)`
(binomials with negative lower index are `0`; here `d-n+2`, `d-n+1` are integers). -/
def Statement : Prop :=
  ∀ (K : Type) [Field K] (m n : ℕ), 4 ≤ n → n + 1 < m →
    betti (sallyIdeal K m n) 0 = 1 ∧
    ∀ d : ℕ, 1 ≤ d → ∃ b : ℕ, betti (sallyIdeal K m n) d = b ∧
      (b : ℤ) = (d : ℤ) * (Nat.choose (m - 2) (d + 1) : ℤ) - 2 * (Nat.choose (m - 3) (d - 1) : ℤ)
        + (n - 1 : ℤ) * (if n ≤ d + 2 then (Nat.choose (m - n) (d + 2 - n) : ℤ) else 0)
        - (n - 3 : ℤ) * (if n ≤ d + 1 then (Nat.choose (m - n - 1) (d + 1 - n) : ℤ) else 0)

theorem solution : Statement := by
  sorry

end Swarm
