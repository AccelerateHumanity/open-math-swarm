import Mathlib

namespace Swarm

open Complex Finset

/-- `GaloisField p e` is finite; we use the induced (noncomputable) `Fintype` structure. -/
noncomputable instance instFintypeGF (p e : ℕ) [Fact p.Prime] : Fintype (GaloisField p e) :=
  Fintype.ofFinite _

/-- Decidable equality on `GaloisField p e` (classical). -/
noncomputable instance instDecEqGF (p e : ℕ) [Fact p.Prime] : DecidableEq (GaloisField p e) :=
  Classical.decEq _

/-- The primitive `p`-th root of unity `ζ_p = exp(2πi/p)` raised to an element of `ZMod p`. -/
noncomputable def zetaPow (p : ℕ) (k : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) / p))

/-- The square root of `p* = (-1)^((p-1)/2) p` used in the paper:
`√p` if `p ≡ 1 mod 4` and `i √p` if `p ≡ 3 mod 4`. -/
noncomputable def sqrtPStar (p : ℕ) : ℂ :=
  if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * (Real.sqrt p : ℂ)

/-- `f : F_{p^e} → F_p` is weakly regular bent with sign `ε` and dual `fstar`:
`∑_x ζ_p^{f(x) - Tr(βx)} = ε √(p*)^e ζ_p^{f*(β)}` for all `β`. -/
def IsWeaklyRegularBent (p e : ℕ) [Fact p.Prime] (f : GaloisField p e → ZMod p)
    (ε : ℤ) (fstar : GaloisField p e → ZMod p) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  ∀ β : GaloisField p e,
    ∑ x : GaloisField p e,
        zetaPow p (f x - Algebra.trace (ZMod p) (GaloisField p e) (β * x))
      = (ε : ℂ) * sqrtPStar p ^ e * zetaPow p (fstar β)

/-- The class `RF` of Definition 12: weakly regular bent, `f 0 = 0`, and
`f (a x) = a^h f x` for all `a ∈ F_p^*` and some positive even `h` with `gcd(h-1, p-1) = 1`. -/
def InRF (p e : ℕ) [Fact p.Prime] (f : GaloisField p e → ZMod p) : Prop :=
  (∃ ε fstar, IsWeaklyRegularBent p e f ε fstar) ∧ f 0 = 0 ∧
  ∃ h : ℕ, 0 < h ∧ Even h ∧ Nat.gcd (h - 1) (p - 1) = 1 ∧
    ∀ (a : ZMod p), a ≠ 0 → ∀ x : GaloisField p e,
      f (algebraMap (ZMod p) (GaloisField p e) a * x) = a ^ h * f x

/-- The code `C_f = {(a f(x) + Tr(bx) + c)_{x ∈ F_q}}` of Equation (5) / Theorem 40. -/
def codeCf (p e : ℕ) [Fact p.Prime] (f : GaloisField p e → ZMod p) :
    Set (GaloisField p e → ZMod p) :=
  {v | ∃ (a : ZMod p) (b : GaloisField p e) (c : ZMod p),
      v = fun x => a * f x + Algebra.trace (ZMod p) (GaloisField p e) (b * x) + c}

/-- The (Euclidean) dual of a set of words. -/
def dualCode {ι : Type*} [Fintype ι] (p : ℕ) (C : Set (ι → ZMod p)) : Set (ι → ZMod p) :=
  {v | ∀ c ∈ C, ∑ i, v i * c i = 0}

/-- Support of a word. -/
def supp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (v : ι → ZMod p) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- A nonzero codeword of `C` of minimum Hamming weight. -/
def IsMinWeightWord {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (C : Set (ι → ZMod p)) (v : ι → ZMod p) : Prop :=
  v ∈ C ∧ v ≠ 0 ∧ ∀ w ∈ C, w ≠ 0 → (supp v).card ≤ (supp w).card

/-- The supports of the minimum weight codewords of `C` form a 1-design:
there is `λ ≥ 1` such that every coordinate lies in exactly `λ` of these supports
(blocks counted as a set of supports). -/
def MinWeightOneDesign {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (C : Set (ι → ZMod p)) : Prop :=
  ∃ lam : ℕ, 1 ≤ lam ∧ ∀ i : ι,
    Set.ncard {B : Finset ι | i ∈ B ∧ ∃ v, IsMinWeightWord C v ∧ supp v = B} = lam

/-- Conjecture 54 of Heng–Li–Wu–Wang, arXiv:2401.01135: for `p` an odd prime, `e ≥ 2`,
`f ∈ RF` with Walsh sign `ε`, and `(e, ε η₀(-1)) ≠ (2, -1)`, the minimum weight codewords
of `C_f` and those of `C_f^⊥` both hold 1-designs. -/
def Statement : Prop :=
  ∀ (p e : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ e →
  ∀ (f : GaloisField p e → ZMod p) (ε : ℤ) (fstar : GaloisField p e → ZMod p),
    InRF p e f → IsWeaklyRegularBent p e f ε fstar →
    ¬ (e = 2 ∧ ε * quadraticChar (ZMod p) (-1) = -1) →
    MinWeightOneDesign (codeCf p e f) ∧ MinWeightOneDesign (dualCode p (codeCf p e f))

theorem solution : Statement := by
  sorry

end Swarm
