import Mathlib
/-! Draft for arXiv:2610.17988, Question 8.8. This file proves only the ALGEBRAIC CORE of the
answer: once the equivariant H*-series phi_P = c0 chi0 + (t - t^2 + t^3) chi1 (c0 >= 0) and the
section formula phi_{mP}[t^m] = m-section of phi_P * det(I - t^m rho)/det(I - t rho) are granted,
all coefficients are effective for every m >= 2. It does NOT yet formalize lattice polytopes,
the equivariant Ehrhart series, the section formula, or the computation of phi_P for
Clarke Examples 5.6/5.7 (writeup.md). A faithful Statement for the checker still has to be written. -/
open Polynomial Finset
namespace Swarm

/-- An element of `R(G)[t]` for `G = ℤ/2`, written as `(a, b) ↦ a χ₀ + b χ₁` with `a b : ℤ[t]`. -/
abbrev RG := ℤ[X] × ℤ[X]

/-- Multiplication in `R(G)[t]`: `χ₁² = χ₀`. -/
noncomputable def rmul (u v : RG) : RG := (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Powers in `R(G)[t]`. -/
noncomputable def rpow (u : RG) : ℕ → RG
  | 0 => (1, 0)
  | n + 1 => rmul (rpow u n) u

/-- A polynomial with nonnegative integer coefficients. -/
def NonnegPoly (f : ℤ[X]) : Prop := ∀ n, 0 ≤ f.coeff n

/-- Both components have nonnegative coefficients (each coefficient is an effective class). -/
def Eff (u : RG) : Prop := NonnegPoly u.1 ∧ NonnegPoly u.2

lemma nn_add {f g : ℤ[X]} (hf : NonnegPoly f) (hg : NonnegPoly g) : NonnegPoly (f + g) :=
  fun n => by rw [coeff_add]; exact add_nonneg (hf n) (hg n)

lemma nn_mul {f g : ℤ[X]} (hf : NonnegPoly f) (hg : NonnegPoly g) : NonnegPoly (f * g) :=
  fun n => by
    rw [coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)

lemma nn_sum (s : Finset ℕ) (f : ℕ → ℤ[X]) (h : ∀ j ∈ s, NonnegPoly (f j)) :
    NonnegPoly (∑ j ∈ s, f j) := fun n => by
  rw [finsetSum_coeff]; exact Finset.sum_nonneg fun j hj => h j hj n

lemma nn_Xpow (k : ℕ) : NonnegPoly ((X : ℤ[X]) ^ k) := fun n => by
  rw [coeff_X_pow]; split_ifs <;> norm_num

lemma nn_X : NonnegPoly (X : ℤ[X]) := by simpa using nn_Xpow 1

lemma nn_one : NonnegPoly (1 : ℤ[X]) := by simpa using nn_Xpow 0

lemma nn_zero : NonnegPoly (0 : ℤ[X]) := fun n => by simp

lemma eff_mul {u v : RG} (hu : Eff u) (hv : Eff v) : Eff (rmul u v) :=
  ⟨nn_add (nn_mul hu.1 hv.1) (nn_mul hu.2 hv.2), nn_add (nn_mul hu.1 hv.2) (nn_mul hu.2 hv.1)⟩

lemma eff_pow {u : RG} (hu : Eff u) (n : ℕ) : Eff (rpow u n) := by
  induction n with
  | zero => exact ⟨nn_one, nn_zero⟩
  | succ n ih => exact eff_mul ih hu

/-- `(X - X^2 + X^3)(1 + X + ... + X^(m-1)) = X + (X^3 + ... + X^m) + X^(m+2)` for `m ≥ 2`. -/
theorem key (m : ℕ) (hm : 2 ≤ m) :
    ((X - X^2 + X^3 : ℤ[X]) * ∑ j ∈ range m, X^j) =
      X + (∑ j ∈ Ico 3 (m+1), (X:ℤ[X])^j) + X^(m+2) := by
  induction m, hm using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]; ring
  | succ k hk ih =>
    have h3 : (∑ j ∈ Ico 3 (k+1+1), (X:ℤ[X])^j) = (∑ j ∈ Ico 3 (k+1), (X:ℤ[X])^j) + X^(k+1) :=
      Finset.sum_Ico_succ_top (by omega) _
    rw [Finset.sum_range_succ, mul_add, ih, h3]
    ring

lemma key_nn (m : ℕ) (hm : 2 ≤ m) :
    NonnegPoly ((X - X^2 + X^3 : ℤ[X]) * ∑ j ∈ range m, X^j) := by
  rw [key m hm]
  exact nn_add (nn_add nn_X (nn_sum _ _ fun j _ => nn_Xpow j)) (nn_Xpow _)

/-- `J_m = 1 + t + ... + t^(m-1)`. -/
noncomputable def J (m : ℕ) : ℤ[X] := ∑ j ∈ range m, X ^ j

/-- `K_m = Σ_{j<m} t^j χ₁^j = (1 - t^m χ₁)/(1 - t χ₁)` for odd `m`. -/
noncomputable def K (m : ℕ) : RG :=
  (∑ j ∈ (range m).filter Even, X ^ j, ∑ j ∈ (range m).filter Odd, X ^ j)

/-- The numerator `φ_P[t] · det(I - t^m ρ)/det(I - tρ)` for `ρ = p χ₀ + q χ₁`, whose
`t^(m i)` coefficients are the coefficients of `φ_{mP}` (`m` odd). -/
noncomputable def lifted (c : RG) (p q m : ℕ) : RG :=
  rmul (rmul c (J m ^ p, 0)) (rpow (K m) q)

/-- Algebraic core: if `φ_P = c₀ χ₀ + (t - t² + t³) χ₁` with `c₀ ≥ 0` (Clarke's Examples 5.6
and 5.7) and `p ≥ 1`, then for every `m ≥ 2` all coefficients of the lifted numerator are
effective; in particular `φ_{mP}` is effective for every odd `m ≥ 3`. -/
theorem core (c0 : ℤ[X]) (hc0 : NonnegPoly c0) (p q m : ℕ) (hp : 1 ≤ p) (hm : 2 ≤ m) :
    Eff (lifted (c0, X - X^2 + X^3) p q m) := by
  have hJ : NonnegPoly (J m) := nn_sum _ _ fun j _ => nn_Xpow j
  have hK : Eff (K m) := ⟨nn_sum _ _ fun j _ => nn_Xpow j, nn_sum _ _ fun j _ => nn_Xpow j⟩
  have hJp : NonnegPoly (J m ^ (p - 1)) := by
    induction p - 1 with
    | zero => simpa using nn_one
    | succ n ih => rw [pow_succ]; exact nn_mul ih hJ
  have e1 : rmul (c0, X - X^2 + X^3) (J m ^ p, 0)
      = (c0 * J m * J m ^ (p-1), ((X - X^2 + X^3) * J m) * J m ^ (p-1)) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp [rmul, pow_succ]; constructor <;> ring
  unfold lifted
  rw [e1]
  refine eff_mul ⟨nn_mul (nn_mul hc0 hJ) hJp, nn_mul (key_nn m hm) hJp⟩ (eff_pow hK q)

example : NonnegPoly (1 + X^2 + X^4 : ℤ[X]) :=
  nn_add (nn_add nn_one (nn_Xpow 2)) (nn_Xpow 4)

end Swarm
