import Mathlib

namespace Swarm

/-- The set `R_4` of Laksov–Westin (arXiv:2411.06325, Section 4, item (4)), for `m + 1`
variables `y_0, …, y_m`: polynomials `p ∈ k[y_0, …, y_m]` whose only zero in `K^{m+1}` is the
trivial one, and which are quasi-homogeneous for some partition of the variables into
consecutive blocks with positive integer weights `w_1 < w_2 < ⋯ < w_i`.  Giving such blocks and
weights is the same as giving a monotone weight function `w : Fin (m+1) → ℕ` with positive
values (the blocks are its level sets), and quasi-homogeneity
`p(t^{w_1} Y_1, …, t^{w_i} Y_i) = t^e p(Y_1, …, Y_i)` is `IsWeightedHomogeneous w p e`. -/
def InR4 (k K : Type) [Field k] [Field K] [Algebra k K] (m : ℕ)
    (p : MvPolynomial (Fin (m + 1)) k) : Prop :=
  (∀ x : Fin (m + 1) → K, MvPolynomial.aeval x p = 0 ↔ x = 0) ∧
    ∃ w : Fin (m + 1) → ℕ, Monotone w ∧ (∀ j, 0 < w j) ∧ ∃ e : ℕ, p.IsWeightedHomogeneous w e

/-- `R_4(I) = { f ∈ R : ∃ p ∈ R_4 and f_1, …, f_m ∈ R with p(f, f_1, …, f_m) ∈ I }`,
for `R = k[X_1, …, X_n]` (here `g 0 = f` and `g j = f_j`). -/
def R4Ideal (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) : Set (MvPolynomial (Fin n) k) :=
  {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) k), InR4 k K m p ∧
    ∃ g : Fin (m + 1) → MvPolynomial (Fin n) k, g 0 = f ∧ MvPolynomial.aeval g p ∈ I}

/-- `I(Z_K(I))`: the polynomials of `k[X_1, …, X_n]` vanishing at every point of `K^n`
at which all elements of `I` vanish. -/
def vanishingOfZeros (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) : Set (MvPolynomial (Fin n) k) :=
  {f | ∀ x : Fin n → K, (∀ g ∈ I, MvPolynomial.aeval x g = 0) → MvPolynomial.aeval x f = 0}

/-- Conjecture 22 of arXiv:2411.06325 (Laksov–Westin 1990), case `R_4`: for every pair of
fields `k ⊆ K`, every `n` and every ideal `I` of `k[X_1, …, X_n]`, `R_4(I) = I(Z_K(I))`. -/
def Statement : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)), R4Ideal k K n I = vanishingOfZeros k K n I

/-- Evaluating a weighted homogeneous polynomial at a scaled point. -/
lemma aeval_scale {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (w : σ → ℕ) (p : MvPolynomial σ R) (e : ℕ) (hp : p.IsWeightedHomogeneous w e)
    (c : S) (x : σ → S) :
    MvPolynomial.aeval (fun j => c ^ (w j) * x j) p = c ^ e * MvPolynomial.aeval x p := by
  open MvPolynomial in
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = e := hp (Finsupp.mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  have : ∑ i ∈ d.support, w i * d i = ∑ i ∈ d.support, d i * w i :=
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  rw [this]; ring

/-- Algebra homomorphisms commute with evaluation. -/
lemma map_aeval' {σ R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (F : σ → A) (p : MvPolynomial σ R) :
    φ (MvPolynomial.aeval F p) = MvPolynomial.aeval (fun j => φ (F j)) p := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

open Polynomial in
/-- Key lemma: an anisotropic quasi-homogeneous polynomial with positive weights has no
nonzero zero in `k[T]^{m+1}`. -/
lemma key {k : Type} [Field k] {m : ℕ} (w : Fin (m + 1) → ℕ) (hw : ∀ j, 0 < w j) (e : ℕ)
    (p : MvPolynomial (Fin (m + 1)) k) (hp : p.IsWeightedHomogeneous w e)
    (hanis : ∀ x : Fin (m + 1) → k, MvPolynomial.aeval x p = 0 → x = 0)
    (F : Fin (m + 1) → k[X]) (hF : F ≠ 0) : MvPolynomial.aeval F p ≠ 0 := by
  classical
  intro hzero
  -- factor out the power of `X` in each component
  have hfac : ∀ j, ∃ dG : ℕ × k[X], F j = X ^ dG.1 * dG.2 ∧ (F j ≠ 0 → dG.2.eval 0 ≠ 0) := by
    intro j
    by_cases hj : F j = 0
    · exact ⟨(0, 0), by simp [hj], fun h => (h hj).elim⟩
    · obtain ⟨q, hq, hnd⟩ := (F j).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hj 0
      refine ⟨((F j).rootMultiplicity 0, q), by simpa using hq, fun _ => ?_⟩
      intro h0
      apply hnd
      rw [dvd_iff_isRoot]
      exact h0
  choose dG hdG using hfac
  set d : Fin (m + 1) → ℕ := fun j => (dG j).1
  set G : Fin (m + 1) → k[X] := fun j => (dG j).2
  have hFG : ∀ j, F j = X ^ d j * G j := fun j => (hdG j).1
  have hG0 : ∀ j, F j ≠ 0 → (G j).eval 0 ≠ 0 := fun j => (hdG j).2
  -- the set of nonzero components
  set S := Finset.univ.filter (fun j => F j ≠ 0)
  have hS : S.Nonempty := by
    by_contra hS
    apply hF
    funext j
    by_contra hj
    exact hS ⟨j, by simpa [S] using hj⟩
  obtain ⟨j0, hj0S, hmin⟩ := S.exists_min_image (fun j => (d j : ℚ) / (w j)) hS
  have hj0 : F j0 ≠ 0 := by simpa [S] using hj0S
  set N := w j0
  set r := d j0
  have hle : ∀ j, F j ≠ 0 → r * w j ≤ N * d j := by
    intro j hj
    have h1 := hmin j (by simp [S, hj])
    have hwj : (0 : ℚ) < w j := by exact_mod_cast hw j
    have hwj0 : (0 : ℚ) < w j0 := by exact_mod_cast hw j0
    rw [div_le_div_iff₀ hwj0 hwj] at h1
    have : ((r * w j : ℕ) : ℚ) ≤ ((N * d j : ℕ) : ℚ) := by
      push_cast; simp only [r, N]; linarith
    exact_mod_cast this
  set H : Fin (m + 1) → k[X] := fun j => X ^ (N * d j - r * w j) * expand k N (G j)
  have hexp : ∀ j, expand k N (F j) = (X ^ r) ^ (w j) * H j := by
    intro j
    by_cases hj : F j = 0
    · have hGj : G j = 0 := by
        by_contra hGj
        rw [hFG j] at hj
        exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hGj hj
      simp [hj, H, hGj]
    · rw [hFG j, map_mul, map_pow, expand_X, ← pow_mul, ← pow_mul]
      simp only [H]
      rw [← mul_assoc, ← pow_add]
      congr 2
      have := hle j hj
      omega
  have h1 : MvPolynomial.aeval (fun j => expand k N (F j)) p = 0 := by
    rw [← map_aeval', hzero, map_zero]
  simp_rw [hexp] at h1
  rw [aeval_scale w p e hp] at h1
  have h2 : MvPolynomial.aeval H p = 0 :=
    (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
  have h3 : MvPolynomial.aeval (fun j => (H j).eval 0) p = 0 := by
    have := congrArg (Polynomial.aeval (0 : k)) h2
    rw [map_zero, map_aeval'] at this
    simpa [Polynomial.coe_aeval_eq_eval] using this
  have h4 := congrFun (hanis _ h3) j0
  have hN : 0 < N := hw j0
  have : (H j0).eval 0 = (G j0).eval 0 := by
    simp only [H, r, N]
    rw [Nat.mul_comm (w j0) (d j0), Nat.sub_self, pow_zero, one_mul, expand_eval,
      zero_pow hN.ne']
  rw [this] at h4
  exact hG0 j0 hj0 h4

open Polynomial in
theorem solution : ¬ Statement := by
  intro h
  have hEq := h (ZMod 2) (ZMod 2) 2 (Ideal.span {MvPolynomial.X 0})
  set f : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1
  have hf : f ∈ vanishingOfZeros (ZMod 2) (ZMod 2) 2 (Ideal.span {MvPolynomial.X 0}) := by
    intro x _
    have : ∀ z : ZMod 2, z ^ 2 + z = 0 := by decide
    simpa [f] using this (x 1)
  rw [← hEq] at hf
  obtain ⟨m, p, ⟨hanis, w, -, hw, e, hp⟩, g, hg0, hgI⟩ := hf
  set φ : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] (ZMod 2)[X] :=
    MvPolynomial.aeval ![0, Polynomial.X]
  have hφ : φ (MvPolynomial.aeval g p) = 0 := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hgI
    rw [← hq, map_mul]
    simp [φ]
  rw [map_aeval'] at hφ
  refine key w hw e p hp (fun x hx => (hanis x).mp hx) (fun j => φ (g j)) ?_ hφ
  intro h0
  have := congrFun h0 0
  simp only [hg0, f, φ, map_add, map_pow, MvPolynomial.aeval_X, Pi.zero_apply] at this
  have h2 : (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]) = 0 := by simpa using this
  have h1 := congrArg (fun q : (ZMod 2)[X] => q.coeff 1) h2
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at h1

end Swarm
