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


section Gen
variable {p : ℕ} [Fact p.Prime]

local notation "ψ" => (ZMod.stdAddChar (N := p))

lemma char_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod p) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma coeffs_const_of_sum_zero (c : ZMod p → ℚ)
    (h : ∑ s : ZMod p, (c s : ℂ) * ψ s = 0) : ∀ s, c s = c 0 := by
  have hp := (Fact.out : p.Prime)
  set μ : ℂ := exp (2 * Real.pi * I / p) with hμdef
  have hμ : IsPrimitiveRoot μ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hstd : ∀ n : ℕ, (ψ (n : ZMod p) : ℂ) = μ ^ n := by
    intro n
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, hμdef, ← Complex.exp_nat_mul]
    congr 1; ring
  let P : Polynomial ℚ := ∑ n ∈ range p, Polynomial.C (c n) * Polynomial.X ^ n
  have hcoeff : ∀ n, P.coeff n = if n < p then c n else 0 := by
    intro n
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]; simp [Finset.mem_range]
  have hsum : ∑ s : ZMod p, (c s : ℂ) * ψ s = ∑ n ∈ range p, (c n : ℂ) * μ ^ n := by
    refine Finset.sum_nbij' (fun s => s.val) (fun n => (n : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro s _; simpa using ZMod.val_lt s
    · intro n _; simp
    · intro s _; simp
    · intro n hn; simp at hn; simp [ZMod.val_cast_of_lt hn]
    · intro s _; rw [← hstd]; simp
  have haeval : Polynomial.aeval μ P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_ratCast]
    rw [← hsum, h]
  have hdvd : Polynomial.cyclotomic p ℚ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hμ hp.pos]; exact minpoly.dvd ℚ μ haeval
  obtain ⟨Q, hQ⟩ := hdvd
  have hΦdeg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hPdeg : P.natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn; rw [hcoeff]
    have : ¬ n < p := by have := hp.two_le; omega
    simp [this]
  have hQdeg : Q.natDegree = 0 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hΦ0 : Polynomial.cyclotomic p ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero p ℚ
      have := Polynomial.natDegree_mul hΦ0 hQ0
      rw [← hQ, hΦdeg] at this; omega
  have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
  have key : ∀ n < p, c n = Q.coeff 0 := by
    intro n hn
    have h1 := hcoeff n
    rw [hQ, hQC, Polynomial.coeff_mul_C, Polynomial.cyclotomic_prime,
      Polynomial.finsetSum_coeff] at h1
    simp [Polynomial.coeff_X_pow, hn] at h1
    exact h1.symm
  intro s
  have h1 := key s.val (ZMod.val_lt s)
  have h0 := key 0 hp.pos
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, Nat.cast_zero] at h1 h0
  rw [h1, h0]

lemma card_fiber_eq_of_char_sum_eq {α : Type*} [Fintype α] [DecidableEq α] (g1 g2 : α → ZMod p)
    (h : ∑ x, (ψ (g1 x) : ℂ) = ∑ x, ψ (g2 x)) (s : ZMod p) :
    (univ.filter (fun x => g1 x = s)).card = (univ.filter (fun x => g2 x = s)).card := by
  have hp := (Fact.out : p.Prime)
  have hexp : ∀ g : α → ZMod p, ∑ x, (ψ (g x) : ℂ) =
      ∑ s, ((univ.filter (fun x => g x = s)).card : ℂ) * ψ s := by
    intro g
    rw [← Finset.sum_fiberwise univ g]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => ψ s), Finset.sum_const, nsmul_eq_mul]
    intro x hx; simp at hx; rw [hx]
  let c : ZMod p → ℚ := fun s => ((univ.filter (fun x => g1 x = s)).card : ℚ) -
    (univ.filter (fun x => g2 x = s)).card
  have hc : ∑ s : ZMod p, (c s : ℂ) * ψ s = 0 := by
    simp only [c, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    rw [← hexp, ← hexp, h, sub_self]
  have hconst := coeffs_const_of_sum_zero c hc
  have htot : ∀ g : α → ZMod p, ∑ s, ((univ.filter (fun x => g x = s)).card : ℚ) = Fintype.card α := by
    intro g
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (g x))]
    rfl
  have hsum0 : ∑ s, c s = 0 := by
    simp only [c, Finset.sum_sub_distrib, htot, sub_self]
  have hc0 : c 0 = 0 := by
    rw [Finset.sum_congr rfl (fun s _ => hconst s), Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul] at hsum0
    have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_eq_zero.mp hsum0).resolve_left this
  have := hconst s
  rw [hc0] at this
  simp only [c, sub_eq_zero] at this
  exact_mod_cast this

lemma sum_comp_eq_of_char_sum_eq {α : Type*} [Fintype α] (g1 g2 : α → ZMod p)
    (h : ∑ x, (ψ (g1 x) : ℂ) = ∑ x, ψ (g2 x))
    {M : Type*} [AddCommMonoid M] (G : ZMod p → M) :
    ∑ x, G (g1 x) = ∑ x, G (g2 x) := by
  classical
  have hexp : ∀ g : α → ZMod p, ∑ x, G (g x) =
      ∑ s, (univ.filter (fun x => g x = s)).card • G s := by
    intro g
    rw [← Finset.sum_fiberwise univ g]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => G s), Finset.sum_const]
    intro x hx; simp at hx; rw [hx]
  rw [hexp, hexp]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [card_fiber_eq_of_char_sum_eq g1 g2 h s]

end Gen


section GF
variable {p e : ℕ} [Fact p.Prime]

local notation "ψ" => (ZMod.stdAddChar (N := p))
local notation "Tr" => Algebra.trace (ZMod p) (GaloisField p e)

lemma zetaPow_eq (k : ZMod p) : zetaPow p k = ψ k := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, zetaPow]; congr 1; ring

omit [Fact p.Prime] in
lemma trace_algebraMap_mul [Fact p.Prime] (r : ZMod p) (y : GaloisField p e) :
    Tr (algebraMap (ZMod p) (GaloisField p e) r * y) = r * Tr y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma exists_trace_ne_zero {y : GaloisField p e} (hy : y ≠ 0) : ∃ b, Tr (b * y) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hy
  apply (traceForm_nondegenerate (ZMod p) (GaloisField p e)).1 y
  intro n
  rw [Algebra.traceForm_apply, mul_comm]; exact hcon n

lemma sum_trace_char (y : GaloisField p e) :
    ∑ β : GaloisField p e, (ψ (Tr (β * y)) : ℂ) =
      if y = 0 then (Fintype.card (GaloisField p e) : ℂ) else 0 := by
  split_ifs with hy
  · simp [hy]
  · let χ : AddChar (GaloisField p e) ℂ := (ZMod.stdAddChar (N := p)).compAddMonoidHom
        ((Tr).toAddMonoidHom.comp (AddMonoidHom.mulRight y))
    have hχ : ∀ β, χ β = ψ (Tr (β * y)) := fun β => rfl
    have hne : χ ≠ 1 := by
      obtain ⟨b, hb⟩ := exists_trace_ne_zero hy
      intro h1; apply hb
      have h2 : χ b = 1 := by rw [h1]; rfl
      rw [hχ, ← AddChar.map_zero_eq_one ψ] at h2
      exact ZMod.injective_stdAddChar h2
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [hχ] using this

lemma walsh_shift (f fstar : GaloisField p e → ZMod p) (K : ℂ)
    (hb : ∀ β, ∑ x, (ψ (f x - Tr (β * x)) : ℂ) = K * ψ (fstar β)) (β : GaloisField p e)
    (c : ZMod p) :
    ∑ x, (ψ (f x - Tr (β * x) + c) : ℂ) = K * ψ (fstar β + c) := by
  simp_rw [AddChar.map_add_eq_mul, ← Finset.sum_mul, hb]; ring

lemma dual_char_sum (f fstar : GaloisField p e → ZMod p) (K : ℂ)
    (hb : ∀ β, ∑ x, (ψ (f x - Tr (β * x)) : ℂ) = K * ψ (fstar β)) (x0 : GaloisField p e) :
    K * ∑ β, (ψ (fstar β + Tr (β * x0) - f x0) : ℂ) = Fintype.card (GaloisField p e) := by
  classical
  have e1 : ∀ β, K * (ψ (fstar β + Tr (β * x0) - f x0) : ℂ) =
      ∑ x, ψ (f x - f x0) * ψ (Tr (β * (x0 - x))) := by
    intro β
    rw [show fstar β + Tr (β * x0) - f x0 = fstar β + (Tr (β * x0) - f x0) by ring,
      AddChar.map_add_eq_mul, ← mul_assoc, ← hb, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    rw [mul_sub, map_sub]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun β _ => e1 β), Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_trace_char, sub_eq_zero]
  rw [Finset.sum_eq_single x0]
  · simp
  · intro x _ hx; rw [if_neg (Ne.symm hx), mul_zero]
  · simp

/-- The codeword `(a f(x) + Tr(b x) + c)_{x}` attached to the parameter `m = (a, b, c)`. -/
noncomputable def cw (f : GaloisField p e → ZMod p) (m : ZMod p × GaloisField p e × ZMod p) :
    GaloisField p e → ZMod p :=
  fun x => m.1 * f x + Algebra.trace (ZMod p) (GaloisField p e) (m.2.1 * x) + m.2.2

omit [Fact p.Prime] in
lemma supp_card_comp_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ZMod p)
    (σ : ι ≃ ι) : (supp (v ∘ σ)).card = (supp v).card := by
  apply Finset.card_nbij' σ σ.symm
  · intro x hx; simpa [supp] using hx
  · intro x hx; simpa [supp] using hx
  · intro x _; simp
  · intro x _; simp

lemma card_supp_eq_of_char_sum_eq (g1 g2 : GaloisField p e → ZMod p)
    (h : ∑ x, (ψ (g1 x) : ℂ) = ∑ x, ψ (g2 x)) : (supp g1).card = (supp g2).card := by
  simp only [supp, Finset.card_filter]
  exact sum_comp_eq_of_char_sum_eq g1 g2 h (fun s => if s ≠ 0 then 1 else 0)

lemma inner_c (f : GaloisField p e → ZMod p) (a : ZMod p) (b x0 : GaloisField p e)
    (t : ZMod p) (k : ℕ) :
    ∑ c : ZMod p, (if cw f (a, b, c) x0 = t ∧ (supp (cw f (a, b, c))).card = k then 1 else 0)
      = if (supp (cw f (a, b, t - a * f x0 - Tr (b * x0)))).card = k then 1 else 0 := by
  rw [Finset.sum_eq_single (t - a * f x0 - Tr (b * x0))]
  · simp [cw]
  · intro c _ hc; rw [if_neg]; rintro ⟨h1, _⟩; apply hc; simp [cw] at h1
    linear_combination h1
  · simp

lemma wt_cw_zero (f : GaloisField p e → ZMod p) (b x0 : GaloisField p e) (t : ZMod p) :
    (supp (cw f (0, b, t - 0 * f x0 - Tr (b * x0)))).card =
      (supp (fun y => Tr (b * y) + t)).card := by
  have : cw f (0, b, t - 0 * f x0 - Tr (b * x0)) =
      (fun y => Tr (b * y) + t) ∘ (Equiv.subRight x0) := by
    funext x; simp [cw, mul_sub, map_sub]; ring
  rw [this, supp_card_comp_equiv]

lemma wt_cw_ne (f fstar : GaloisField p e → ZMod p) (K : ℂ)
    (hb : ∀ β, ∑ x, (ψ (f x - Tr (β * x)) : ℂ) = K * ψ (fstar β))
    {a : ZMod p} (ha : a ≠ 0) (b x0 : GaloisField p e) (t : ZMod p) :
    (supp (cw f (a, b, t - a * f x0 - Tr (b * x0)))).card =
      (supp (fun x => f x - Tr (0 * x) +
        ((fstar (-(algebraMap (ZMod p) (GaloisField p e) a⁻¹ * b)) +
          Tr (-(algebraMap (ZMod p) (GaloisField p e) a⁻¹ * b) * x0) - f x0 + a⁻¹ * t)
          - fstar 0))).card := by
  set β := -(algebraMap (ZMod p) (GaloisField p e) a⁻¹ * b) with hβ
  have htr : ∀ x, Tr (β * x) = -(a⁻¹ * Tr (b * x)) := by
    intro x; rw [hβ, neg_mul, map_neg, mul_assoc, trace_algebraMap_mul]
  set c0 := t - a * f x0 - Tr (b * x0) with hc0
  have h1 : supp (cw f (a, b, c0)) = supp (fun x => f x - Tr (β * x) + a⁻¹ * c0) := by
    ext x
    have : f x - Tr (β * x) + a⁻¹ * c0 = a⁻¹ * (a * f x + Tr (b * x) + c0) := by
      rw [htr]; field_simp; ring
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [this]; simp [cw, ha]
  rw [h1]
  apply card_supp_eq_of_char_sum_eq
  rw [walsh_shift f fstar K hb, walsh_shift f fstar K hb]
  congr 2
  rw [htr, hc0]; field_simp; ring

end GF

section Abstract
open Classical

lemma card_filter_comp_linear {R M N : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Fintype M] [Fintype N] (φ : M →ₗ[R] N) (Q : N → Prop)
    [DecidablePred Q] :
    (univ.filter (fun m => Q (φ m))).card =
      (univ.filter (fun n => n ∈ LinearMap.range φ ∧ Q n)).card *
        (univ.filter (fun m => φ m = 0)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := φ)
    (t := univ.filter (fun n => n ∈ LinearMap.range φ ∧ Q n))]
  · apply Finset.sum_const_nat
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_range] at hn
    obtain ⟨⟨m0, rfl⟩, hQ⟩ := hn
    apply Finset.card_nbij' (fun m => m - m0) (fun m => m + m0)
    · intro m hm
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hm ⊢
      rw [map_sub, hm.2, sub_self]
    · intro m hm
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hm ⊢
      rw [map_add, hm, zero_add]; exact ⟨hQ, rfl⟩
    · intro m _; simp
    · intro m _; simp
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      LinearMap.mem_range] at hm ⊢
    exact ⟨⟨m, rfl⟩, hm⟩

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ψ" => (ZMod.stdAddChar (N := p))

/-- The dual of a submodule of `ι → ZMod p`, as a submodule (its carrier is `dualCode`). -/
def dualSub (D : Submodule (ZMod p) (ι → ZMod p)) : Submodule (ZMod p) (ι → ZMod p) where
  carrier := dualCode p (D : Set (ι → ZMod p))
  add_mem' := by
    intro v w hv hw
    simp only [dualCode, Set.mem_ofPred_eq] at *
    intro c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hv c hc, hw c hc, add_zero]
  zero_mem' := by
    simp only [dualCode, Set.mem_ofPred_eq]
    intro c _; simp
  smul_mem' := by
    intro r v hv
    simp only [dualCode, Set.mem_ofPred_eq] at *
    intro c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv c hc, mul_zero]

lemma stdAddChar_ne_one {a : ZMod p} (ha : a ≠ 0) : (ψ a : ℂ) ≠ 1 := by
  intro h
  rw [← AddChar.map_zero_eq_one ψ] at h
  exact ha (ZMod.injective_stdAddChar h)

lemma char_sum_dual (D : Submodule (ZMod p) (ι → ZMod p)) (v : ι → ZMod p) :
    ∑ c ∈ univ.filter (· ∈ D), (ψ (∑ i, v i * c i) : ℂ) =
      if v ∈ dualCode p (D : Set (ι → ZMod p)) then ((univ.filter (· ∈ D)).card : ℂ) else 0 := by
  split_ifs with hv
  · rw [Finset.sum_congr rfl (g := fun _ => (1:ℂ))]
    · simp
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [dualCode, Set.mem_ofPred_eq] at hv
      rw [hv c hc]; simp
  · simp only [dualCode, Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨c0, hc0, hne⟩ := hv
    set S := ∑ c ∈ univ.filter (· ∈ D), (ψ (∑ i, v i * c i) : ℂ) with hSdef
    have hS : S = ψ (∑ i, v i * c0 i) * S := by
      have h1 : S = ∑ c ∈ univ.filter (· ∈ D), (ψ (∑ i, v i * (c + c0) i) : ℂ) := by
        apply Finset.sum_nbij' (fun c => c - c0) (fun c => c + c0)
        · intro c hc
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact D.sub_mem hc hc0
        · intro c hc
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact D.add_mem hc hc0
        · intro c _; simp
        · intro c _; simp
        · intro c _; simp
      refine h1.trans ?_
      rw [hSdef, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    have h2 : (1 - (ψ (∑ i, v i * c0 i) : ℂ)) * S = 0 := by
      rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h).symm (stdAddChar_ne_one hne)
    · exact h

end Abstract

section MacWilliams
open Classical Polynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ψ" => (ZMod.stdAddChar (N := p))

/-- The local factor `∑_s X^{[s ≠ 0]} ψ(s r)` of the MacWilliams computation. -/
noncomputable def mwE (r : ZMod p) : ℂ[X] :=
  ∑ s : ZMod p, (if s = 0 then 1 else X) * C ((ZMod.stdAddChar (N := p)) (s * r))

lemma mwE_ne {r : ZMod p} (hr : r ≠ 0) : mwE r = mwE (1 : ZMod p) := by
  unfold mwE
  apply Fintype.sum_bijective (fun s => s * r) (Equiv.mulRight₀ r hr).bijective
  intro s
  simp [hr]

/-- The contribution of a codeword `c` with `c x0 = t` and weight `k`. -/
noncomputable def mwF (ι : Type*) [Fintype ι] (t : ZMod p) (k : ℕ) : ℂ[X] :=
  X * C ((ZMod.stdAddChar (N := p)) t) *
    mwE (0 : ZMod p) ^ ((Fintype.card ι - 1) - (k - if t = 0 then 0 else 1)) *
    mwE (1 : ZMod p) ^ (k - if t = 0 then 0 else 1)

lemma mw_term (c : ι → ZMod p) (x0 : ι) :
    ∑ v ∈ univ.filter (fun v : ι → ZMod p => v x0 = 1),
        X ^ (supp v).card * C (ψ (∑ i, v i * c i)) =
      mwF ι (c x0) (supp c).card := by
  -- write each summand as a product over coordinates
  have h1 : ∀ v : ι → ZMod p, X ^ (supp v).card * C (ψ (∑ i, v i * c i)) =
      ∏ i, ((if v i = 0 then 1 else X) * C (ψ (v i * c i))) := by
    intro v
    rw [Finset.prod_mul_distrib, Finset.prod_ite, char_sum, map_prod]
    simp [supp]
  have h2 : univ.filter (fun v : ι → ZMod p => v x0 = 1) =
      Fintype.piFinset (fun i => if i = x0 then ({1} : Finset (ZMod p)) else univ) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hv i
      split_ifs with hi
      · subst hi; simp [hv]
      · simp
    · intro hv
      have := hv x0
      simpa using this
  rw [Finset.sum_congr rfl (fun v _ => h1 v), h2,
    ← Finset.prod_univ_sum (t := fun i => if i = x0 then ({1} : Finset (ZMod p)) else univ)
      (f := fun i s => (if s = 0 then 1 else X) * C (ψ (s * c i))),
    ← Finset.mul_prod_erase univ _ (Finset.mem_univ x0)]
  have h3 : ∀ i ∈ univ.erase x0,
      (∑ s ∈ (if i = x0 then ({1} : Finset (ZMod p)) else univ),
        (if s = 0 then 1 else X) * C (ψ (s * c i))) =
      if c i = 0 then mwE (0 : ZMod p) else mwE (1 : ZMod p) := by
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
    split_ifs with hci
    · rw [hci]; rfl
    · exact mwE_ne hci
  rw [Finset.prod_congr rfl h3, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  simp only [if_true, Finset.sum_singleton, one_ne_zero, if_false, one_mul]
  -- cardinalities
  have hA : ((univ.erase x0).filter (fun i => ¬ c i = 0)).card =
      (supp c).card - (if c x0 = 0 then 0 else 1) := by
    rw [Finset.filter_erase]
    split_ifs with h0
    · rw [Finset.erase_eq_of_notMem (by simp [h0])]; simp [supp]
    · rw [Finset.card_erase_of_mem (by simp [h0])]; simp [supp]
  have hB : ((univ.erase x0).filter (fun i => c i = 0)).card =
      (Fintype.card ι - 1) - ((univ.erase x0).filter (fun i => ¬ c i = 0)).card := by
    have := Finset.card_filter_add_card_filter_not (s := univ.erase x0) (fun i => c i = 0)
    rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ] at this
    omega
  rw [hB, hA, mwF]
  ring

lemma mw_sum_fiber (D : Submodule (ZMod p) (ι → ZMod p)) (x0 : ι) :
    ∑ c ∈ univ.filter (· ∈ D), mwF ι (c x0) (supp c).card =
      ∑ y ∈ (univ : Finset (ZMod p)) ×ˢ range (Fintype.card ι + 1),
        (univ.filter (fun c => c ∈ D ∧ c x0 = y.1 ∧ (supp c).card = y.2)).card •
          mwF ι y.1 y.2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c => (c x0, (supp c).card))
    (t := (univ : Finset (ZMod p)) ×ˢ range (Fintype.card ι + 1))]
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => mwF ι y.1 y.2), Finset.sum_const]
    · congr 2
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [← hc.2]
  · intro c _
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_univ _)

lemma dual_regular (D : Submodule (ZMod p) (ι → ZMod p))
    (hreg : ∀ (t : ZMod p) (k : ℕ) (x0 x1 : ι),
      (univ.filter (fun v => v ∈ D ∧ v x0 = t ∧ (supp v).card = k)).card =
      (univ.filter (fun v => v ∈ D ∧ v x1 = t ∧ (supp v).card = k)).card)
    (k : ℕ) (x0 x1 : ι) :
    (univ.filter (fun v => v ∈ dualSub D ∧ v x0 = 1 ∧ (supp v).card = k)).card =
    (univ.filter (fun v => v ∈ dualSub D ∧ v x1 = 1 ∧ (supp v).card = k)).card := by
  set S := univ.filter (· ∈ D) with hSdef
  let G : ι → ℂ[X] := fun x0 =>
    ∑ v ∈ univ.filter (fun v : ι → ZMod p => v ∈ dualSub D ∧ v x0 = 1), X ^ (supp v).card
  have hG : ∀ x0, G x0 * C (S.card : ℂ) =
      ∑ y ∈ (univ : Finset (ZMod p)) ×ˢ range (Fintype.card ι + 1),
        (univ.filter (fun c => c ∈ D ∧ c x0 = y.1 ∧ (supp c).card = y.2)).card •
          mwF ι y.1 y.2 := by
    intro x0
    rw [← mw_sum_fiber D x0]
    have e1 : G x0 * C (S.card : ℂ) = ∑ v ∈ univ.filter (fun v : ι → ZMod p => v x0 = 1),
        X ^ (supp v).card * C (∑ c ∈ S, ψ (∑ i, v i * c i)) := by
      simp only [hSdef, char_sum_dual]
      simp only [G, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have : v ∈ dualSub D ↔ v ∈ dualCode p (D : Set (ι → ZMod p)) := Iff.rfl
      by_cases h1 : v ∈ dualCode p (D : Set (ι → ZMod p)) <;> by_cases h2 : v x0 = 1 <;>
        simp [h1, h2, this]
    rw [e1]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    exact mw_term c x0
  have hS0 : (C (S.card : ℂ) : ℂ[X]) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero]
    intro h
    have : (0 : ι → ZMod p) ∈ S := by simp [hSdef, D.zero_mem]
    rw [h] at this; simp at this
  have hGG : G x0 = G x1 := by
    apply mul_right_cancel₀ hS0
    rw [hG, hG]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hreg y.1 y.2 x0 x1]
  have hcoef : ∀ x0, (G x0).coeff k =
      ((univ.filter (fun v => v ∈ dualSub D ∧ v x0 = 1 ∧ (supp v).card = k)).card : ℂ) := by
    intro x0
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_boole]
    congr 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩
  have := hcoef x0
  rw [hGG, hcoef x1] at this
  exact_mod_cast this.symm

end MacWilliams

section ParamCount
variable {p e : ℕ} [Fact p.Prime]

local notation "ψ" => (ZMod.stdAddChar (N := p))
local notation "Tr" => Algebra.trace (ZMod p) (GaloisField p e)

lemma param_count (f fstar : GaloisField p e → ZMod p) (K : ℂ) (hK : K ≠ 0)
    (hb : ∀ β, ∑ x, (ψ (f x - Tr (β * x)) : ℂ) = K * ψ (fstar β))
    (t : ZMod p) (k : ℕ) (x0 x1 : GaloisField p e) :
    (univ.filter (fun m => cw f m x0 = t ∧ (supp (cw f m)).card = k)).card =
    (univ.filter (fun m => cw f m x1 = t ∧ (supp (cw f m)).card = k)).card := by
  have hreduce : ∀ x0 : GaloisField p e,
      (univ.filter (fun m => cw f m x0 = t ∧ (supp (cw f m)).card = k)).card =
      ∑ a : ZMod p, ∑ b : GaloisField p e,
        if (supp (cw f (a, b, t - a * f x0 - Tr (b * x0)))).card = k then 1 else 0 := by
    intro x0
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact inner_c f a b x0 t k
  rw [hreduce, hreduce]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases ha : a = 0
  · subst ha
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [wt_cw_zero, wt_cw_zero]
  · have hm0 : algebraMap (ZMod p) (GaloisField p e) a⁻¹ ≠ 0 := by simp [ha]
    have hbij : Function.Bijective
        (fun b : GaloisField p e => -(algebraMap (ZMod p) (GaloisField p e) a⁻¹ * b)) := by
      apply Finite.injective_iff_bijective.mp
      intro b1 b2 h; simp only [neg_inj] at h; exact mul_left_cancel₀ hm0 h
    let WF : ZMod p → ℕ := fun u => (supp (fun x => f x - Tr (0 * x) + (u - fstar 0))).card
    let G : ZMod p → ℕ := fun s => if WF (s + a⁻¹ * t) = k then 1 else 0
    have hx : ∀ x0 : GaloisField p e, ∑ b : GaloisField p e,
        (if (supp (cw f (a, b, t - a * f x0 - Tr (b * x0)))).card = k then 1 else 0) =
        ∑ β : GaloisField p e, G (fstar β + Tr (β * x0) - f x0) := by
      intro x0
      apply Fintype.sum_bijective _ hbij
      intro b
      rw [wt_cw_ne f fstar K hb ha b x0 t]
    rw [hx, hx]
    apply sum_comp_eq_of_char_sum_eq
    apply mul_left_cancel₀ hK
    rw [dual_char_sum f fstar K hb, dual_char_sum f fstar K hb]

end ParamCount

section Design
open Classical
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma supp_smul {r : ZMod p} (hr : r ≠ 0) (v : ι → ZMod p) : supp (r • v) = supp v := by
  ext i; simp [supp, hr]

lemma design_of_regular (D : Submodule (ZMod p) (ι → ZMod p)) (hne : ∃ v ∈ D, v ≠ 0)
    (hreg : ∀ (k : ℕ) (x0 x1 : ι),
      (univ.filter (fun v => v ∈ D ∧ v x0 = 1 ∧ (supp v).card = k)).card =
      (univ.filter (fun v => v ∈ D ∧ v x1 = 1 ∧ (supp v).card = k)).card) :
    MinWeightOneDesign (D : Set (ι → ZMod p)) := by
  have hex : ∃ k, ∃ v ∈ D, v ≠ 0 ∧ (supp v).card = k := by
    obtain ⟨v, hv, hv0⟩ := hne; exact ⟨_, v, hv, hv0, rfl⟩
  obtain ⟨v0, hv0D, hv00, hv0d⟩ := Nat.find_spec hex
  have hle : ∀ v ∈ D, v ≠ 0 → Nat.find hex ≤ (supp v).card :=
    fun v hv hv0 => Nat.find_min' hex ⟨v, hv, hv0, rfl⟩
  generalize Nat.find hex = d at hv0d hle
  have hmin : ∀ v, IsMinWeightWord (D : Set (ι → ZMod p)) v ↔
      v ∈ D ∧ v ≠ 0 ∧ (supp v).card = d := by
    intro v
    constructor
    · rintro ⟨hv, hv0, hvm⟩
      refine ⟨hv, hv0, le_antisymm ?_ (hle v hv hv0)⟩
      rw [← hv0d]; exact hvm v0 hv0D hv00
    · rintro ⟨hv, hv0, hvd⟩
      refine ⟨hv, hv0, fun w hw hw0 => ?_⟩
      rw [hvd]; exact hle w hw hw0
  have hblk : ∀ x0 : ι, Set.ncard {B : Finset ι | x0 ∈ B ∧
      ∃ v, IsMinWeightWord (D : Set (ι → ZMod p)) v ∧ supp v = B} =
      (univ.filter (fun v => v ∈ D ∧ v x0 = 1 ∧ (supp v).card = d)).card := by
    intro x0
    have hset : {B : Finset ι | x0 ∈ B ∧
        ∃ v, IsMinWeightWord (D : Set (ι → ZMod p)) v ∧ supp v = B} =
        supp '' (((univ.filter (fun v => v ∈ D ∧ v x0 = 1 ∧ (supp v).card = d)) :
          Finset (ι → ZMod p)) : Set (ι → ZMod p)) := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
        hmin]
      constructor
      · rintro ⟨hx0, v, ⟨hv, hv0, hvd⟩, rfl⟩
        have hvx : v x0 ≠ 0 := by simpa [supp] using hx0
        refine ⟨(v x0)⁻¹ • v, ⟨D.smul_mem _ hv, ?_, ?_⟩, supp_smul (inv_ne_zero hvx) v⟩
        · simp [hvx]
        · rw [supp_smul (inv_ne_zero hvx) v, hvd]
      · rintro ⟨v, ⟨hv, hvx, hvd⟩, rfl⟩
        refine ⟨by simp [supp, hvx], v, ⟨hv, ?_, hvd⟩, rfl⟩
        intro h; rw [h] at hvx; simp at hvx
    rw [hset, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro v hv w hw hvw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
    by_contra hne'
    have hu : v - w ∈ D := D.sub_mem hv.1 hw.1
    have hu0 : v - w ≠ 0 := sub_ne_zero.mpr hne'
    have hsub : supp (v - w) ⊆ (supp v).erase x0 := by
      intro i hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hi
      rw [Finset.mem_erase]
      constructor
      · rintro rfl; rw [hv.2.1, hw.2.1, sub_self] at hi; exact hi rfl
      · by_contra hiv
        have hvi : v i = 0 := by simpa [supp] using hiv
        have hwi : w i = 0 := by
          have : i ∉ supp w := by rw [← hvw]; exact hiv
          simpa [supp] using this
        rw [hvi, hwi, sub_self] at hi; exact hi rfl
    have h1 := Finset.card_le_card hsub
    have hx0 : x0 ∈ supp v := by simp [supp, hv.2.1]
    have hpos : 0 < (supp v).card := Finset.card_pos.mpr ⟨x0, hx0⟩
    rw [Finset.card_erase_of_mem hx0, hv.2.2] at h1
    rw [hv.2.2] at hpos
    have h2 := hle _ hu hu0
    omega
  obtain ⟨i0, hi0⟩ : ∃ i, v0 i ≠ 0 := by
    by_contra h; push Not at h; exact hv00 (funext h)
  refine ⟨(univ.filter (fun v => v ∈ D ∧ v i0 = 1 ∧ (supp v).card = d)).card, ?_, fun i => ?_⟩
  · apply Finset.card_pos.mpr
    refine ⟨(v0 i0)⁻¹ • v0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨D.smul_mem _ hv0D, by simp [hi0], ?_⟩
    rw [supp_smul (inv_ne_zero hi0)]; exact hv0d
  · rw [hblk, hreg d i i0]

end Design

section Main
open Classical
variable {p e : ℕ} [Fact p.Prime]

/-- The parametrisation `(a, b, c) ↦ (a f(x) + Tr(b x) + c)_x` as a `ZMod p`-linear map. -/
noncomputable def cwLin (f : GaloisField p e → ZMod p) :
    (ZMod p × GaloisField p e × ZMod p) →ₗ[ZMod p] (GaloisField p e → ZMod p) where
  toFun := cw f
  map_add' := by
    intro m n; funext x
    simp only [cw, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, map_add]; ring
  map_smul' := by
    intro r m; funext x
    simp only [cw, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_mul_assoc, map_smul]
    ring

lemma codeCf_eq (f : GaloisField p e → ZMod p) :
    codeCf p e f = (LinearMap.range (cwLin f) : Set (GaloisField p e → ZMod p)) := by
  ext v
  simp only [codeCf, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨a, b, c, rfl⟩; exact ⟨(a, b, c), rfl⟩
  · rintro ⟨⟨a, b, c⟩, rfl⟩; exact ⟨a, b, c, rfl⟩

lemma code_regular (f fstar : GaloisField p e → ZMod p) (K : ℂ) (hK : K ≠ 0)
    (hb : ∀ β, ∑ x, ((ZMod.stdAddChar (N := p)) (f x -
      Algebra.trace (ZMod p) (GaloisField p e) (β * x)) : ℂ) =
      K * (ZMod.stdAddChar (N := p)) (fstar β))
    (t : ZMod p) (k : ℕ) (x0 x1 : GaloisField p e) :
    (univ.filter (fun v => v ∈ LinearMap.range (cwLin f) ∧ v x0 = t ∧ (supp v).card = k)).card =
    (univ.filter (fun v => v ∈ LinearMap.range (cwLin f) ∧ v x1 = t ∧ (supp v).card = k)).card := by
  have hpos : 0 < (univ.filter (fun m => cwLin f m = 0)).card :=
    Finset.card_pos.mpr ⟨0, by simp⟩
  apply Nat.eq_of_mul_eq_mul_right hpos
  have e0 := card_filter_comp_linear (cwLin f) (fun v => v x0 = t ∧ (supp v).card = k)
  have e1 := card_filter_comp_linear (cwLin f) (fun v => v x1 = t ∧ (supp v).card = k)
  have hp := param_count f fstar K hK hb t k x0 x1
  convert e0.symm.trans (hp.trans e1)

lemma three_pow_gt (e : ℕ) (he : 2 ≤ e) : e + 2 < 3 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma dual_nonzero (f : GaloisField p e → ZMod p) (hp2 : p ≠ 2) (he : 2 ≤ e) :
    ∃ v ∈ dualSub (LinearMap.range (cwLin f)), v ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let Λ : (GaloisField p e → ZMod p) →ₗ[ZMod p] (ZMod p × GaloisField p e × ZMod p) :=
    { toFun := fun v => (∑ x, v x * f x, ∑ x, v x • x, ∑ x, v x)
      map_add' := by
        intro v w
        simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk]
      map_smul' := by
        intro r v
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_smul,
          ← Finset.smul_sum, RingHom.id_apply, Prod.smul_mk] }
  have hfin : Module.finrank (ZMod p) (ZMod p × GaloisField p e × ZMod p) <
      Module.finrank (ZMod p) (GaloisField p e → ZMod p) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      GaloisField.finrank p (by omega : e ≠ 0), Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card, GaloisField.card p e (by omega : e ≠ 0)]
    have h1 := three_pow_gt e he
    have h2 : 3 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp3 e
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) hfin)
  refine ⟨v, ?_, hv0⟩
  rw [LinearMap.mem_ker] at hv
  have h1 : ∑ x, v x * f x = 0 := congrArg Prod.fst hv
  have h2 : ∑ x, v x • x = 0 := congrArg (fun q => q.2.1) hv
  have h3 : ∑ x, v x = 0 := congrArg (fun q => q.2.2) hv
  show ∀ c ∈ (LinearMap.range (cwLin f) : Set (GaloisField p e → ZMod p)), ∑ i, v i * c i = 0
  rintro c ⟨⟨a, b, c'⟩, rfl⟩
  have htr : Algebra.trace (ZMod p) (GaloisField p e) (b * ∑ x, v x • x) =
      ∑ x, v x * Algebra.trace (ZMod p) (GaloisField p e) (b * x) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  calc ∑ x, v x * cwLin f (a, b, c') x
      = ∑ x, (a * (v x * f x) + v x * Algebra.trace (ZMod p) (GaloisField p e) (b * x)
          + c' * v x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [cwLin, LinearMap.coe_mk, AddHom.coe_mk, cw]; ring
    _ = a * (∑ x, v x * f x) + Algebra.trace (ZMod p) (GaloisField p e) (b * ∑ x, v x • x)
          + c' * ∑ x, v x := by
        rw [htr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 0 := by rw [h1, h2, h3]; simp

lemma sqrtPStar_ne_zero (p : ℕ) [Fact p.Prime] : sqrtPStar p ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  have hs : (Real.sqrt p : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
    push Not
    exact_mod_cast hp.pos
  unfold sqrtPStar
  split_ifs
  · exact hs
  · exact mul_ne_zero Complex.I_ne_zero hs

end Main

theorem solution : Statement := by
  intro p e _ hp2 he f ε fstar _hRF hbent _hexc
  obtain ⟨hε, hW⟩ := hbent
  have hK : ((ε : ℂ) * sqrtPStar p ^ e) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ (sqrtPStar_ne_zero p))
    rcases hε with rfl | rfl <;> norm_num
  have hb : ∀ β, ∑ x, ((ZMod.stdAddChar (N := p)) (f x -
      Algebra.trace (ZMod p) (GaloisField p e) (β * x)) : ℂ) =
      ((ε : ℂ) * sqrtPStar p ^ e) * (ZMod.stdAddChar (N := p)) (fstar β) := by
    intro β; have := hW β; simp only [zetaPow_eq] at this; exact this
  have hreg := code_regular f fstar _ hK hb
  refine ⟨?_, ?_⟩
  · rw [codeCf_eq]
    refine design_of_regular _ ⟨fun _ => 1, ⟨(0, 0, 1), ?_⟩, ?_⟩ (fun k x0 x1 => hreg 1 k x0 x1)
    · funext x; simp [cwLin, cw]
    · intro h; have := congrFun h 0; simp at this
  · rw [codeCf_eq]
    exact design_of_regular (dualSub _) (dual_nonzero f hp2 he) (dual_regular _ hreg)

end Swarm
