import Mathlib

namespace Swarm

open Finset

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma jacobiSum_star (χ φ : MulChar F ℂ) :
    jacobiSum χ⁻¹ φ⁻¹ = (starRingEnd ℂ) (jacobiSum χ φ) := by
  rw [← MulChar.star_eq_inv, ← MulChar.star_eq_inv]
  simp only [jacobiSum, map_sum, map_mul, MulChar.star_apply]
  rfl

lemma norm_char_neg_one (χ : MulChar F ℂ) : ‖χ (-1)‖ = 1 := by
  have h : ‖χ (-1)‖ ^ 2 = 1 := by
    rw [← norm_pow, ← map_pow]; simp
  have h0 : 0 ≤ ‖χ (-1)‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖χ (-1)‖ - 1)]

lemma norm_jacobiSum_le (χ φ : MulChar F ℂ) (h : ¬ (χ = 1 ∧ φ = 1)) :
    ‖jacobiSum χ φ‖ ≤ Real.sqrt (Fintype.card F) := by
  have hq1 : (1:ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  by_cases hχ : χ = 1
  · have hφ : φ ≠ 1 := fun h' => h ⟨hχ, h'⟩
    subst hχ
    rw [jacobiSum_one_nontrivial hφ]; simpa using hq1
  by_cases hφ : φ = 1
  · subst hφ
    rw [jacobiSum_comm, jacobiSum_one_nontrivial hχ]; simpa using hq1
  by_cases hχφ : χ * φ = 1
  · have : φ = χ⁻¹ := eq_inv_of_mul_eq_one_right hχφ
    subst this
    rw [jacobiSum_nontrivial_inv hχ, norm_neg, norm_char_neg_one]; exact hq1
  have hc : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]; exact (CharP.ringChar_ne_zero_of_finite F).symm
  have H := jacobiSum_mul_jacobiSum_inv hc hχ hφ hχφ
  rw [jacobiSum_star, Complex.mul_conj] at H
  have H2 : ‖jacobiSum χ φ‖ ^ 2 = (Fintype.card F : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast H
  rw [← H2, Real.sqrt_sq (norm_nonneg _)]


/-- For a nonzero `a` in a field `F`, `coset F n a = a · X₀`, where `X₀ = {y ^ n : y ≠ 0}` is the
group of nonzero `n`-th powers. When `n ∣ #F - 1`, `X₀` is the unique subgroup of index `n` of
`Fˣ`, and the sets `coset F n a` (for `a ≠ 0`) are its `n` cosets `X₀, …, X_{n-1}`. -/
def coset (F : Type) [Field F] (n : ℕ) (a : F) : Set F := {x | ∃ y : F, y ≠ 0 ∧ a * y ^ n = x}

lemma exists_char (n : ℕ) (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card F - 1) :
    ∃ χ : MulChar F ℂ, (∀ j, 0 < j → j < n → χ ^ j ≠ 1) ∧
      (∀ x : F, x ∉ coset F n 1 → ∑ j ∈ range n, (χ ^ j) x = 0) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hn0 : n ≠ 0 := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  let u : ℂˣ := (hζ.isUnit hn0).unit
  have hu : u ∈ rootsOfUnity (Fintype.card Fˣ) ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff]
    push_cast
    simp only [u, IsUnit.unit_spec]
    exact (hζ.pow_eq_one_iff_dvd _).mpr (Fintype.card_units (α := F) ▸ hdvd)
  let χ : MulChar F ℂ := MulChar.ofRootOfUnity hu hg
  have hχg : χ g = ζ := by
    have := MulChar.ofRootOfUnity_spec hu hg
    simp only [χ]; rw [this]; simp [u]
  have hpow : ∀ k : ℕ, χ ((g ^ k : Fˣ) : F) = ζ ^ k := by
    intro k; rw [Units.val_pow_eq_pow_val, map_pow, hχg]
  refine ⟨χ, ?_, ?_⟩
  · intro j hj0 hjn h
    have h1 : (χ ^ j) (g : F) = (1 : MulChar F ℂ) (g : F) := by rw [h]
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hχg] at h1
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) hjn h1
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      apply Finset.sum_eq_zero
      intro j _
      exact MulChar.map_zero _
    · let v : Fˣ := Units.mk0 x hx0
      have hv : v ∈ Submonoid.powers g := (mem_powers_iff_mem_zpowers).mpr (hg v)
      obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.mp hv
      have hxv : x = ((g ^ k : Fˣ) : F) := by rw [hk]; rfl
      have hne : ζ ^ k ≠ 1 := by
        intro h1
        obtain ⟨m, rfl⟩ := (hζ.pow_eq_one_iff_dvd k).mp h1
        apply hx
        refine ⟨((g ^ m : Fˣ) : F), Units.ne_zero _, ?_⟩
        rw [one_mul, hxv, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
      have hsum : ∀ j, (χ ^ j) x = (ζ ^ k) ^ j := by
        intro j
        rw [hxv, MulChar.pow_apply_coe, hpow]
      simp_rw [hsum]
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]


open Pointwise in
/-- Comer's finite field method gives a representation of the `n`-colour (Ramsey) algebra
`E_{n+1}({2,3})` over the finite field `F` when the following hold. `n ∣ #F - 1`, and for the
cosets `Xᵢ` of the index-`n` subgroup `X₀` of `Fˣ`, with atoms `Rᵢ = {(x,y) : x - y ∈ Xᵢ}`:
* every `Xᵢ` is symmetric, `-Xᵢ = Xᵢ` (all atoms symmetric);
* `Xᵢ + Xᵢ = F \ Xᵢ` (that is, `Rᵢ ; Rᵢ = 1' + ∑_{j ≠ i} Rⱼ`: no monochromatic triangle, and
  every other cycle `iij` is present);
* `Xᵢ + Xⱼ = F \ {0}` for `Xᵢ ≠ Xⱼ` (that is, `Rᵢ ; Rⱼ = 0'`). -/
def IsComerRamseyRep (F : Type) [Field F] [Fintype F] (n : ℕ) : Prop :=
  n ∣ Fintype.card F - 1 ∧
  (∀ a : F, a ≠ 0 → -coset F n a = coset F n a) ∧
  (∀ a : F, a ≠ 0 → coset F n a + coset F n a = (coset F n a)ᶜ) ∧
  (∀ a b : F, a ≠ 0 → b ≠ 0 → coset F n a ≠ coset F n b → coset F n a + coset F n b = {0}ᶜ)

open Pointwise in
theorem no_rep (n : ℕ) (hn : 1 ≤ n) (hq : n ^ 4 + 5 < Fintype.card F)
    (hrep : IsComerRamseyRep F n) : False := by
  obtain ⟨hdvd, -, hmono, -⟩ := hrep
  obtain ⟨χ, hχ1, hχ2⟩ := exists_char (F := F) n hn hdvd
  have h1mem : (1 : F) ∈ coset F n 1 := ⟨1, one_ne_zero, by simp⟩
  have key : ∀ x : F, (∑ j ∈ range n, (χ ^ j) x) * (∑ k ∈ range n, (χ ^ k) (1 - x)) = 0 := by
    intro x
    by_cases hx : x ∈ coset F n 1
    · by_cases hx' : 1 - x ∈ coset F n 1
      · exfalso
        have : x + (1 - x) ∈ coset F n 1 + coset F n 1 := Set.add_mem_add hx hx'
        rw [hmono 1 one_ne_zero, add_sub_cancel] at this
        exact this h1mem
      · rw [hχ2 _ hx', mul_zero]
    · rw [hχ2 _ hx, zero_mul]
  have hT : ∑ p ∈ range n ×ˢ range n, jacobiSum (χ ^ p.1) (χ ^ p.2) = 0 := by
    calc ∑ p ∈ range n ×ˢ range n, jacobiSum (χ ^ p.1) (χ ^ p.2)
        = ∑ x : F, ∑ p ∈ range n ×ˢ range n, (χ ^ p.1) x * (χ ^ p.2) (1 - x) := by
          simp only [jacobiSum]; rw [Finset.sum_comm]
      _ = ∑ x : F, (∑ j ∈ range n, (χ ^ j) x) * (∑ k ∈ range n, (χ ^ k) (1 - x)) := by
          congr 1; ext x; rw [Finset.sum_mul_sum, Finset.sum_product]
      _ = 0 := Finset.sum_eq_zero (fun x _ => key x)
  have hmem : ((0 : ℕ), (0 : ℕ)) ∈ range n ×ˢ range n := by
    simp only [Finset.mem_product, Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ hmem] at hT
  simp only [pow_zero, jacobiSum_one_one] at hT
  set R := ∑ p ∈ (range n ×ˢ range n).erase (0, 0), jacobiSum (χ ^ p.1) (χ ^ p.2)
  set s := Real.sqrt (Fintype.card F)
  have hR : ‖R‖ ≤ ((range n ×ˢ range n).erase (0, 0)).card * s := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    apply norm_jacobiSum_le
    rintro ⟨h1, h2⟩
    simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_range, ne_eq] at hp
    obtain ⟨hp0, hp1, hp2⟩ := hp
    apply hp0
    have a1 : p.1 = 0 := by
      by_contra h; exact hχ1 p.1 (by omega) hp1 h1
    have a2 : p.2 = 0 := by
      by_contra h; exact hχ1 p.2 (by omega) hp2 h2
    exact Prod.ext a1 a2
  have hcard : ((range n ×ˢ range n).erase (0, 0)).card = n * n - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_product, Finset.card_range]
  rw [hcard] at hR
  have hRe : ((Fintype.card F : ℝ) - 2) ≤ ‖R‖ := by
    have : R = -((Fintype.card F : ℂ) - 2) := by linear_combination hT
    rw [this, norm_neg]
    have := Complex.re_le_norm ((Fintype.card F : ℂ) - 2)
    simpa using this
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n * n - 1 : ℕ) : ℝ) = (n : ℝ) * n - 1 := by
    rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_one]
  rw [hcast] at hR
  have hqr : (n : ℝ) ^ 4 + 5 < Fintype.card F := by exact_mod_cast hq
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = Fintype.card F := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsn : (n : ℝ) * n ≤ s := by
    by_contra h
    rw [not_le] at h
    have : s * s < (n * n) * (n * n) := by nlinarith
    nlinarith
  nlinarith

/-- Problem 4 of J. F. Alm, "Monk algebras and representability" (arXiv:2501.07332):
"Does there exist a representation of an n-color algebra over a field of order p^k, k > 1,
where p^k > n^4 + 5?" Here a representation over a field means one obtained by Comer's
finite field method (the setting of the paper), formalised as `IsComerRamseyRep`. -/
def Statement : Prop :=
  ∃ (n p k : ℕ) (F : Type) (_ : Field F) (_ : Fintype F),
    1 ≤ n ∧ p.Prime ∧ 1 < k ∧ Fintype.card F = p ^ k ∧ n ^ 4 + 5 < p ^ k ∧
      IsComerRamseyRep F n

/-- The answer is no: in fact no finite field of order `q > n ^ 4 + 5` works. -/
theorem solution : ¬ Statement := by
  rintro ⟨n, p, k, F, _, _, hn, -, -, hcard, hq, hrep⟩
  classical
  exact no_rep (F := F) n hn (hcard ▸ hq) hrep

end Swarm
