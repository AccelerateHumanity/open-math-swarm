import Mathlib

namespace Swarm

open Polynomial

/-- The `q`-integer `[n]_q = 1 + q + ⋯ + q^(n-1)` as a polynomial over `ℤ`. -/
noncomputable def qInt (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, X ^ i

/-- S. C. Billey and J. P. Swanson, *Cyclotomic generating functions*, arXiv:2305.07620,
Conjecture 33: if `a₁ ≤ ⋯ ≤ aₘ` and `b₁ ≤ ⋯ ≤ bₘ` are positive integers and
`f(q) = ∏ₖ [aₖ]_q / [bₖ]_q` is a polynomial with nonnegative integer coefficients, then for every
`ℓ` we have `∑_{k ≤ ℓ} aₖ ≥ ∑_{k ≤ ℓ} bₖ` and `∑_{k ≥ ℓ} aₖ ≥ ∑_{k ≥ ℓ} bₖ`.
(Indices run over `Fin m`, i.e. are shifted by one. "`f` is a polynomial with nonnegative integer
coefficients equal to the quotient" is expressed as `f * ∏ [bₖ]_q = ∏ [aₖ]_q`.) -/
def Statement : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℕ), (∀ k, 0 < a k) → (∀ k, 0 < b k) → Monotone a → Monotone b →
    (∃ f : ℤ[X], (∀ i, 0 ≤ f.coeff i) ∧ f * ∏ k, qInt (b k) = ∏ k, qInt (a k)) →
    ∀ l : Fin m,
      (∑ k ∈ Finset.univ.filter (· ≤ l), b k ≤ ∑ k ∈ Finset.univ.filter (· ≤ l), a k) ∧
      (∑ k ∈ Finset.univ.filter (l ≤ ·), b k ≤ ∑ k ∈ Finset.univ.filter (l ≤ ·), a k)

/-- The polynomial with a given list of coefficients, constant term first. -/
noncomputable def ofL : List ℤ → ℤ[X]
  | [] => 0
  | c :: l => C c + X * ofL l

/-- Addition of coefficient lists. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], l => l
  | c :: k, [] => c :: k
  | c :: k, d :: l => (c + d) :: addL k l

/-- Multiplication of coefficient lists. -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: k, l => addL (l.map (c * ·)) (0 :: mulL k l)

/-- Product of the coefficient lists of `[n]_q` over a list of `n`. -/
def qProdL : List ℕ → List ℤ
  | [] => [1]
  | n :: l => mulL (List.replicate n 1) (qProdL l)

theorem ofL_add : ∀ k l, ofL (addL k l) = ofL k + ofL l
  | [], l => by simp [addL, ofL]
  | c :: k, [] => by simp [addL, ofL]
  | c :: k, d :: l => by simp only [addL, ofL, ofL_add k l, C_add]; ring

theorem ofL_smul (c : ℤ) : ∀ l, ofL (l.map (c * ·)) = C c * ofL l
  | [] => by simp [ofL]
  | d :: l => by simp only [List.map_cons, ofL, ofL_smul c l, C_mul]; ring

theorem ofL_mul : ∀ k l, ofL (mulL k l) = ofL k * ofL l
  | [], l => by simp [mulL, ofL]
  | c :: k, l => by
    simp only [mulL, ofL, ofL_add, ofL_smul, ofL_mul k l, C_0]; ring

theorem coeff_ofL : ∀ (l : List ℤ) (i : ℕ), (ofL l).coeff i = l.getD i 0
  | [], i => by simp [ofL]
  | c :: l, 0 => by simp [ofL]
  | c :: l, i + 1 => by
    rw [ofL, coeff_add, coeff_C_succ, coeff_X_mul, coeff_ofL l i, zero_add]; rfl

theorem qInt_eq : ∀ n, qInt n = ofL (List.replicate n 1)
  | 0 => by simp [qInt, ofL]
  | n + 1 => by
    rw [qInt, Finset.sum_range_succ', List.replicate_succ, ofL, ← qInt_eq n, qInt,
      Finset.mul_sum]
    simp [pow_succ']; ring

theorem qProdL_eq : ∀ l : List ℕ, ofL (qProdL l) = (l.map qInt).prod
  | [] => by simp [qProdL, ofL]
  | n :: l => by rw [qProdL, ofL_mul, qProdL_eq l, List.map_cons, List.prod_cons, qInt_eq]

/-- Numerator multiset (sorted). -/
def AL : List ℕ := [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 18]
/-- Denominator multiset (sorted). -/
def BL : List ℕ := [1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7]
/-- Coefficients of the quotient `f = Φ₃⁸ Φ₄⁵ Φ₆ Φ₇² Φ₈¹² Φ₉ Φ₁₂¹⁴ Φ₁₄⁵ Φ₁₈`, of degree 186. -/
def FL : List ℤ := [1, 4, 7, 1, 1, 43, 134, 116, 8, 135, 963, 1455, 993, 426, 3934, 8360, 10316, 6263, 14733, 30630, 53482, 49142, 70763, 98676, 192759, 219894, 322230, 348700, 610976, 714981, 1150158, 1203891, 1902094, 2042412, 3372121, 3552224, 5545378, 5570351, 8892074, 9059945, 14360252, 14094588, 21902340, 21171226, 33373123, 32071082, 49728927, 46343378, 71687482, 66456560, 103050742, 93828415, 143591584, 128336557, 197002202, 174687720, 266589165, 231958210, 351727708, 302349005, 458770748, 390060457, 587285400, 491194204, 737456466, 611118504, 914981937, 748548672, 1112828539, 898800210, 1333533888, 1067676646, 1575445059, 1245174259, 1826904388, 1429925072, 2091679906, 1622070032, 2356164397, 1806314977, 2611615795, 1986463883, 2857730130, 2152882100, 3074428390, 2294300849, 3261185149, 2416813415, 3411393455, 2504232456, 3509460169, 2557495508, 3564220174, 2579586076, 3564220174, 2557495508, 3509460169, 2504232456, 3411393455, 2416813415, 3261185149, 2294300849, 3074428390, 2152882100, 2857730130, 1986463883, 2611615795, 1806314977, 2356164397, 1622070032, 2091679906, 1429925072, 1826904388, 1245174259, 1575445059, 1067676646, 1333533888, 898800210, 1112828539, 748548672, 914981937, 611118504, 737456466, 491194204, 587285400, 390060457, 458770748, 302349005, 351727708, 231958210, 266589165, 174687720, 197002202, 128336557, 143591584, 93828415, 103050742, 66456560, 71687482, 46343378, 49728927, 32071082, 33373123, 21171226, 21902340, 14094588, 14360252, 9059945, 8892074, 5570351, 5545378, 3552224, 3372121, 2042412, 1902094, 1203891, 1150158, 714981, 610976, 348700, 322230, 219894, 192759, 98676, 70763, 49142, 53482, 30630, 14733, 6263, 10316, 8360, 3934, 426, 993, 1455, 963, 135, 8, 116, 134, 43, 1, 1, 7, 4, 1]

theorem AL_len : AL.length = 42 := by decide
theorem BL_len : BL.length = 42 := by decide

/-- The numerator sequence. -/
def a (k : Fin 42) : ℕ := AL.getD k 0
/-- The denominator sequence. -/
def b (k : Fin 42) : ℕ := BL.getD k 0

theorem ofFn_a : List.ofFn a = AL := by decide +kernel
theorem ofFn_b : List.ofFn b = BL := by decide +kernel

theorem prod_eq (g : Fin 42 → ℕ) (G : List ℕ) (h : List.ofFn g = G) :
    ∏ k, qInt (g k) = ofL (qProdL G) := by
  rw [qProdL_eq, ← h, List.map_ofFn, Fin.prod_ofFn]; rfl

theorem key : mulL FL (qProdL BL) = qProdL AL := by decide +kernel

theorem FL_nonneg (i : ℕ) : 0 ≤ FL.getD i 0 := by
  by_cases h : i < 187
  · have : ∀ i < 187, 0 ≤ FL.getD i 0 := by decide +kernel
    exact this i h
  · rw [List.getD_eq_default]
    have : FL.length = 187 := by decide +kernel
    omega

theorem solution : ¬ Statement := by
  intro H
  have h := H 42 a b (by decide +kernel) (by decide +kernel)
    (fun i j hij => by
      have : ∀ i j : Fin 42, i ≤ j → a i ≤ a j := by decide +kernel
      exact this i j hij)
    (fun i j hij => by
      have : ∀ i j : Fin 42, i ≤ j → b i ≤ b j := by decide +kernel
      exact this i j hij)
    ⟨ofL FL, fun i => by rw [coeff_ofL]; exact FL_nonneg i, by
      rw [prod_eq b BL ofFn_b, prod_eq a AL ofFn_a, ← ofL_mul, key]⟩ ⟨9, by norm_num⟩
  have h1 := h.1
  revert h1
  decide +kernel

end Swarm
