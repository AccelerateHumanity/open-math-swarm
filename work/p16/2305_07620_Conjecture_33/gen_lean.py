import ast
f,A,B=ast.literal_eval(open('/root/lab/tmp/data33.txt').read())
m=len(A)
L=lambda l:"["+", ".join(map(str,l))+"]"
src=f'''import Mathlib

namespace Swarm

open Polynomial

/-- The `q`-integer `[n]_q = 1 + q + ⋯ + q^(n-1)` as a polynomial over `ℤ`. -/
noncomputable def qInt (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, X ^ i

/-- S. C. Billey and J. P. Swanson, *Cyclotomic generating functions*, arXiv:2305.07620,
Conjecture 33: if `a₁ ≤ ⋯ ≤ aₘ` and `b₁ ≤ ⋯ ≤ bₘ` are positive integers and
`f(q) = ∏ₖ [aₖ]_q / [bₖ]_q` is a polynomial with nonnegative integer coefficients, then for every
`ℓ` we have `∑_{{k ≤ ℓ}} aₖ ≥ ∑_{{k ≤ ℓ}} bₖ` and `∑_{{k ≥ ℓ}} aₖ ≥ ∑_{{k ≥ ℓ}} bₖ`.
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
def AL : List ℕ := {L(A)}
/-- Denominator multiset (sorted). -/
def BL : List ℕ := {L(B)}
/-- Coefficients of the quotient `f = Φ₃⁸ Φ₄⁵ Φ₆ Φ₇² Φ₈¹² Φ₉ Φ₁₂¹⁴ Φ₁₄⁵ Φ₁₈`, of degree {len(f)-1}. -/
def FL : List ℤ := {L(f)}

theorem AL_len : AL.length = {m} := by decide
theorem BL_len : BL.length = {m} := by decide

/-- The numerator sequence. -/
def a (k : Fin {m}) : ℕ := AL.getD k 0
/-- The denominator sequence. -/
def b (k : Fin {m}) : ℕ := BL.getD k 0

theorem ofFn_a : List.ofFn a = AL := by decide +kernel
theorem ofFn_b : List.ofFn b = BL := by decide +kernel

theorem prod_eq (g : Fin {m} → ℕ) (G : List ℕ) (h : List.ofFn g = G) :
    ∏ k, qInt (g k) = ofL (qProdL G) := by
  rw [qProdL_eq, ← h, List.map_ofFn, Fin.prod_ofFn]; rfl

theorem key : mulL FL (qProdL BL) = qProdL AL := by decide +kernel

theorem FL_nonneg (i : ℕ) : 0 ≤ FL.getD i 0 := by
  by_cases h : i < {len(f)}
  · have : ∀ i < {len(f)}, 0 ≤ FL.getD i 0 := by decide +kernel
    exact this i h
  · rw [List.getD_eq_default]
    have : FL.length = {len(f)} := by decide +kernel
    omega

theorem solution : ¬ Statement := by
  intro H
  have h := H {m} a b (by decide +kernel) (by decide +kernel)
    (fun i j hij => by
      have : ∀ i j : Fin {m}, i ≤ j → a i ≤ a j := by decide +kernel
      exact this i j hij)
    (fun i j hij => by
      have : ∀ i j : Fin {m}, i ≤ j → b i ≤ b j := by decide +kernel
      exact this i j hij)
    ⟨ofL FL, fun i => by rw [coeff_ofL]; exact FL_nonneg i, by
      rw [prod_eq b BL ofFn_b, prod_eq a AL ofFn_a, ← ofL_mul, key]⟩ ⟨9, by norm_num⟩
  have h1 := h.1
  revert h1
  decide +kernel

end Swarm
'''
open('solution_draft.lean','w').write(src)
