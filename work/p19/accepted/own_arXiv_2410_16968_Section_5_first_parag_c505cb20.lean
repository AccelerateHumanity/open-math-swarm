import Mathlib

namespace Swarm
open Finset Filter

/-! ### Definitions from the paper -/

section defs
variable {σ : ℕ} [NeZero σ]

/-- The letter at position `i` (counted from `0`) of the word `s` of length `n` over the alphabet
`Fin σ`. Positions outside the word never matter below; they get the junk value `0`. -/
def letter {n : ℕ} (s : Fin n → Fin σ) (i : ℕ) : Fin σ := if h : i < n then s ⟨i, h⟩ else 0

/-- The `k`-mer (factor of length `k`) of the word `s` that starts at position `i`. -/
def kmer (k : ℕ) {n : ℕ} (s : Fin n → Fin σ) (i : ℕ) : Fin k → Fin σ := fun j => letter s (i + j)

/-- A linear order on the `σ ^ k` words of length `k`, given by the rank of each word. Every linear
order has exactly one ranking, so a uniformly random ranking is a uniformly random linear order. -/
abbrev KOrder (σ k : ℕ) : Type := (Fin k → Fin σ) ≃ Fin (σ ^ k)

/-- In the window of `w` consecutive `k`-mers of `s` that start at `j, …, j + w - 1`, the minimizer
with order `ρ` selects the position `i`: the `k`-mer at `i` is `ρ`-minimal in the window, and `i` is
the leftmost position with this property. -/
def Selects {k : ℕ} (ρ : KOrder σ k) (w : ℕ) {n : ℕ} (s : Fin n → Fin σ) (j i : ℕ) : Prop :=
  j ≤ i ∧ i < j + w ∧ (∀ l, j ≤ l → l < j + w → ρ (kmer k s i) ≤ ρ (kmer k s l)) ∧
    ∀ l, j ≤ l → l < i → ρ (kmer k s i) < ρ (kmer k s l)

open Classical in
/-- The set of positions of `s` marked by the minimizer with order `ρ`: those selected in some
window. The window that starts at `j` has `w + k - 1` letters and has to fit into `s`. -/
noncomputable def marked {k : ℕ} (ρ : KOrder σ k) (w : ℕ) {n : ℕ} (s : Fin n → Fin σ) : Finset ℕ :=
  (range n).filter fun i => ∃ j, j + (w + k - 1) ≤ n ∧ Selects ρ w s j i

/-- The expected fraction of marked positions in a uniformly random word of length `n`. -/
noncomputable def expectedDensity {k : ℕ} (ρ : KOrder σ k) (w n : ℕ) : ℝ :=
  (∑ s : Fin n → Fin σ, ((marked ρ w s).card : ℝ) / n) / (σ : ℝ) ^ n

/-- The density of the minimizer with order `ρ`: the limit of the expected density for words of
length `n → ∞`. (The limit exists: see `tendsto_expectedDensity`.) -/
noncomputable def density {k : ℕ} (ρ : KOrder σ k) (w : ℕ) : ℝ :=
  limUnder atTop fun n => expectedDensity ρ w n

variable (σ) in
/-- `DR_σ(k, w)`: the expectation of the density for a uniformly random order on the `k`-mers. -/
noncomputable def DR (k w : ℕ) : ℝ :=
  (∑ ρ : KOrder σ k, density ρ w) / (Fintype.card (KOrder σ k) : ℝ)

end defs

/-- S. Golan and A. M. Shur, "Expected Density of Random Minimizers", arXiv:2410.16968, Section 5,
first paragraph, with Remark 2: for every alphabet size `σ ≥ 2` the density `DR_σ(k, w)`, `w ≤ k`,
passes the value `2 / (w + 1)` only once. That is, a single constant `W` (depending on `σ` only)
separates the window sizes `2 ≤ w < W`, where the density is larger than `2 / (w + 1)`, from the
window sizes `w ≥ W`, where it is smaller. (For `w = 1` the density is `1 = 2 / (w + 1)`.) -/
def Statement : Prop :=
  ∀ (σ : ℕ) [NeZero σ], 2 ≤ σ → ∃ W : ℕ, 2 < W ∧ ∀ k w : ℕ, 2 ≤ w → w ≤ k →
    (w < W → 2 / ((w : ℝ) + 1) < DR σ k w) ∧ (W ≤ w → DR σ k w < 2 / ((w : ℝ) + 1))


/-! ### Part I: the sign of the deviation -/

/-- proportion of non-primitive words -/
noncomputable def rh (P : ℕ → ℕ) (s : ℝ) (p : ℕ) : ℝ := 1 - (P p : ℝ) / s ^ p

/-- normalised increment -/
noncomputable def TT (P : ℕ → ℕ) (s : ℝ) (w : ℕ) : ℝ :=
  w + w * s * rh P s (w + 1) - ∑ p ∈ Icc 1 w, rh P s p * (2 * s + ((w : ℝ) - 2 * p) * (s - 1))

section
variable {P : ℕ → ℕ} {σ : ℕ} (hσ : 2 ≤ σ) (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = σ ^ n)
include hP

lemma P_eq (n : ℕ) (hn : 1 ≤ n) : P n + ∑ d ∈ n.properDivisors, P d = σ ^ n := by
  rw [← hP n hn, ← Nat.cons_self_properDivisors (by omega : n ≠ 0), sum_cons]

lemma P_le (n : ℕ) (hn : 1 ≤ n) : P n ≤ σ ^ n := by
  have := P_eq hP n hn; omega

include hσ in
lemma np_le (n : ℕ) (hn : 1 ≤ n) : ∑ d ∈ n.properDivisors, P d ≤ 2 * σ ^ (n / 2) := by
  have h1 : ∑ d ∈ n.properDivisors, P d ≤ ∑ d ∈ Icc 1 (n / 2), σ ^ d := by
    calc _ ≤ ∑ d ∈ n.properDivisors, σ ^ d := by
          refine sum_le_sum fun d hd => P_le hP d (Nat.pos_of_mem_properDivisors hd)
      _ ≤ _ := by
          refine sum_le_sum_of_subset fun d hd => ?_
          have h0 := Nat.pos_of_mem_properDivisors hd
          rw [Nat.mem_properDivisors] at hd
          obtain ⟨⟨c, rfl⟩, h2⟩ := hd
          have : 2 ≤ c := by
            by_contra h
            have : c ≤ 1 := by omega
            nlinarith
          rw [mem_Icc]
          refine ⟨h0, ?_⟩
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          nlinarith
  refine h1.trans ?_
  generalize n / 2 = h
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_Icc_succ_top (by omega)]
    have : σ ^ h * 2 ≤ σ ^ (h+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hσ
    omega

include hσ in
lemma rh_eq (n : ℕ) (hn : 1 ≤ n) :
    rh P σ n = (∑ d ∈ n.properDivisors, (P d : ℝ)) / (σ:ℝ) ^ n := by
  have h := P_eq hP n hn
  have h' : (P n : ℝ) + ∑ d ∈ n.properDivisors, (P d : ℝ) = (σ:ℝ) ^ n := by exact_mod_cast h
  have : (0:ℝ) < (σ:ℝ) ^ n := by positivity
  unfold rh
  rw [eq_div_iff this.ne', sub_mul, div_mul_cancel₀ _ this.ne']
  linarith

include hσ in
lemma rh_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ rh P σ n := by
  rw [rh_eq hσ hP n hn]; positivity

include hσ in
lemma rh_le (n h : ℕ) (hn : 1 ≤ n) (hh : 2 * h ≤ n + 1) : rh P σ n ≤ 2 / (σ:ℝ) ^ h := by
  rw [rh_eq hσ hP n hn]
  have h0 : (0:ℝ) < σ := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (∑ d ∈ n.properDivisors, (P d : ℝ)) ≤ 2 * (σ:ℝ) ^ (n/2) := by
    exact_mod_cast np_le hσ hP n hn
  calc _ ≤ 2 * (σ:ℝ) ^ (n/2) * (σ:ℝ)^h := by gcongr
    _ = 2 * (σ:ℝ) ^ (n/2 + h) := by rw [pow_add]; ring
    _ ≤ _ := by
      gcongr
      · exact_mod_cast (by omega : 1 ≤ σ)
      · omega

lemma P1 : (P 1 : ℝ) = σ := by
  have := P_eq hP 1 le_rfl
  rw [show Nat.properDivisors 1 = ∅ by decide] at this
  simp at this; exact_mod_cast this
lemma P2 : (P 2 : ℝ) = σ^2 - σ := by
  have := P_eq hP 2 (by norm_num)
  rw [show Nat.properDivisors 2 = {1} by decide] at this
  have h : (P 2 : ℝ) + P 1 = (σ:ℝ)^2 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP]
lemma P3 : (P 3 : ℝ) = σ^3 - σ := by
  have := P_eq hP 3 (by norm_num)
  rw [show Nat.properDivisors 3 = {1} by decide] at this
  have h : (P 3 : ℝ) + P 1 = (σ:ℝ)^3 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP]
lemma P4 : (P 4 : ℝ) = σ^4 - σ^2 := by
  have := P_eq hP 4 (by norm_num)
  rw [show Nat.properDivisors 4 = {1,2} by decide] at this
  have h : (P 4 : ℝ) + (P 1 + P 2) = (σ:ℝ)^4 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP]
lemma P5 : (P 5 : ℝ) = σ^5 - σ := by
  have := P_eq hP 5 (by norm_num)
  rw [show Nat.properDivisors 5 = {1} by decide] at this
  have h : (P 5 : ℝ) + P 1 = (σ:ℝ)^5 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP]
lemma P6 : (P 6 : ℝ) = σ^6 - σ^3 - σ^2 + σ := by
  have := P_eq hP 6 (by norm_num)
  rw [show Nat.properDivisors 6 = {1,2,3} by decide] at this
  have h : (P 6 : ℝ) + (P 1 + (P 2 + P 3)) = (σ:ℝ)^6 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP, P3 hP]
lemma P7 : (P 7 : ℝ) = σ^7 - σ := by
  have := P_eq hP 7 (by norm_num)
  rw [show Nat.properDivisors 7 = {1} by decide] at this
  have h : (P 7 : ℝ) + P 1 = (σ:ℝ)^7 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP]
lemma P8 : (P 8 : ℝ) = σ^8 - σ^4 := by
  have := P_eq hP 8 (by norm_num)
  rw [show Nat.properDivisors 8 = {1,2,4} by decide] at this
  have h : (P 8 : ℝ) + (P 1 + (P 2 + P 4)) = (σ:ℝ)^8 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP, P4 hP]
lemma P9 : (P 9 : ℝ) = σ^9 - σ^3 := by
  have := P_eq hP 9 (by norm_num)
  rw [show Nat.properDivisors 9 = {1,3} by decide] at this
  have h : (P 9 : ℝ) + (P 1 + P 3) = (σ:ℝ)^9 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP, P3 hP]
lemma P10 : (P 10 : ℝ) = σ^10 - σ^5 - σ^2 + σ := by
  have := P_eq hP 10 (by norm_num)
  rw [show Nat.properDivisors 10 = {1,2,5} by decide] at this
  have h : (P 10 : ℝ) + (P 1 + (P 2 + P 5)) = (σ:ℝ)^10 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP, P5 hP]
lemma P11 : (P 11 : ℝ) = σ^11 - σ := by
  have := P_eq hP 11 (by norm_num)
  rw [show Nat.properDivisors 11 = {1} by decide] at this
  have h : (P 11 : ℝ) + P 1 = (σ:ℝ)^11 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP]
lemma P12 : (P 12 : ℝ) = σ^12 - σ^6 - σ^4 + σ^2 := by
  have := P_eq hP 12 (by norm_num)
  rw [show Nat.properDivisors 12 = {1,2,3,4,6} by decide] at this
  have h : (P 12 : ℝ) + (P 1 + (P 2 + (P 3 + (P 4 + P 6)))) = (σ:ℝ)^12 := by
    exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP, P3 hP, P4 hP, P6 hP]
lemma P13 : (P 13 : ℝ) = σ^13 - σ := by
  have := P_eq hP 13 (by norm_num)
  rw [show Nat.properDivisors 13 = {1} by decide] at this
  have h : (P 13 : ℝ) + P 1 = (σ:ℝ)^13 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP]
lemma P14 : (P 14 : ℝ) = σ^14 - σ^7 - σ^2 + σ := by
  have := P_eq hP 14 (by norm_num)
  rw [show Nat.properDivisors 14 = {1,2,7} by decide] at this
  have h : (P 14 : ℝ) + (P 1 + (P 2 + P 7)) = (σ:ℝ)^14 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP, P7 hP]
lemma P15 : (P 15 : ℝ) = σ^15 - σ^5 - σ^3 + σ := by
  have := P_eq hP 15 (by norm_num)
  rw [show Nat.properDivisors 15 = {1,3,5} by decide] at this
  have h : (P 15 : ℝ) + (P 1 + (P 3 + P 5)) = (σ:ℝ)^15 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP, P3 hP, P5 hP]
lemma P16 : (P 16 : ℝ) = σ^16 - σ^8 := by
  have := P_eq hP 16 (by norm_num)
  rw [show Nat.properDivisors 16 = {1,2,4,8} by decide] at this
  have h : (P 16 : ℝ) + (P 1 + (P 2 + (P 4 + P 8))) = (σ:ℝ)^16 := by
    exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP, P4 hP, P8 hP]
lemma P17 : (P 17 : ℝ) = σ^17 - σ := by
  have := P_eq hP 17 (by norm_num)
  rw [show Nat.properDivisors 17 = {1} by decide] at this
  have h : (P 17 : ℝ) + P 1 = (σ:ℝ)^17 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP]
lemma P18 : (P 18 : ℝ) = σ^18 - σ^9 - σ^6 + σ^3 := by
  have := P_eq hP 18 (by norm_num)
  rw [show Nat.properDivisors 18 = {1,2,3,6,9} by decide] at this
  have h : (P 18 : ℝ) + (P 1 + (P 2 + (P 3 + (P 6 + P 9)))) = (σ:ℝ)^18 := by
    exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP, P3 hP, P6 hP, P9 hP]
lemma P19 : (P 19 : ℝ) = σ^19 - σ := by
  have := P_eq hP 19 (by norm_num)
  rw [show Nat.properDivisors 19 = {1} by decide] at this
  have h : (P 19 : ℝ) + P 1 = (σ:ℝ)^19 := by exact_mod_cast (by simpa using this)
  linarith [P1 hP]
lemma P20 : (P 20 : ℝ) = σ^20 - σ^10 - σ^4 + σ^2 := by
  have := P_eq hP 20 (by norm_num)
  rw [show Nat.properDivisors 20 = {1,2,4,5,10} by decide] at this
  have h : (P 20 : ℝ) + (P 1 + (P 2 + (P 4 + (P 5 + P 10)))) = (σ:ℝ)^20 := by
    exact_mod_cast (by simpa using this)
  linarith [P1 hP, P2 hP, P4 hP, P5 hP, P10 hP]

omit hP in
lemma TT_succ (s : ℝ) (w : ℕ) : TT P s (w+1) - TT P s w =
    1 + (w+1) * s * rh P s (w+2) - (s + w + 1) * rh P s (w+1)
      - (s-1) * ∑ p ∈ Icc 1 w, rh P s p := by
  unfold TT
  rw [sum_Icc_succ_top (by omega), mul_sum]
  have : ∑ p ∈ Icc 1 w, rh P s p * (2 * s + (((w+1:ℕ) : ℝ) - 2 * p) * (s - 1))
      = ∑ p ∈ Icc 1 w, rh P s p * (2 * s + ((w : ℝ) - 2 * p) * (s - 1))
        + ∑ p ∈ Icc 1 w, (s-1) * rh P s p := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun p _ => ?_
    push_cast; ring
  rw [this]; push_cast; ring

include hσ in
lemma sum_rh_ge (w : ℕ) (hw : 8 ≤ w) :
    ∑ p ∈ Icc 1 8, rh P σ p ≤ ∑ p ∈ Icc 1 w, rh P σ p :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hw)
    fun i hi _ => rh_nonneg hσ hP i (mem_Icc.1 hi).1

omit hP in
lemma growth (b h : ℕ) (hb : 3 ≤ b) (h0 : 5 ≤ h) (h1 : 5 ≤ b ∨ 8 ≤ h) : 4 * h + 2 ≤ b ^ (h-3) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 5 := ⟨h-5, by omega⟩
  rw [show m + 5 - 3 = m + 2 by omega]
  rcases h1 with h1 | h1
  · have : 5 ^ (m+2) ≤ b^(m+2) := Nat.pow_le_pow_left h1 _
    refine le_trans ?_ this
    clear h0
    induction m with
    | zero => norm_num
    | succ m ih => 
      have := ih (Nat.pow_le_pow_left h1 _)
      rw [show m+1+2 = (m+2)+1 by ring, pow_succ]; omega
  · have : 3 ^ (m+2) ≤ b^(m+2) := Nat.pow_le_pow_left hb _
    refine le_trans ?_ this
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m-3, by omega⟩
    clear h0 this h1
    induction j with
    | zero => norm_num
    | succ m ih =>
      rw [show m+1+3+2 = (m+3+2)+1 by ring, pow_succ]
      generalize 3 ^ (m+3+2) = x at *
      omega

omit hP in
lemma growth2 (h : ℕ) (h1 : 8 ≤ h) : 7 * (4 * h + 2) ≤ 2 ^ h := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 8 := ⟨h-8, by omega⟩
  clear h1
  induction m with
  | zero => norm_num
  | succ m ih => rw [show m+1+8 = (m+8)+1 by ring, pow_succ]; omega

include hσ in
/-- the normalised increment strictly decreases -/
lemma TT_anti (w : ℕ) (hw : 10 ≤ w) (hw' : 5 ≤ σ ∨ 16 ≤ w) : TT P σ (w+1) < TT P σ w := by
  have key := TT_succ (P := P) (σ:ℝ) w
  have hsum := sum_rh_ge hσ hP w (by omega)
  have hs : (2:ℝ) ≤ σ := by exact_mod_cast hσ
  have hs0 : (0:ℝ) < σ := by linarith
  have hn := rh_nonneg hσ hP (w+1) (by omega)
  have hn' : 0 ≤ ((σ:ℝ) + w + 1) * rh P σ (w+1) := by positivity
  have hexp : (σ:ℝ) * (∑ p ∈ Icc 1 8, rh P σ p) ≥ 1 + 2/σ + 1/(σ:ℝ)^2 + 2/σ^3 := by
    have : ∑ p ∈ Icc 1 8, rh P σ p = 1/(σ:ℝ) + 2/(σ:ℝ)^2 + 1/(σ:ℝ)^3 + 3/(σ:ℝ)^4 - 1/(σ:ℝ)^5 + 1/(σ:ℝ)^6 := by
      simp only [rh, sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num),
        sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num),
        sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num),
        sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
      norm_num only
      rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP]
      field_simp
      ring
    rw [this, ge_iff_le, ← sub_nonneg]
    have : (σ:ℝ) * (1/(σ:ℝ) + 2/(σ:ℝ)^2 + 1/(σ:ℝ)^3 + 3/(σ:ℝ)^4 - 1/(σ:ℝ)^5 + 1/(σ:ℝ)^6) - (1 + 2/σ + 1/(σ:ℝ)^2 + 2/σ^3)
      = (σ^2 - σ + 1)/(σ:ℝ)^5 := by field_simp; ring
    rw [this]; apply div_nonneg _ (by positivity); nlinarith
  set S := ∑ p ∈ Icc 1 w, rh P σ p
  have hS : ((σ:ℝ)-1) * S ≥ ((σ:ℝ)-1)/σ * (1 + 2/σ + 1/(σ:ℝ)^2 + 2/σ^3) := by
    have : ((σ:ℝ)-1) * S = ((σ:ℝ)-1)/σ * (σ * S) := by field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) hs0.le)
    refine hexp.le.trans (by gcongr)
  -- the last term
  obtain ⟨h, hh1, hh2⟩ : ∃ h, 2 * h ≤ w + 1 ∧ w ≤ 2 * h := ⟨(w+1)/2, by omega, by omega⟩
  have hr := rh_le hσ hP (w+2) (h+1) (by omega) (by omega)
  have hr0 := rh_nonneg hσ hP (w+2) (by omega)
  have hr2 : ((w:ℝ)+1) * σ * rh P σ (w+2) ≤ (4 * h + 2) / (σ:ℝ)^h := by
    have hwh : (w:ℝ) ≤ 2 * h := by exact_mod_cast hh2
    calc _ ≤ ((2*h:ℝ)+1) * σ * (2 / (σ:ℝ)^(h+1)) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp; ring
  rcases Nat.lt_or_ge 2 σ with h3 | h3
  · have hg := growth σ h h3 (by omega) (by omega)
    have hg' : (4 * h + 2 : ℝ) ≤ (σ:ℝ)^(h-3) := by exact_mod_cast hg
    have : (4 * h + 2 : ℝ) / (σ:ℝ)^h ≤ 1/(σ:ℝ)^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc _ ≤ (σ:ℝ)^(h-3) * (σ:ℝ)^3 := by gcongr
        _ = _ := by rw [← pow_add]; congr 1; omega
    have h3' : (3:ℝ) ≤ σ := by exact_mod_cast h3
    have : 1 + 1/(σ:ℝ)^3 < ((σ:ℝ)-1)/σ * (1 + 2/σ + 1/(σ:ℝ)^2 + 2/σ^3) := by
      rw [← sub_pos]
      have : ((σ:ℝ)-1)/σ * (1 + 2/σ + 1/(σ:ℝ)^2 + 2/σ^3) - (1 + 1/(σ:ℝ)^3) = (σ^3 - σ^2 - 2)/(σ:ℝ)^4 := by
        field_simp; ring
      rw [this]; apply div_pos _ (by positivity); nlinarith [sq_nonneg ((σ:ℝ))]
    linarith
  · have h2 : σ = 2 := by omega
    subst h2
    have hg := growth2 h (by omega)
    have hg' : 7 * (4 * h + 2 : ℝ) ≤ (2:ℝ)^h := by exact_mod_cast hg
    have : (4 * h + 2 : ℝ) / ((2:ℕ):ℝ)^h ≤ 1/7 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
    norm_num at hS key hr2 this hn' ⊢
    linarith

end

section
variable {P : ℕ → ℕ} {σ : ℕ} (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = σ ^ n)
include hP

lemma TTs1 (h6 : 6 ≤ σ) : 0 < TT P σ 1 ∧ TT P σ 1 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 1 = (2*(σ:ℝ) : ℝ) / (σ:ℝ) ^ 1 := by
    unfold TT
    simp only [Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6) : ℝ) = 2*t + 12 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^1 - (2*(t + 6) : ℝ) = t + 6 := by ring
    rw [this]; positivity

lemma TTs2 (h6 : 6 ≤ σ) : 0 < TT P σ 2 ∧ TT P σ 2 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 2 = (2*(σ:ℝ)^2 : ℝ) / (σ:ℝ) ^ 2 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^2 : ℝ) = 2*t^2 + 24*t + 72 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^2 - (2*(t + 6)^2 : ℝ) = t^2 + 12*t + 36 := by ring
    rw [this]; positivity

lemma TTs3 (h6 : 6 ≤ σ) : 0 < TT P σ 3 ∧ TT P σ 3 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 3 = (2*(σ:ℝ)^3 + 3*(σ:ℝ)^2 - 3*(σ:ℝ) : ℝ) / (σ:ℝ) ^ 3 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP, P4 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^3 + 3*(t + 6)^2 - 3*(t + 6) : ℝ) = 2*t^3 + 39*t^2 + 249*t + 522 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^3 - (2*(t + 6)^3 + 3*(t + 6)^2 - 3*(t + 6) : ℝ) = t^3 + 15*t^2 + 75*t + 126 := by ring
    rw [this]; positivity

lemma TTs4 (h6 : 6 ≤ σ) : 0 < TT P σ 4 ∧ TT P σ 4 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 4 = (2*(σ:ℝ)^4 + 2*(σ:ℝ)^3 - 6*(σ:ℝ)^2 + 4*(σ:ℝ) : ℝ) / (σ:ℝ) ^ 4 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^4 + 2*(t + 6)^3 - 6*(t + 6)^2 + 4*(t + 6) : ℝ) = 2*t^4 + 50*t^3 + 462*t^2 + 1876*t + 2832 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^4 - (2*(t + 6)^4 + 2*(t + 6)^3 - 6*(t + 6)^2 + 4*(t + 6) : ℝ) = t^4 + 22*t^3 + 186*t^2 + 716*t + 1056 := by ring
    rw [this]; positivity

lemma TTs5 (h6 : 6 ≤ σ) : 0 < TT P σ 5 ∧ TT P σ 5 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 5 = (2*(σ:ℝ)^5 + (σ:ℝ)^4 + (σ:ℝ)^3 + 8*(σ:ℝ)^2 - 10*(σ:ℝ) : ℝ) / (σ:ℝ) ^ 5 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^5 + (t + 6)^4 + (t + 6)^3 + 8*(t + 6)^2 - 10*(t + 6) : ℝ) = 2*t^5 + 61*t^4 + 745*t^3 + 4562*t^2 + 14018*t + 17292 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^5 - (2*(t + 6)^5 + (t + 6)^4 + (t + 6)^3 + 8*(t + 6)^2 - 10*(t + 6) : ℝ) = t^5 + 29*t^4 + 335*t^3 + 1918*t^2 + 5422*t + 6036 := by ring
    rw [this]; positivity

lemma TTs6 (h6 : 6 ≤ σ) : 0 < TT P σ 6 ∧ TT P σ 6 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 6 = (2*(σ:ℝ)^6 + 2*(σ:ℝ)^4 - 14*(σ:ℝ)^2 + 12*(σ:ℝ) : ℝ) / (σ:ℝ) ^ 6 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^6 + 2*(t + 6)^4 - 14*(t + 6)^2 + 12*(t + 6) : ℝ) = 2*t^6 + 72*t^5 + 1082*t^4 + 8688*t^3 + 39298*t^2 + 94884*t + 95472 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^6 - (2*(t + 6)^6 + 2*(t + 6)^4 - 14*(t + 6)^2 + 12*(t + 6) : ℝ) = t^6 + 36*t^5 + 538*t^4 + 4272*t^3 + 19022*t^2 + 45084*t + 44496 := by ring
    rw [this]; positivity

lemma TTs7 (h6 : 6 ≤ σ) : 0 < TT P σ 7 ∧ TT P σ 7 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 7 = (2*(σ:ℝ)^7 - (σ:ℝ)^6 + 3*(σ:ℝ)^5 + 6*(σ:ℝ)^4 - 11*(σ:ℝ)^3 + 10*(σ:ℝ)^2 - 7*(σ:ℝ) : ℝ) / (σ:ℝ) ^ 7 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^7 - (t + 6)^6 + 3*(t + 6)^5 + 6*(t + 6)^4 - 11*(t + 6)^3 + 10*(t + 6)^2 - 7*(t + 6) : ℝ) = 2*t^7 + 83*t^6 + 1479*t^5 + 14676*t^4 + 87613*t^3 + 314740*t^2 + 630077*t + 542262 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^7 - (2*(t + 6)^7 - (t + 6)^6 + 3*(t + 6)^5 + 6*(t + 6)^4 - 11*(t + 6)^3 + 10*(t + 6)^2 - 7*(t + 6) : ℝ) = t^7 + 43*t^6 + 789*t^5 + 8004*t^4 + 48467*t^3 + 175148*t^2 + 349699*t + 297546 := by ring
    rw [this]; positivity

lemma TTs8 (h6 : 6 ≤ σ) : 0 < TT P σ 8 ∧ TT P σ 8 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 8 = (2*(σ:ℝ)^8 - 2*(σ:ℝ)^7 + 4*(σ:ℝ)^6 + 4*(σ:ℝ)^5 - 16*(σ:ℝ)^4 + 16*(σ:ℝ)^3 - 6*(σ:ℝ)^2 : ℝ) / (σ:ℝ) ^ 8 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP, P9 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^8 - 2*(t + 6)^7 + 4*(t + 6)^6 + 4*(t + 6)^5 - 16*(t + 6)^4 + 16*(t + 6)^3 - 6*(t + 6)^2 : ℝ) = 2*t^8 + 94*t^7 + 1936*t^6 + 22828*t^5 + 168584*t^4 + 798544*t^3 + 2369370*t^2 + 4026168*t + 2999592 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^8 - (2*(t + 6)^8 - 2*(t + 6)^7 + 4*(t + 6)^6 + 4*(t + 6)^5 - 16*(t + 6)^4 + 16*(t + 6)^3 - 6*(t + 6)^2 : ℝ) = t^8 + 50*t^7 + 1088*t^6 + 13460*t^5 + 103576*t^4 + 507824*t^3 + 1549734*t^2 + 2692296*t + 2039256 := by ring
    rw [this]; positivity

lemma TTs9 (h6 : 6 ≤ σ) : 0 < TT P σ 9 ∧ TT P σ 9 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 9 = (2*(σ:ℝ)^9 - 3*(σ:ℝ)^8 + 5*(σ:ℝ)^7 + 2*(σ:ℝ)^6 - 3*(σ:ℝ)^5 + 13*(σ:ℝ)^4 - 14*(σ:ℝ)^3 + 9*(σ:ℝ)^2 - 9*(σ:ℝ) : ℝ) / (σ:ℝ) ^ 9 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP, P9 hP, P10 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^9 - 3*(t + 6)^8 + 5*(t + 6)^7 + 2*(t + 6)^6 - 3*(t + 6)^5 + 13*(t + 6)^4 - 14*(t + 6)^3 + 9*(t + 6)^2 - 9*(t + 6) : ℝ) = 2*t^9 + 105*t^8 + 2453*t^7 + 33476*t^6 + 294153*t^5 + 1726195*t^4 + 6766498*t^3 + 17087733*t^2 + 25231275*t + 16600302 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^9 - (2*(t + 6)^9 - 3*(t + 6)^8 + 5*(t + 6)^7 + 2*(t + 6)^6 - 3*(t + 6)^5 + 13*(t + 6)^4 - 14*(t + 6)^3 + 9*(t + 6)^2 - 9*(t + 6) : ℝ) = t^9 + 57*t^8 + 1435*t^7 + 20956*t^6 + 195735*t^5 + 1213133*t^4 + 4990814*t^3 + 13145355*t^2 + 20118357*t + 13632786 := by ring
    rw [this]; positivity

lemma TTs10 (h6 : 6 ≤ σ) : 0 < TT P σ 10 ∧ TT P σ 10 ≤ 3 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e : TT P σ 10 = (2*(σ:ℝ)^10 - 4*(σ:ℝ)^9 + 6*(σ:ℝ)^8 - 12*(σ:ℝ)^4 + 8*(σ:ℝ)^3 - 18*(σ:ℝ)^2 + 20*(σ:ℝ) : ℝ) / (σ:ℝ) ^ 10 := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
    norm_num only
    rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP, P9 hP, P10 hP, P11 hP]
    field_simp
    ring
  rw [e]
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  constructor
  · apply div_pos _ (by positivity)
    have : (2*(t + 6)^10 - 4*(t + 6)^9 + 6*(t + 6)^8 - 12*(t + 6)^4 + 8*(t + 6)^3 - 18*(t + 6)^2 + 20*(t + 6) : ℝ) = 2*t^10 + 116*t^9 + 3030*t^8 + 46944*t^7 + 477792*t^6 + 3338496*t^5 + 16220724*t^4 + 54120680*t^3 + 118690398*t^2 + 154514972*t + 90684912 := by ring
    rw [this]; positivity
  · rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 3 * (t+6)^10 - (2*(t + 6)^10 - 4*(t + 6)^9 + 6*(t + 6)^8 - 12*(t + 6)^4 + 8*(t + 6)^3 - 18*(t + 6)^2 + 20*(t + 6) : ℝ) = t^10 + 64*t^9 + 1830*t^8 + 30816*t^7 + 338688*t^6 + 2540160*t^5 + 13172556*t^4 + 46656280*t^3 + 108057762*t^2 + 147815908*t + 90713616 := by ring
    rw [this]; positivity

end

section
variable {P : ℕ → ℕ} {σ : ℕ} (hσ : 6 ≤ σ) (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = σ ^ n)
include hσ hP

lemma tail_aux (m : ℕ) : ∑ p ∈ Icc 11 (10 + 2*m), rh P σ p ≤ 5/(σ:ℝ)^6 * (1 - 1/(σ:ℝ)^m) := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast hσ
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 10 + 2*(m+1) = (10+2*m+1)+1 by ring, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    have h1 := rh_le (by omega) hP (10+2*m+1) (m+6) (by omega) (by omega)
    have h2 := rh_le (by omega) hP (10+2*m+1+1) (m+6) (by omega) (by omega)
    have h3 : 5/(σ:ℝ)^6 * (1 - 1/(σ:ℝ)^m) + 2/(σ:ℝ)^(m+6) + 2/(σ:ℝ)^(m+6) ≤ 5/(σ:ℝ)^6 * (1 - 1/(σ:ℝ)^(m+1)) := by
      rw [← sub_nonneg]
      have : 5/(σ:ℝ)^6 * (1 - 1/(σ:ℝ)^(m+1)) - (5/(σ:ℝ)^6 * (1 - 1/(σ:ℝ)^m) + 2/(σ:ℝ)^(m+6) + 2/(σ:ℝ)^(m+6))
        = ((σ:ℝ) - 5)/(σ:ℝ)^(m+7) := by
        rw [pow_add _ m 6, pow_add _ m 1, pow_add _ m 7]; field_simp; ring
      rw [this]; apply div_nonneg (by linarith) (by positivity)
    linarith

lemma tail_le (w : ℕ) : ∑ p ∈ Icc 11 w, rh P σ p ≤ 5/(σ:ℝ)^6 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast hσ
  have h := tail_aux hσ hP w
  have h1 : ∑ p ∈ Icc 11 w, rh P σ p ≤ ∑ p ∈ Icc 11 (10+2*w), rh P σ p :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
      fun i hi _ => rh_nonneg (by omega) hP i (by have := (mem_Icc.1 hi).1; omega)
  have h2 : 5/(σ:ℝ)^6 * (1 - 1/(σ:ℝ)^w) ≤ 5/(σ:ℝ)^6 := by
    have : 0 ≤ 5/(σ:ℝ)^6 * (1/(σ:ℝ)^w) := by positivity
    linarith
  linarith


omit hσ in
lemma head_eq (h1 : 1 ≤ σ) (w : ℝ) : ∑ p ∈ Icc 1 10, rh P σ p * (2 * σ + (w - 2 * p) * ((σ:ℝ) - 1)) =
    w - (w - ((1/(σ:ℝ)) * (2 * σ + (w - 2 * 2) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + (w - 2 * 3) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + (w - 2 * 4) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + (w - 2 * 5) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^3 + 1/(σ:ℝ)^4 - 1/(σ:ℝ)^5) * (2 * σ + (w - 2 * 6) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + (w - 2 * 7) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + (w - 2 * 8) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + (w - 2 * 9) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^5 + 1/(σ:ℝ)^8 - 1/(σ:ℝ)^9) * (2 * σ + (w - 2 * 10) * ((σ:ℝ) - 1)))) := by
  have hs : (0:ℝ) < σ := by exact_mod_cast h1
  simp only [sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton, rh]
  norm_num only
  rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP, P9 hP, P10 hP]
  field_simp
  ring

omit hσ hP in
lemma split_sum' (f : ℕ → ℝ) (m w : ℕ) (hw : m ≤ w) :
    ∑ p ∈ Icc 1 w, f p = ∑ p ∈ Icc 1 m, f p + ∑ p ∈ Icc (m+1) w, f p := by
  have h : Icc 1 w = Icc 1 m ∪ Icc (m+1) w := by
    ext x; simp only [mem_Icc, mem_union]; omega
  rw [h, sum_union]
  rw [disjoint_left]; intro x; simp only [mem_Icc]; omega

omit hσ hP in
lemma split_sum (f : ℕ → ℝ) (w : ℕ) (hw : 11 ≤ w) :
    ∑ p ∈ Icc 1 w, f p = ∑ p ∈ Icc 1 10, f p + ∑ p ∈ Icc 11 w, f p :=
  split_sum' f 10 w (by omega)

lemma TT_upper (w : ℕ) (hw : 19 ≤ w) : TT P σ w ≤ (w - ((1/(σ:ℝ)) * (2 * σ + (w - 2 * 2) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + (w - 2 * 3) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + (w - 2 * 4) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + (w - 2 * 5) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^3 + 1/(σ:ℝ)^4 - 1/(σ:ℝ)^5) * (2 * σ + (w - 2 * 6) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + (w - 2 * 7) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + (w - 2 * 8) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + (w - 2 * 9) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^5 + 1/(σ:ℝ)^8 - 1/(σ:ℝ)^9) * (2 * σ + (w - 2 * 10) * ((σ:ℝ) - 1)))) + 2 * w / (σ:ℝ)^9 + 5 * w / (σ:ℝ)^5 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast hσ
  unfold TT
  rw [split_sum _ w (by omega), head_eq hP (by omega)]
  have h1 : (w:ℝ) * σ * rh P σ (w+1) ≤ 2 * w / (σ:ℝ)^9 := by
    have := rh_le (by omega) hP (w+1) 10 (by omega) (by omega)
    calc _ ≤ (w:ℝ) * σ * (2/(σ:ℝ)^10) := by gcongr
      _ = _ := by field_simp
  have h2 : -(5 * w / (σ:ℝ)^5) ≤ ∑ p ∈ Icc 11 w, rh P σ p * (2 * σ + ((w:ℝ) - 2 * p) * ((σ:ℝ) - 1)) := by
    have ht := tail_le hσ hP w
    calc -(5 * w / (σ:ℝ)^5) = -(w * σ) * (5/(σ:ℝ)^6) := by field_simp
      _ ≤ -(w * σ) * ∑ p ∈ Icc 11 w, rh P σ p := by
        apply mul_le_mul_of_nonpos_left ht; have : (0:ℝ) ≤ w * σ := by positivity
        linarith
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        rw [mem_Icc] at hp
        have h0 := rh_nonneg (by omega) hP p (by omega)
        have hp2 : (p:ℝ) ≤ w := by exact_mod_cast hp.2
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ h0
        nlinarith
  linarith

lemma TT_lower : 0 < TT P σ (2*σ+8) := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast hσ
  unfold TT
  rw [split_sum _ (2*σ+8) (by omega), head_eq hP (by omega)]
  have h1 : 0 ≤ ((2*σ+8 : ℕ):ℝ) * σ * rh P σ (2*σ+8+1) := by
    have := rh_nonneg (by omega) hP (2*σ+8+1) (by omega)
    positivity
  have h2 : ∑ p ∈ Icc 11 (2*σ+8), rh P σ p * (2 * σ + (((2*σ+8:ℕ):ℝ) - 2 * p) * ((σ:ℝ) - 1)) ≤ 10/(σ:ℝ)^4 := by
    have ht := tail_le hσ hP (2*σ+8)
    calc _ ≤ ∑ p ∈ Icc 11 (2*σ+8), rh P σ p * (2 * (σ:ℝ)^2) := by
          refine sum_le_sum fun p hp => ?_
          rw [mem_Icc] at hp
          have h0 := rh_nonneg (by omega) hP p (by omega)
          have hp2 : (11:ℝ) ≤ p := by exact_mod_cast hp.1
          apply mul_le_mul_of_nonneg_left _ h0
          push_cast
          nlinarith
      _ = (∑ p ∈ Icc 11 (2*σ+8), rh P σ p) * (2 * (σ:ℝ)^2) := by rw [sum_mul]
      _ ≤ 5/(σ:ℝ)^6 * (2 * (σ:ℝ)^2) := by gcongr
      _ = _ := by field_simp; norm_num
  push_cast at *

  have h3 : 0 < ((2*(σ:ℝ)+8) - ((1/(σ:ℝ)) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 2) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 3) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 4) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 5) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^3 + 1/(σ:ℝ)^4 - 1/(σ:ℝ)^5) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 6) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 7) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 8) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 9) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^5 + 1/(σ:ℝ)^8 - 1/(σ:ℝ)^9) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 10) * ((σ:ℝ) - 1)))) - 10/(σ:ℝ)^4 := by
    obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
    rw [h]
    have : ((2*(t+6)+8) - ((1/(t+6)) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 2) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 3) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 4) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 5) * ((t+6) - 1)) + (1/(t+6)^3 + 1/(t+6)^4 - 1/(t+6)^5) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 6) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 7) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 8) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 9) * ((t+6) - 1)) + (1/(t+6)^5 + 1/(t+6)^8 - 1/(t+6)^9) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 10) * ((t+6) - 1)))) - 10/(t+6)^4 = (10*t^6 + 340*t^5 + 4808*t^4 + 36174*t^3 + 152618*t^2 + 342072*t + 317892)/(t+6)^9 := by
      field_simp; ring
    rw [this]; positivity
  linarith

omit hP in
lemma comb_neg : 7/5/(σ:ℝ)^2 + 5/4/(σ:ℝ)^2 * (((2*(σ:ℝ)+7) - ((1/(σ:ℝ)) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 2) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 3) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 4) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 5) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^3 + 1/(σ:ℝ)^4 - 1/(σ:ℝ)^5) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 6) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 7) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 8) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 9) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^5 + 1/(σ:ℝ)^8 - 1/(σ:ℝ)^9) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 10) * ((σ:ℝ) - 1)))) + 2 * (2*(σ:ℝ)+7) / (σ:ℝ)^9 + 5 * (2*(σ:ℝ)+7) / (σ:ℝ)^5) + 6/5/(σ:ℝ) * (((2*(σ:ℝ)+8) - ((1/(σ:ℝ)) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 2) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 3) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 4) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 5) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^3 + 1/(σ:ℝ)^4 - 1/(σ:ℝ)^5) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 6) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 7) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 8) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 9) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^5 + 1/(σ:ℝ)^8 - 1/(σ:ℝ)^9) * (2 * σ + ((2*(σ:ℝ)+8) - 2 * 10) * ((σ:ℝ) - 1)))) + 2 * (2*(σ:ℝ)+8) / (σ:ℝ)^9 + 5 * (2*(σ:ℝ)+8) / (σ:ℝ)^5) + (((2*(σ:ℝ)+9) - ((1/(σ:ℝ)) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 2) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 3) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 4) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 5) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^3 + 1/(σ:ℝ)^4 - 1/(σ:ℝ)^5) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 6) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 7) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 8) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 9) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^5 + 1/(σ:ℝ)^8 - 1/(σ:ℝ)^9) * (2 * σ + ((2*(σ:ℝ)+9) - 2 * 10) * ((σ:ℝ) - 1)))) + 2 * (2*(σ:ℝ)+9) / (σ:ℝ)^9 + 5 * (2*(σ:ℝ)+9) / (σ:ℝ)^5) < 0 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast hσ
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  have : 7/5/(t+6)^2 + 5/4/(t+6)^2 * (((2*(t+6)+7) - ((1/(t+6)) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 2) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 3) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 4) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 5) * ((t+6) - 1)) + (1/(t+6)^3 + 1/(t+6)^4 - 1/(t+6)^5) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 6) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 7) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 8) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 9) * ((t+6) - 1)) + (1/(t+6)^5 + 1/(t+6)^8 - 1/(t+6)^9) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 10) * ((t+6) - 1)))) + 2 * (2*(t+6)+7) / (t+6)^9 + 5 * (2*(t+6)+7) / (t+6)^5) + 6/5/(t+6) * (((2*(t+6)+8) - ((1/(t+6)) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 2) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 3) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 4) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 5) * ((t+6) - 1)) + (1/(t+6)^3 + 1/(t+6)^4 - 1/(t+6)^5) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 6) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 7) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 8) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 9) * ((t+6) - 1)) + (1/(t+6)^5 + 1/(t+6)^8 - 1/(t+6)^9) * (2 * (t+6) + ((2*(t+6)+8) - 2 * 10) * ((t+6) - 1)))) + 2 * (2*(t+6)+8) / (t+6)^9 + 5 * (2*(t+6)+8) / (t+6)^5) + (((2*(t+6)+9) - ((1/(t+6)) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 2) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 3) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 4) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 5) * ((t+6) - 1)) + (1/(t+6)^3 + 1/(t+6)^4 - 1/(t+6)^5) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 6) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 7) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 8) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 9) * ((t+6) - 1)) + (1/(t+6)^5 + 1/(t+6)^8 - 1/(t+6)^9) * (2 * (t+6) + ((2*(t+6)+9) - 2 * 10) * ((t+6) - 1)))) + 2 * (2*(t+6)+9) / (t+6)^9 + 5 * (2*(t+6)+9) / (t+6)^5) = -((20*t^10 + 1152*t^9 + 29623*t^8 + 447037*t^7 + 4372938*t^6 + 28858895*t^5 + 129327289*t^4 + 384698780*t^3 + 713847701*t^2 + 718563106*t + 269269989)/(20*(t+6)^11)) := by
    field_simp; ring
  rw [this, neg_lt_zero]; positivity

omit hP in
lemma UP7_nonneg : 0 ≤ (((2*(σ:ℝ)+7) - ((1/(σ:ℝ)) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 2) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 3) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^2) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 4) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 5) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^3 + 1/(σ:ℝ)^4 - 1/(σ:ℝ)^5) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 6) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 7) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^4) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 8) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^6) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 9) * ((σ:ℝ) - 1)) + (1/(σ:ℝ)^5 + 1/(σ:ℝ)^8 - 1/(σ:ℝ)^9) * (2 * σ + ((2*(σ:ℝ)+7) - 2 * 10) * ((σ:ℝ) - 1)))) + 2 * (2*(σ:ℝ)+7) / (σ:ℝ)^9 + 5 * (2*(σ:ℝ)+7) / (σ:ℝ)^5) := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast hσ
  obtain ⟨t, ht, h⟩ : ∃ t : ℝ, 0 ≤ t ∧ (σ:ℝ) = t + 6 := ⟨σ - 6, by linarith, by ring⟩
  rw [h]
  have : (((2*(t+6)+7) - ((1/(t+6)) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 2) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 3) * ((t+6) - 1)) + (1/(t+6)^2) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 4) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 5) * ((t+6) - 1)) + (1/(t+6)^3 + 1/(t+6)^4 - 1/(t+6)^5) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 6) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 7) * ((t+6) - 1)) + (1/(t+6)^4) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 8) * ((t+6) - 1)) + (1/(t+6)^6) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 9) * ((t+6) - 1)) + (1/(t+6)^5 + 1/(t+6)^8 - 1/(t+6)^9) * (2 * (t+6) + ((2*(t+6)+7) - 2 * 10) * ((t+6) - 1)))) + 2 * (2*(t+6)+7) / (t+6)^9 + 5 * (2*(t+6)+7) / (t+6)^5) = (t^8 + 47*t^7 + 978*t^6 + 11769*t^5 + 89595*t^4 + 441916*t^3 + 1379247*t^2 + 2490206*t + 1990659)/(t+6)^9 := by
    field_simp; ring
  rw [this]; positivity

lemma TT_comb : 7/5/(σ:ℝ)^2 + 5/4/(σ:ℝ)^2 * max 0 (TT P σ (2*σ+7)) + 6/5/(σ:ℝ) * TT P σ (2*σ+8) + TT P σ (2*σ+9) < 0 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast hσ
  have a := TT_upper hσ hP (2*σ+7) (by omega)
  have b := TT_upper hσ hP (2*σ+8) (by omega)
  have c := TT_upper hσ hP (2*σ+9) (by omega)
  push_cast at a b c
  have a' := max_le (UP7_nonneg hσ) a
  refine lt_of_le_of_lt ?_ (comb_neg hσ)
  gcongr

end

section
variable {P : ℕ → ℕ} {σ : ℕ} (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = σ ^ n)
  {D : ℕ → ℝ} (h1 : D 1 = 0)
  (hD : ∀ w : ℕ, 1 ≤ w → D (w+1) = D w + (σ:ℝ)^w * TT P σ w / ((w+1)*(w+2)))

include hD in
lemma finish_neg (hσ : 2 ≤ σ) (W : ℕ) (hW : 3 ≤ W) (hpos : 0 < D (W-1)) (hneg : D W < 0)
    (anti : ∀ w, W - 1 ≤ w → TT P σ (w+1) < TT P σ w) : ∀ w, W ≤ w → D w < 0 := by
  have hs : (0:ℝ) < σ := by exact_mod_cast (by omega : 0 < σ)
  have h0 : TT P σ (W-1) < 0 := by
    have := hD (W-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    by_contra h
    have h2 : 0 ≤ (σ:ℝ)^(W-1) * TT P σ (W-1) / ((((W-1:ℕ):ℝ)+1)*(((W-1:ℕ):ℝ)+2)) := by
      have := not_lt.1 h
      positivity
    linarith
  have h1 : ∀ w, W - 1 ≤ w → TT P σ w < 0 := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => exact h0
    | succ n hn ih => exact (anti n hn).trans ih
  intro w hw
  induction w, hw using Nat.le_induction with
  | base => exact hneg
  | succ n hn ih =>
    rw [hD n (by omega)]
    have h3 : (σ:ℝ)^n * TT P σ n / ((n+1)*(n+2)) < 0 := by
      apply div_neg_of_neg_of_pos _ (by positivity)
      exact mul_neg_of_pos_of_neg (by positivity) (h1 n (by omega))
    linarith

/-- the point where the deviation changes sign -/
def cross (σ : ℕ) : ℕ := if σ ≤ 3 then 17 else if σ = 4 then 19 else 2 * σ + 10
end

section
variable {P : ℕ → ℕ} (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = 2 ^ n)
  {D : ℕ → ℝ} (h1 : D 1 = 0)
  (hD : ∀ w : ℕ, 1 ≤ w → D (w+1) = D w + ((2:ℕ):ℝ)^w * TT P ((2:ℕ):ℝ) w / ((w+1)*(w+2)))
include hP
lemma rhv2 : rh P ((2:ℕ):ℝ) 1 = 0 ∧ rh P ((2:ℕ):ℝ) 2 = (1/2 : ℝ) ∧ rh P ((2:ℕ):ℝ) 3 = (1/4 : ℝ) ∧ rh P ((2:ℕ):ℝ) 4 = (1/4 : ℝ) ∧ rh P ((2:ℕ):ℝ) 5 = (1/16 : ℝ) ∧ rh P ((2:ℕ):ℝ) 6 = (5/32 : ℝ) ∧ rh P ((2:ℕ):ℝ) 7 = (1/64 : ℝ) ∧ rh P ((2:ℕ):ℝ) 8 = (1/16 : ℝ) ∧ rh P ((2:ℕ):ℝ) 9 = (1/64 : ℝ) ∧ rh P ((2:ℕ):ℝ) 10 = (17/512 : ℝ) ∧ rh P ((2:ℕ):ℝ) 11 = (1/1024 : ℝ) ∧ rh P ((2:ℕ):ℝ) 12 = (19/1024 : ℝ) ∧ rh P ((2:ℕ):ℝ) 13 = (1/4096 : ℝ) ∧ rh P ((2:ℕ):ℝ) 14 = (65/8192 : ℝ) ∧ rh P ((2:ℕ):ℝ) 15 = (19/16384 : ℝ) ∧ rh P ((2:ℕ):ℝ) 16 = (1/256 : ℝ) ∧ rh P ((2:ℕ):ℝ) 17 = (1/65536 : ℝ) := by
  simp only [rh]
  rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP, P9 hP, P10 hP, P11 hP, P12 hP, P13 hP, P14 hP, P15 hP, P16 hP, P17 hP]
  norm_num
include h1 hD in
set_option maxHeartbeats 2000000 in
lemma small2 : (∀ w, 2 ≤ w → w < 17 → 0 < D w) ∧ ∀ w, 17 ≤ w → D w < 0 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩ := rhv2 hP
  have t1 : TT P ((2:ℕ):ℝ) 1 = (2/1 : ℝ) := by
    unfold TT
    simp only [Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2]
    norm_num
  have d2 : D 2 = (2/3 : ℝ) := by
    have := hD 1 (by norm_num)
    rw [t1, h1] at this
    norm_num at this ⊢; linarith
  have t2 : TT P ((2:ℕ):ℝ) 2 = (2/1 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3]
    norm_num
  have d3 : D 3 = (4/3 : ℝ) := by
    have := hD 2 (by norm_num)
    rw [t2, d2] at this
    norm_num at this ⊢; linarith
  have t3 : TT P ((2:ℕ):ℝ) 3 = (11/4 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4]
    norm_num
  have d4 : D 4 = (73/30 : ℝ) := by
    have := hD 3 (by norm_num)
    rw [t3, d3] at this
    norm_num at this ⊢; linarith
  have t4 : TT P ((2:ℕ):ℝ) 4 = (2/1 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5]
    norm_num
  have d5 : D 5 = (7/2 : ℝ) := by
    have := hD 4 (by norm_num)
    rw [t4, d4] at this
    norm_num at this ⊢; linarith
  have t5 : TT P ((2:ℕ):ℝ) 5 = (25/8 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6]
    norm_num
  have d6 : D 6 = (247/42 : ℝ) := by
    have := hD 5 (by norm_num)
    rw [t5, d5] at this
    norm_num at this ⊢; linarith
  have t6 : TT P ((2:ℕ):ℝ) 6 = (2/1 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7]
    norm_num
  have d7 : D 7 = (49/6 : ℝ) := by
    have := hD 6 (by norm_num)
    rw [t6, d6] at this
    norm_num at this ⊢; linarith
  have t7 : TT P ((2:ℕ):ℝ) 7 = (161/64 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8]
    norm_num
  have d8 : D 8 = (455/36 : ℝ) := by
    have := hD 7 (by norm_num)
    rw [t7, d7] at this
    norm_num at this ⊢; linarith
  have t8 : TT P ((2:ℕ):ℝ) 8 = (61/32 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9]
    norm_num
  have d9 : D 9 = (3251/180 : ℝ) := by
    have := hD 8 (by norm_num)
    rw [t8, d8] at this
    norm_num at this ⊢; linarith
  have t9 : TT P ((2:ℕ):ℝ) 9 = (521/256 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    norm_num
  have d10 : D 10 = (54517/1980 : ℝ) := by
    have := hD 9 (by norm_num)
    rw [t9, d9] at this
    norm_num at this ⊢; linarith
  have t10 : TT P ((2:ℕ):ℝ) 10 = (43/32 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]
    norm_num
  have d11 : D 11 = (75157/1980 : ℝ) := by
    have := hD 10 (by norm_num)
    rw [t10, d10] at this
    norm_num at this ⊢; linarith
  have t11 : TT P ((2:ℕ):ℝ) 11 = (1427/1024 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    norm_num
  have d12 : D 12 = (1447951/25740 : ℝ) := by
    have := hD 11 (by norm_num)
    rw [t11, d11] at this
    norm_num at this ⊢; linarith
  have t12 : TT P ((2:ℕ):ℝ) 12 = (203/256 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13]
    norm_num
  have d13 : D 13 = (1907311/25740 : ℝ) := by
    have := hD 12 (by norm_num)
    rw [t12, d12] at this
    norm_num at this ⊢; linarith
  have t13 : TT P ((2:ℕ):ℝ) 13 = (1291/2048 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
    norm_num
  have d14 : D 14 = (17781889/180180 : ℝ) := by
    have := hD 13 (by norm_num)
    rw [t13, d13] at this
    norm_num at this ⊢; linarith
  have t14 : TT P ((2:ℕ):ℝ) 14 = (349/2048 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
    norm_num
  have d15 : D 15 = (19877983/180180 : ℝ) := by
    have := hD 14 (by norm_num)
    rw [t14, d14] at this
    norm_num at this ⊢; linarith
  have t15 : TT P ((2:ℕ):ℝ) 15 = (-1729/16384 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    norm_num
  have d16 : D 16 = (597968617/6126120 : ℝ) := by
    have := hD 15 (by norm_num)
    rw [t15, d15] at this
    norm_num at this ⊢; linarith
  have t16 : TT P ((2:ℕ):ℝ) 16 = (-4505/8192 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17]
    norm_num
  have d17 : D 17 = (-41184061/2042040 : ℝ) := by
    have := hD 16 (by norm_num)
    rw [t16, d16] at this
    norm_num at this ⊢; linarith
  refine ⟨?_, ?_⟩
  · intro w h2 hw
    interval_cases w
    · rw [d2]; norm_num
    · rw [d3]; norm_num
    · rw [d4]; norm_num
    · rw [d5]; norm_num
    · rw [d6]; norm_num
    · rw [d7]; norm_num
    · rw [d8]; norm_num
    · rw [d9]; norm_num
    · rw [d10]; norm_num
    · rw [d11]; norm_num
    · rw [d12]; norm_num
    · rw [d13]; norm_num
    · rw [d14]; norm_num
    · rw [d15]; norm_num
    · rw [d16]; norm_num
  · refine finish_neg hD (by norm_num) 17 (by norm_num) (by norm_num [d16]) (by norm_num [d17]) ?_
    intro w hw
    exact TT_anti (by norm_num) hP w (by omega) (by omega)
end

section
variable {P : ℕ → ℕ} (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = 3 ^ n)
  {D : ℕ → ℝ} (h1 : D 1 = 0)
  (hD : ∀ w : ℕ, 1 ≤ w → D (w+1) = D w + ((3:ℕ):ℝ)^w * TT P ((3:ℕ):ℝ) w / ((w+1)*(w+2)))
include hP
lemma rhv3 : rh P ((3:ℕ):ℝ) 1 = 0 ∧ rh P ((3:ℕ):ℝ) 2 = (1/3 : ℝ) ∧ rh P ((3:ℕ):ℝ) 3 = (1/9 : ℝ) ∧ rh P ((3:ℕ):ℝ) 4 = (1/9 : ℝ) ∧ rh P ((3:ℕ):ℝ) 5 = (1/81 : ℝ) ∧ rh P ((3:ℕ):ℝ) 6 = (11/243 : ℝ) ∧ rh P ((3:ℕ):ℝ) 7 = (1/729 : ℝ) ∧ rh P ((3:ℕ):ℝ) 8 = (1/81 : ℝ) ∧ rh P ((3:ℕ):ℝ) 9 = (1/729 : ℝ) ∧ rh P ((3:ℕ):ℝ) 10 = (83/19683 : ℝ) ∧ rh P ((3:ℕ):ℝ) 11 = (1/59049 : ℝ) ∧ rh P ((3:ℕ):ℝ) 12 = (89/59049 : ℝ) ∧ rh P ((3:ℕ):ℝ) 13 = (1/531441 : ℝ) ∧ rh P ((3:ℕ):ℝ) 14 = (731/1594323 : ℝ) ∧ rh P ((3:ℕ):ℝ) 15 = (89/4782969 : ℝ) ∧ rh P ((3:ℕ):ℝ) 16 = (1/6561 : ℝ) ∧ rh P ((3:ℕ):ℝ) 17 = (1/43046721 : ℝ) := by
  simp only [rh]
  rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP, P9 hP, P10 hP, P11 hP, P12 hP, P13 hP, P14 hP, P15 hP, P16 hP, P17 hP]
  norm_num
include h1 hD in
set_option maxHeartbeats 2000000 in
lemma small3 : (∀ w, 2 ≤ w → w < 17 → 0 < D w) ∧ ∀ w, 17 ≤ w → D w < 0 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩ := rhv3 hP
  have t1 : TT P ((3:ℕ):ℝ) 1 = (2/1 : ℝ) := by
    unfold TT
    simp only [Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2]
    norm_num
  have d2 : D 2 = (1/1 : ℝ) := by
    have := hD 1 (by norm_num)
    rw [t1, h1] at this
    norm_num at this ⊢; linarith
  have t2 : TT P ((3:ℕ):ℝ) 2 = (2/1 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3]
    norm_num
  have d3 : D 3 = (5/2 : ℝ) := by
    have := hD 2 (by norm_num)
    rw [t2, d2] at this
    norm_num at this ⊢; linarith
  have t3 : TT P ((3:ℕ):ℝ) 3 = (8/3 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4]
    norm_num
  have d4 : D 4 = (61/10 : ℝ) := by
    have := hD 3 (by norm_num)
    rw [t3, d3] at this
    norm_num at this ⊢; linarith
  have t4 : TT P ((3:ℕ):ℝ) 4 = (58/27 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5]
    norm_num
  have d5 : D 5 = (119/10 : ℝ) := by
    have := hD 4 (by norm_num)
    rw [t4, d4] at this
    norm_num at this ⊢; linarith
  have t5 : TT P ((3:ℕ):ℝ) 5 = (212/81 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6]
    norm_num
  have d6 : D 6 = (1893/70 : ℝ) := by
    have := hD 5 (by norm_num)
    rw [t5, d5] at this
    norm_num at this ⊢; linarith
  have t6 : TT P ((3:ℕ):ℝ) 6 = (170/81 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7]
    norm_num
  have d7 : D 7 = (7611/140 : ℝ) := by
    have := hD 6 (by norm_num)
    rw [t6, d6] at this
    norm_num at this ⊢; linarith
  have t7 : TT P ((3:ℕ):ℝ) 7 = (1544/729 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8]
    norm_num
  have d8 : D 8 = (49853/420 : ℝ) := by
    have := hD 7 (by norm_num)
    rw [t7, d7] at this
    norm_num at this ⊢; linarith
  have t8 : TT P ((3:ℕ):ℝ) 8 = (434/243 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9]
    norm_num
  have d9 : D 9 = (104537/420 : ℝ) := by
    have := hD 8 (by norm_num)
    rw [t8, d8] at this
    norm_num at this ⊢; linarith
  have t9 : TT P ((3:ℕ):ℝ) 9 = (44/27 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    norm_num
  have d10 : D 10 = (227009/420 : ℝ) := by
    have := hD 9 (by norm_num)
    rw [t9, d9] at this
    norm_num at this ⊢; linarith
  have t10 : TT P ((3:ℕ):ℝ) 10 = (25958/19683 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]
    norm_num
  have d11 : D 11 = (5222689/4620 : ℝ) := by
    have := hD 10 (by norm_num)
    rw [t10, d10] at this
    norm_num at this ⊢; linarith
  have t11 : TT P ((3:ℕ):ℝ) 11 = (65152/59049 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    norm_num
  have d12 : D 12 = (143145517/60060 : ℝ) := by
    have := hD 11 (by norm_num)
    rw [t11, d11] at this
    norm_num at this ⊢; linarith
  have t12 : TT P ((3:ℕ):ℝ) 12 = (16058/19683 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13]
    norm_num
  have d13 : D 13 = (286222297/60060 : ℝ) := by
    have := hD 12 (by norm_num)
    rw [t12, d12] at this
    norm_num at this ⊢; linarith
  have t13 : TT P ((3:ℕ):ℝ) 13 = (300628/531441 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
    norm_num
  have d14 : D 14 = (77737303/8580 : ℝ) := by
    have := hD 13 (by norm_num)
    rw [t13, d13] at this
    norm_num at this ⊢; linarith
  have t14 : TT P ((3:ℕ):ℝ) 14 = (154474/531441 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
    norm_num
  have d15 : D 15 = (50975725/3432 : ℝ) := by
    have := hD 14 (by norm_num)
    rw [t14, d14] at this
    norm_num at this ⊢; linarith
  have t15 : TT P ((3:ℕ):ℝ) 15 = (45080/1594323 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    norm_num
  have d16 : D 16 = (953614265/58344 : ℝ) := by
    have := hD 15 (by norm_num)
    rw [t15, d15] at this
    norm_num at this ⊢; linarith
  have t16 : TT P ((3:ℕ):ℝ) 16 = (-3495038/14348907 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17]
    norm_num
  have d17 : D 17 = (-1045547471/58344 : ℝ) := by
    have := hD 16 (by norm_num)
    rw [t16, d16] at this
    norm_num at this ⊢; linarith
  refine ⟨?_, ?_⟩
  · intro w h2 hw
    interval_cases w
    · rw [d2]; norm_num
    · rw [d3]; norm_num
    · rw [d4]; norm_num
    · rw [d5]; norm_num
    · rw [d6]; norm_num
    · rw [d7]; norm_num
    · rw [d8]; norm_num
    · rw [d9]; norm_num
    · rw [d10]; norm_num
    · rw [d11]; norm_num
    · rw [d12]; norm_num
    · rw [d13]; norm_num
    · rw [d14]; norm_num
    · rw [d15]; norm_num
    · rw [d16]; norm_num
  · refine finish_neg hD (by norm_num) 17 (by norm_num) (by norm_num [d16]) (by norm_num [d17]) ?_
    intro w hw
    exact TT_anti (by norm_num) hP w (by omega) (by omega)
end

section
variable {P : ℕ → ℕ} (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = 4 ^ n)
  {D : ℕ → ℝ} (h1 : D 1 = 0)
  (hD : ∀ w : ℕ, 1 ≤ w → D (w+1) = D w + ((4:ℕ):ℝ)^w * TT P ((4:ℕ):ℝ) w / ((w+1)*(w+2)))
include hP
lemma rhv4 : rh P ((4:ℕ):ℝ) 1 = 0 ∧ rh P ((4:ℕ):ℝ) 2 = (1/4 : ℝ) ∧ rh P ((4:ℕ):ℝ) 3 = (1/16 : ℝ) ∧ rh P ((4:ℕ):ℝ) 4 = (1/16 : ℝ) ∧ rh P ((4:ℕ):ℝ) 5 = (1/256 : ℝ) ∧ rh P ((4:ℕ):ℝ) 6 = (19/1024 : ℝ) ∧ rh P ((4:ℕ):ℝ) 7 = (1/4096 : ℝ) ∧ rh P ((4:ℕ):ℝ) 8 = (1/256 : ℝ) ∧ rh P ((4:ℕ):ℝ) 9 = (1/4096 : ℝ) ∧ rh P ((4:ℕ):ℝ) 10 = (259/262144 : ℝ) ∧ rh P ((4:ℕ):ℝ) 11 = (1/1048576 : ℝ) ∧ rh P ((4:ℕ):ℝ) 12 = (271/1048576 : ℝ) ∧ rh P ((4:ℕ):ℝ) 13 = (1/16777216 : ℝ) ∧ rh P ((4:ℕ):ℝ) 14 = (4099/67108864 : ℝ) ∧ rh P ((4:ℕ):ℝ) 15 = (271/268435456 : ℝ) ∧ rh P ((4:ℕ):ℝ) 16 = (1/65536 : ℝ) ∧ rh P ((4:ℕ):ℝ) 17 = (1/4294967296 : ℝ) ∧ rh P ((4:ℕ):ℝ) 18 = (4159/1073741824 : ℝ) ∧ rh P ((4:ℕ):ℝ) 19 = (1/68719476736 : ℝ) := by
  simp only [rh]
  rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP, P9 hP, P10 hP, P11 hP, P12 hP, P13 hP, P14 hP, P15 hP, P16 hP, P17 hP, P18 hP, P19 hP]
  norm_num
include h1 hD in
set_option maxHeartbeats 2000000 in
lemma small4 : (∀ w, 2 ≤ w → w < 19 → 0 < D w) ∧ ∀ w, 19 ≤ w → D w < 0 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19⟩ := rhv4 hP
  have t1 : TT P ((4:ℕ):ℝ) 1 = (2/1 : ℝ) := by
    unfold TT
    simp only [Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2]
    norm_num
  have d2 : D 2 = (4/3 : ℝ) := by
    have := hD 1 (by norm_num)
    rw [t1, h1] at this
    norm_num at this ⊢; linarith
  have t2 : TT P ((4:ℕ):ℝ) 2 = (2/1 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3]
    norm_num
  have d3 : D 3 = (4/1 : ℝ) := by
    have := hD 2 (by norm_num)
    rw [t2, d2] at this
    norm_num at this ⊢; linarith
  have t3 : TT P ((4:ℕ):ℝ) 3 = (41/16 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4]
    norm_num
  have d4 : D 4 = (61/5 : ℝ) := by
    have := hD 3 (by norm_num)
    rw [t3, d3] at this
    norm_num at this ⊢; linarith
  have t4 : TT P ((4:ℕ):ℝ) 4 = (35/16 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5]
    norm_num
  have d5 : D 5 = (463/15 : ℝ) := by
    have := hD 4 (by norm_num)
    rw [t4, d4] at this
    norm_num at this ⊢; linarith
  have t5 : TT P ((4:ℕ):ℝ) 5 = (307/128 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6]
    norm_num
  have d6 : D 6 = (3127/35 : ℝ) := by
    have := hD 5 (by norm_num)
    rw [t5, d5] at this
    norm_num at this ⊢; linarith
  have t6 : TT P ((4:ℕ):ℝ) 6 = (533/256 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7]
    norm_num
  have d7 : D 7 = (8457/35 : ℝ) := by
    have := hD 6 (by norm_num)
    rw [t6, d6] at this
    norm_num at this ⊢; linarith
  have t7 : TT P ((4:ℕ):ℝ) 7 = (8177/4096 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8]
    norm_num
  have d8 : D 8 = (438421/630 : ℝ) := by
    have := hD 7 (by norm_num)
    rw [t7, d7] at this
    norm_num at this ⊢; linarith
  have t8 : TT P ((4:ℕ):ℝ) 8 = (3613/2048 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9]
    norm_num
  have d9 : D 9 = (138637/70 : ℝ) := by
    have := hD 8 (by norm_num)
    rw [t8, d8] at this
    norm_num at this ⊢; linarith
  have t9 : TT P ((4:ℕ):ℝ) 9 = (104315/65536 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    norm_num
  have d10 : D 10 = (4445827/770 : ℝ) := by
    have := hD 9 (by norm_num)
    rw [t9, d9] at this
    norm_num at this ⊢; linarith
  have t10 : TT P ((4:ℕ):ℝ) 10 = (89939/65536 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]
    norm_num
  have d11 : D 11 = (38520401/2310 : ℝ) := by
    have := hD 10 (by norm_num)
    rw [t10, d10] at this
    norm_num at this ⊢; linarith
  have t11 : TT P ((4:ℕ):ℝ) 11 = (1232273/1048576 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    norm_num
  have d12 : D 12 = (483205141/10010 : ℝ) := by
    have := hD 11 (by norm_num)
    rw [t11, d11] at this
    norm_num at this ⊢; linarith
  have t12 : TT P ((4:ℕ):ℝ) 12 = (1009277/1048576 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13]
    norm_num
  have d13 : D 13 = (195909843/1430 : ℝ) := by
    have := hD 12 (by norm_num)
    rw [t12, d12] at this
    norm_num at this ⊢; linarith
  have t13 : TT P ((4:ℕ):ℝ) 13 = (6345043/8388608 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
    norm_num
  have d14 : D 14 = (2274567179/6006 : ℝ) := by
    have := hD 13 (by norm_num)
    rw [t13, d13] at this
    norm_num at this ⊢; linarith
  have t14 : TT P ((4:ℕ):ℝ) 14 = (4580485/8388608 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
    norm_num
  have d15 : D 15 = (1980873189/2002 : ℝ) := by
    have := hD 14 (by norm_num)
    rw [t14, d14] at this
    norm_num at this ⊢; linarith
  have t15 : TT P ((4:ℕ):ℝ) 15 = (90581039/268435456 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    norm_num
  have d16 : D 16 = (158021308465/68068 : ℝ) := by
    have := hD 15 (by norm_num)
    rw [t15, d15] at this
    norm_num at this ⊢; linarith
  have t16 : TT P ((4:ℕ):ℝ) 16 = (17131609/134217728 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17]
    norm_num
  have d17 : D 17 = (2519711175161/612612 : ℝ) := by
    have := hD 16 (by norm_num)
    rw [t16, d16] at this
    norm_num at this ⊢; linarith
  have t17 : TT P ((4:ℕ):ℝ) 17 = (-350628373/4294967296 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 16+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18]
    norm_num
  have d18 : D 18 = (15707571259/1293292 : ℝ) := by
    have := hD 17 (by norm_num)
    rw [t17, d17] at this
    norm_num at this ⊢; linarith
  have t18 : TT P ((4:ℕ):ℝ) 18 = (-2501930903/8589934592 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 17+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 16+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19]
    norm_num
  have d19 : D 19 = (-340524327554513/6466460 : ℝ) := by
    have := hD 18 (by norm_num)
    rw [t18, d18] at this
    norm_num at this ⊢; linarith
  refine ⟨?_, ?_⟩
  · intro w h2 hw
    interval_cases w
    · rw [d2]; norm_num
    · rw [d3]; norm_num
    · rw [d4]; norm_num
    · rw [d5]; norm_num
    · rw [d6]; norm_num
    · rw [d7]; norm_num
    · rw [d8]; norm_num
    · rw [d9]; norm_num
    · rw [d10]; norm_num
    · rw [d11]; norm_num
    · rw [d12]; norm_num
    · rw [d13]; norm_num
    · rw [d14]; norm_num
    · rw [d15]; norm_num
    · rw [d16]; norm_num
    · rw [d17]; norm_num
    · rw [d18]; norm_num
  · refine finish_neg hD (by norm_num) 19 (by norm_num) (by norm_num [d18]) (by norm_num [d19]) ?_
    intro w hw
    exact TT_anti (by norm_num) hP w (by omega) (by omega)
end

section
variable {P : ℕ → ℕ} (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = 5 ^ n)
  {D : ℕ → ℝ} (h1 : D 1 = 0)
  (hD : ∀ w : ℕ, 1 ≤ w → D (w+1) = D w + ((5:ℕ):ℝ)^w * TT P ((5:ℕ):ℝ) w / ((w+1)*(w+2)))
include hP
lemma rhv5 : rh P ((5:ℕ):ℝ) 1 = 0 ∧ rh P ((5:ℕ):ℝ) 2 = (1/5 : ℝ) ∧ rh P ((5:ℕ):ℝ) 3 = (1/25 : ℝ) ∧ rh P ((5:ℕ):ℝ) 4 = (1/25 : ℝ) ∧ rh P ((5:ℕ):ℝ) 5 = (1/625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 6 = (29/3125 : ℝ) ∧ rh P ((5:ℕ):ℝ) 7 = (1/15625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 8 = (1/625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 9 = (1/15625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 10 = (629/1953125 : ℝ) ∧ rh P ((5:ℕ):ℝ) 11 = (1/9765625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 12 = (649/9765625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 13 = (1/244140625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 14 = (15629/1220703125 : ℝ) ∧ rh P ((5:ℕ):ℝ) 15 = (649/6103515625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 16 = (1/390625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 17 = (1/152587890625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 18 = (15749/30517578125 : ℝ) ∧ rh P ((5:ℕ):ℝ) 19 = (1/3814697265625 : ℝ) ∧ rh P ((5:ℕ):ℝ) 20 = (390649/3814697265625 : ℝ) := by
  simp only [rh]
  rw [P1 hP, P2 hP, P3 hP, P4 hP, P5 hP, P6 hP, P7 hP, P8 hP, P9 hP, P10 hP, P11 hP, P12 hP, P13 hP, P14 hP, P15 hP, P16 hP, P17 hP, P18 hP, P19 hP, P20 hP]
  norm_num
include h1 hD in
set_option maxHeartbeats 2000000 in
lemma small5 : (∀ w, 2 ≤ w → w < 20 → 0 < D w) ∧ ∀ w, 20 ≤ w → D w < 0 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20⟩ := rhv5 hP
  have t1 : TT P ((5:ℕ):ℝ) 1 = (2/1 : ℝ) := by
    unfold TT
    simp only [Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2]
    norm_num
  have d2 : D 2 = (5/3 : ℝ) := by
    have := hD 1 (by norm_num)
    rw [t1, h1] at this
    norm_num at this ⊢; linarith
  have t2 : TT P ((5:ℕ):ℝ) 2 = (2/1 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3]
    norm_num
  have d3 : D 3 = (35/6 : ℝ) := by
    have := hD 2 (by norm_num)
    rw [t2, d2] at this
    norm_num at this ⊢; linarith
  have t3 : TT P ((5:ℕ):ℝ) 3 = (62/25 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4]
    norm_num
  have d4 : D 4 = (64/3 : ℝ) := by
    have := hD 3 (by norm_num)
    rw [t3, d3] at this
    norm_num at this ⊢; linarith
  have t4 : TT P ((5:ℕ):ℝ) 4 = (274/125 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5]
    norm_num
  have d5 : D 5 = (67/1 : ℝ) := by
    have := hD 4 (by norm_num)
    rw [t4, d4] at this
    norm_num at this ⊢; linarith
  have t5 : TT P ((5:ℕ):ℝ) 5 = (286/125 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6]
    norm_num
  have d6 : D 6 = (4982/21 : ℝ) := by
    have := hD 5 (by norm_num)
    rw [t5, d5] at this
    norm_num at this ⊢; linarith
  have t6 : TT P ((5:ℕ):ℝ) 6 = (6442/3125 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7]
    norm_num
  have d7 : D 7 = (9749/12 : ℝ) := by
    have := hD 6 (by norm_num)
    rw [t6, d6] at this
    norm_num at this ⊢; linarith
  have t7 : TT P ((5:ℕ):ℝ) 7 = (30518/15625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8]
    norm_num
  have d8 : D 8 = (52771/18 : ℝ) := by
    have := hD 7 (by norm_num)
    rw [t7, d7] at this
    norm_num at this ⊢; linarith
  have t8 : TT P ((5:ℕ):ℝ) 8 = (27674/15625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9]
    norm_num
  have d9 : D 9 = (191141/18 : ℝ) := by
    have := hD 8 (by norm_num)
    rw [t8, d8] at this
    norm_num at this ⊢; linarith
  have t9 : TT P ((5:ℕ):ℝ) 9 = (630686/390625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    norm_num
  have d10 : D 10 = (7778725/198 : ℝ) := by
    have := hD 9 (by norm_num)
    rw [t9, d9] at this
    norm_num at this ⊢; linarith
  have t10 : TT P ((5:ℕ):ℝ) 10 = (562226/390625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]
    norm_num
  have d11 : D 11 = (14431100/99 : ℝ) := by
    have := hD 10 (by norm_num)
    rw [t10, d10] at this
    norm_num at this ⊢; linarith
  have t11 : TT P ((5:ℕ):ℝ) 11 = (12414374/9765625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    norm_num
  have d12 : D 12 = (1399394455/2574 : ℝ) := by
    have := hD 11 (by norm_num)
    rw [t11, d11] at this
    norm_num at this ⊢; linarith
  have t12 : TT P ((5:ℕ):ℝ) 12 = (53631922/48828125 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13]
    norm_num
  have d13 : D 13 = (36343562575/18018 : ℝ) := by
    have := hD 12 (by norm_num)
    rw [t12, d12] at this
    norm_num at this ⊢; linarith
  have t13 : TT P ((5:ℕ):ℝ) 13 = (226373894/244140625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
    norm_num
  have d14 : D 14 = (133457963101/18018 : ℝ) := by
    have := hD 13 (by norm_num)
    rw [t13, d13] at this
    norm_num at this ⊢; linarith
  have t14 : TT P ((5:ℕ):ℝ) 14 = (184327442/244140625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
    norm_num
  have d15 : D 15 = (1917670123219/72072 : ℝ) := by
    have := hD 14 (by norm_num)
    rw [t14, d14] at this
    norm_num at this ⊢; linarith
  have t15 : TT P ((5:ℕ):ℝ) 15 = (711862078/1220703125 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
    norm_num
  have d16 : D 16 = (56382480176749/612612 : ℝ) := by
    have := hD 15 (by norm_num)
    rw [t15, d15] at this
    norm_num at this ⊢; linarith
  have t16 : TT P ((5:ℕ):ℝ) 16 = (12544725586/30517578125 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17]
    norm_num
  have d17 : D 17 = (60651727764203/204204 : ℝ) := by
    have := hD 16 (by norm_num)
    rw [t16, d16] at this
    norm_num at this ⊢; linarith
  have t17 : TT P ((5:ℕ):ℝ) 17 = (36477829958/152587890625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 16+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18]
    norm_num
  have d18 : D 18 = (9664580806512431/11639628 : ℝ) := by
    have := hD 17 (by norm_num)
    rw [t17, d17] at this
    norm_num at this ⊢; linarith
  have t18 : TT P ((5:ℕ):ℝ) 18 = (51117637738/762939453125 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 17+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 16+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19]
    norm_num
  have d19 : D 19 = (17493400379000345/11639628 : ℝ) := by
    have := hD 18 (by norm_num)
    rw [t18, d18] at this
    norm_num at this ⊢; linarith
  have t19 : TT P ((5:ℕ):ℝ) 19 = (-400694856154/3814697265625 : ℝ) := by
    unfold TT
    simp only [sum_Icc_succ_top (show 1 ≤ 18+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 17+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 16+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 15+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 14+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 13+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 12+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 11+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 10+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 9+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 8+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 7+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 6+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 5+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 4+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 3+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 2+1 by norm_num), sum_Icc_succ_top (show 1 ≤ 1+1 by norm_num), Icc_self, sum_singleton]
    simp only [Nat.reduceAdd, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20]
    norm_num
  have d20 : D 20 = (-38029683753690973/11639628 : ℝ) := by
    have := hD 19 (by norm_num)
    rw [t19, d19] at this
    norm_num at this ⊢; linarith
  refine ⟨?_, ?_⟩
  · intro w h2 hw
    interval_cases w
    · rw [d2]; norm_num
    · rw [d3]; norm_num
    · rw [d4]; norm_num
    · rw [d5]; norm_num
    · rw [d6]; norm_num
    · rw [d7]; norm_num
    · rw [d8]; norm_num
    · rw [d9]; norm_num
    · rw [d10]; norm_num
    · rw [d11]; norm_num
    · rw [d12]; norm_num
    · rw [d13]; norm_num
    · rw [d14]; norm_num
    · rw [d15]; norm_num
    · rw [d16]; norm_num
    · rw [d17]; norm_num
    · rw [d18]; norm_num
    · rw [d19]; norm_num
  · refine finish_neg hD (by norm_num) 20 (by norm_num) (by norm_num [d19]) (by norm_num [d20]) ?_
    intro w hw
    exact TT_anti (by norm_num) hP w (by omega) (by omega)
end

section
variable {P : ℕ → ℕ} {σ : ℕ} (h6 : 6 ≤ σ) (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = σ ^ n)
  {D : ℕ → ℝ} (h1 : D 1 = 0)
  (hD : ∀ w : ℕ, 1 ≤ w → D (w+1) = D w + (σ:ℝ)^w * TT P σ w / ((w+1)*(w+2)))
include h6 hP

lemma TT_first (w : ℕ) (hw : 1 ≤ w) (hw' : w ≤ 10) : 0 < TT P σ w ∧ TT P σ w ≤ 3 := by
  interval_cases w
  exacts [TTs1 hP h6, TTs2 hP h6, TTs3 hP h6, TTs4 hP h6, TTs5 hP h6, TTs6 hP h6, TTs7 hP h6,
    TTs8 hP h6, TTs9 hP h6, TTs10 hP h6]

lemma TT_le3 (w : ℕ) (hw : 1 ≤ w) : TT P σ w ≤ 3 := by
  rcases le_total w 10 with h | h
  · exact (TT_first h6 hP w hw h).2
  · induction w, h using Nat.le_induction with
    | base => exact (TT_first h6 hP 10 hw le_rfl).2
    | succ n hn ih => exact (TT_anti (by omega) hP n hn (by omega)).le.trans (ih (by omega))

lemma TT_pos (w : ℕ) (hw : 1 ≤ w) (hw' : w ≤ 2*σ+8) : 0 < TT P σ w := by
  rcases le_total w 10 with h | h
  · exact (TT_first h6 hP w hw h).1
  · have : ∀ m, ∀ w, 10 ≤ w → w + m = 2*σ+8 → 0 < TT P σ w := by
      intro m
      induction m with
      | zero => intro w _ h2; rw [add_zero] at h2; rw [h2]; exact TT_lower h6 hP
      | succ m ih =>
        intro w h1 h2
        exact (ih (w+1) (by omega) (by omega)).trans (TT_anti (by omega) hP w h1 (by omega))
    exact this (2*σ+8-w) w h (by omega)

include h1 hD
lemma D_pos (w : ℕ) (hw : 2 ≤ w) (hw' : w ≤ 2*σ+9) : 0 < D w := by
  have hs : (0:ℝ) < σ := by exact_mod_cast (by omega : 0 < σ)
  induction w, hw using Nat.le_induction with
  | base =>
    have := TT_pos h6 hP 1 le_rfl (by omega)
    rw [hD 1 le_rfl, h1]; positivity
  | succ n hn ih =>
    have := TT_pos h6 hP n (by omega) (by omega)
    have := ih (by omega)
    rw [hD n (by omega)]; positivity

lemma D_upper (w : ℕ) (hw : 2 ≤ w) : D w ≤ (σ:ℝ)^w / (w*(w+1)) := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  induction w, hw using Nat.le_induction with
  | base =>
    have := TT_le3 h6 hP 1 le_rfl
    rw [hD 1 le_rfl, h1]
    norm_num
    nlinarith
  | succ n hn ih =>
    have := TT_le3 h6 hP n (by omega)
    rw [hD n (by omega)]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < (σ:ℝ)^n := by positivity
    calc _ ≤ (σ:ℝ)^n / (n*(n+1)) + (σ:ℝ)^n * 3 / ((n+1)*(n+2)) := by gcongr
      _ = (σ:ℝ)^n * ((n+2)/n + 3) / ((n+1)*(n+2)) := by field_simp
      _ ≤ (σ:ℝ)^n * σ / ((n+1)*(n+2)) := by
        have : ((n:ℝ)+2)/n ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        gcongr; linarith
      _ = _ := by push_cast; rw [pow_succ]; ring

lemma D_neg : D (2*σ+10) < 0 := by
  have hs : (6:ℝ) ≤ σ := by exact_mod_cast h6
  have e1 := hD (2*σ+7) (by omega)
  have e2 := hD (2*σ+8) (by omega)
  have e3 := hD (2*σ+9) (by omega)
  have u := D_upper h6 hP h1 hD (2*σ+7) (by omega)
  have c := TT_comb h6 hP
  have p8 := TT_pos h6 hP (2*σ+8) (by omega) le_rfl
  have p7 := le_max_right 0 (TT P σ (2*σ+7))
  have p7' := le_max_left 0 (TT P σ (2*σ+7))
  set a := max 0 (TT P σ (2*σ+7))
  set b := TT P σ (2*σ+8)
  set c' := TT P σ (2*σ+9)
  rw [show 2*σ+10 = 2*σ+9+1 by ring, e3, show 2*σ+9 = 2*σ+8+1 by ring, e2,
    show 2*σ+8 = 2*σ+7+1 by ring, e1]
  have hp : (0:ℝ) < (σ:ℝ)^(2*σ+7) := by positivity
  set q := (σ:ℝ)^(2*σ+7)
  have hq1 : (σ:ℝ)^(2*σ+7+1) = q * σ := pow_succ _ _
  have hq2 : (σ:ℝ)^(2*σ+7+1+1) = q * σ * σ := by rw [pow_succ, hq1]
  rw [hq1, hq2]
  push_cast at u ⊢
  set x := (σ:ℝ)
  have k1 : q / ((2*x+7)*(2*x+7+1)) ≤ q * (7/5) / ((2*x+10)*(2*x+11)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2*x+10)*(2*x+11) ≤ 7/5*((2*x+7)*(2*x+7+1)) := by nlinarith
    nlinarith
  have k2 : q * TT P σ (2*σ+7) / ((2*x+7+1)*(2*x+7+2)) ≤ q * (5/4*a) / ((2*x+10)*(2*x+11)) := by
    calc _ ≤ q * a / ((2*x+7+1)*(2*x+7+2)) := by gcongr
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2*x+10)*(2*x+11) ≤ 5/4*((2*x+7+1)*(2*x+7+2)) := by nlinarith
        calc _ ≤ q * a * (5/4*((2*x+7+1)*(2*x+7+2))) := by gcongr
          _ = _ := by ring
  have k3 : q * x * b / ((2*x+7+1+1)*(2*x+7+1+2)) ≤ q * (6/5*x*b) / ((2*x+10)*(2*x+11)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2*x+10)*(2*x+11) ≤ 6/5*((2*x+7+1+1)*(2*x+7+1+2)) := by nlinarith
    calc _ ≤ q * x * b * (6/5*((2*x+7+1+1)*(2*x+7+1+2))) := by gcongr
      _ = _ := by ring
  have k4 : q * x * x * c' / ((2*x+7+1+1+1)*(2*x+7+1+1+2)) = q * (x^2*c') / ((2*x+10)*(2*x+11)) := by
    ring
  have k5 : q * (7/5) / ((2*x+10)*(2*x+11)) + q * (5/4*a) / ((2*x+10)*(2*x+11))
      + q * (6/5*x*b) / ((2*x+10)*(2*x+11)) + q * (x^2*c') / ((2*x+10)*(2*x+11)) < 0 := by
    have : q * (7/5) / ((2*x+10)*(2*x+11)) + q * (5/4*a) / ((2*x+10)*(2*x+11))
      + q * (6/5*x*b) / ((2*x+10)*(2*x+11)) + q * (x^2*c') / ((2*x+10)*(2*x+11))
      = q * x^2 / ((2*x+10)*(2*x+11)) * (7/5/x^2 + 5/4/x^2*a + 6/5/x*b + c') := by
      field_simp
    rw [this]
    exact mul_neg_of_pos_of_neg (by positivity) c
  have c4 : q * x * x * c' / ((2*x+7+1+1+1)*(2*x+7+1+1+2)) = q * x * x * c' / ((2*x+7+1+1+1)*(2*x+7+1+1+2)) := rfl
  norm_num [add_assoc] at u k1 k2 k3 k4 k5 ⊢
  linarith
end

/-- **Sign of the deviation.** -/
theorem dev_sign {P : ℕ → ℕ} {σ : ℕ} (hσ : 2 ≤ σ)
    (hP : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, P d = σ ^ n) {D : ℕ → ℝ} (h1 : D 1 = 0)
    (hD : ∀ w : ℕ, 1 ≤ w → D (w+1) = D w + (σ:ℝ)^w * TT P σ w / ((w+1)*(w+2))) :
    (∀ w, 2 ≤ w → w < cross σ → 0 < D w) ∧ ∀ w, cross σ ≤ w → D w < 0 := by
  rcases Nat.lt_or_ge σ 6 with h | h
  · interval_cases σ
    · exact small2 hP h1 hD
    · exact small3 hP h1 hD
    · exact small4 hP h1 hD
    · exact small5 hP h1 hD
  · have hc : cross σ = 2*σ+10 := by unfold cross; split_ifs <;> omega
    rw [hc]
    refine ⟨fun w h2 hw => D_pos h hP h1 hD w h2 (by omega), ?_⟩
    refine finish_neg hD hσ (2*σ+10) (by omega) (D_pos h hP h1 hD _ (by omega) (by omega))
      (D_neg h hP h1 hD) fun w hw => TT_anti hσ hP w (by omega) (by omega)


/-! ### Part II: periodic words -/

/-- `f` has period `q` on the interval `[l, r)`. -/
def Per {α : Type*} (f : ℕ → α) (q l r : ℕ) : Prop :=
  ∀ i j, l ≤ i → i < r → l ≤ j → j < r → i ≡ j [MOD q] → f i = f j

section per
variable {α : Type*} {f : ℕ → α}

lemma Per.mono {q l r l' r' : ℕ} (h : Per f q l r) (hl : l ≤ l') (hr : r' ≤ r) : Per f q l' r' :=
  fun i j a b c d e => h i j (by omega) (by omega) (by omega) (by omega) e

lemma Per.step {q l r i : ℕ} (h : Per f q l r) (h1 : l ≤ i) (h2 : i + q < r) : f i = f (i + q) :=
  h i (i+q) h1 (by omega) (by omega) h2 (by simp [Nat.ModEq])

lemma per_of_step {q l r : ℕ} (h : ∀ i, l ≤ i → i + q < r → f i = f (i + q)) : Per f q l r := by
  have key : ∀ m i, l ≤ i → i + q * m < r → f i = f (i + q * m) := by
    intro m
    induction m with
    | zero => intro i _ _; simp
    | succ m ih =>
      intro i h1 h2
      rw [mul_add, mul_one] at h2 ⊢
      rw [ih i h1 (by omega), h (i + q*m) (by omega) (by omega)]
      congr 1; ring
  have key2 : ∀ i j, i ≤ j → l ≤ i → j < r → i ≡ j [MOD q] → f i = f j := by
    intro i j hij h1 h2 h3
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hij).1 h3
    have : j = i + q * m := by omega
    subst this
    exact key m i h1 h2
  intro i j h1 h2 h3 h4 h5
  rcases le_total i j with h | h
  · exact key2 i j h h1 h4 h5
  · exact (key2 j i h h3 h2 h5.symm).symm

lemma Per.sub {p q l r : ℕ} (hp : Per f p l r) (hq : Per f q l r) (hpq : p < q)
    (hlen : l + p + q ≤ r) : Per f (q - p) l r := by
  apply per_of_step
  intro i h1 h2
  by_cases h : i + q < r
  · rw [hq.step h1 h, hp.step (i := i + (q-p)) (by omega) (by omega)]
    congr 1; omega
  · have e1 := hp.step (i := i - p) (by omega) (by omega)
    have e2 := hq.step (i := i - p) (by omega) (by omega)
    rw [show i - p + p = i by omega] at e1
    rw [show i - p + q = i + (q-p) by omega] at e2
    rw [← e1, e2]

lemma fine_wilf {l r : ℕ} : ∀ N p q, p + q ≤ N → 0 < p → 0 < q → l + p + q ≤ r →
    Per f p l r → Per f q l r → Per f (Nat.gcd p q) l r := by
  intro N
  induction N with
  | zero => intro p q h h1; omega
  | succ N ih =>
    intro p q h hp hq hlen h1 h2
    rcases lt_trichotomy p q with hlt | heq | hgt
    · have := ih p (q-p) (by omega) hp (by omega) (by omega) h1 (h1.sub h2 hlt hlen)
      rwa [Nat.gcd_sub_self_right hlt.le] at this
    · subst heq; rwa [Nat.gcd_self]
    · have := ih (p-q) q (by omega) (by omega) hq (by omega) (h2.sub h1 hgt (by omega)) h2
      rwa [Nat.gcd_sub_self_left hgt.le] at this

lemma exists_rep (p l x : ℕ) (hp : 0 < p) : ∃ y, l ≤ y ∧ y < l + p ∧ y ≡ x [MOD p] := by
  refine ⟨l + (x + (p-1)*l) % p, by omega, by have := Nat.mod_lt (x + (p-1)*l) hp; omega, ?_⟩
  have h1 : l + (x + (p-1)*l) % p ≡ l + (x + (p-1)*l) [MOD p] :=
    Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
  have h2 : l + (x + (p-1)*l) = x + p * l := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p-1, by omega⟩
    simp; ring
  rw [h2] at h1
  exact h1.trans (by simp [Nat.ModEq])

lemma Per.ext {p d l r l' r' : ℕ} (h : Per f p l r) (hd : Per f d l' r') (hdp : d ∣ p) (hp : 0 < p)
    (hl : l ≤ l') (hr : r' ≤ r) (hlen : l' + p ≤ r') : Per f d l r := by
  intro i j h1 h2 h3 h4 h5
  obtain ⟨i', a1, a2, a3⟩ := exists_rep p l' i hp
  obtain ⟨j', b1, b2, b3⟩ := exists_rep p l' j hp
  rw [← h i' i (by omega) (by omega) h1 h2 a3, ← h j' j (by omega) (by omega) h3 h4 b3]
  exact hd i' j' a1 (by omega) b1 (by omega)
    ((a3.of_dvd hdp).trans (h5.trans (b3.of_dvd hdp).symm))

/-- Period `p` on `[a, n - c)` and no proper divisor of `p` is a period there. -/
def Mm (f : ℕ → α) (n p a c : ℕ) : Prop :=
  Per f p a (n - c) ∧ ∀ d, d ∣ p → d < p → ¬ Per f d a (n - c)

/-- As `Mm`, and the periodic stretch can be extended neither to the left nor to the right. -/
def Xx (f : ℕ → α) (n p a c : ℕ) : Prop :=
  Mm f n p a c ∧ (a = 0 ∨ ¬ Per f p (a-1) (n-c)) ∧ (c = 0 ∨ ¬ Per f p a (n-(c-1)))

lemma per_union {p a b i e : ℕ} (h1 : Per f p a b) (h2 : Per f p i e) (h : i + p ≤ b)
    (h' : a + p ≤ e) : Per f p (min a i) (max b e) := by
  apply per_of_step
  intro j hj1 hj2
  by_cases h3 : a ≤ j ∧ j + p < b
  · exact h1.step h3.1 h3.2
  · exact h2.step (by omega) (by omega)

lemma loc {w k p a c q i : ℕ} (hX : Xx f (w+k) p a c) (hp : 1 ≤ p) (hpac : p + a + c ≤ w)
    (hwk : w ≤ k) (hq : 1 ≤ q) (hiq : i + q ≤ w) (hrep : ∀ j < k, f (i + j) = f (i + q + j)) :
    a ≤ i ∧ i + q + c ≤ w ∧ p ∣ q := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hX
  have hQ : Per f q i (i+q+k) := by
    apply per_of_step
    intro j hj1 hj2
    have := hrep (j - i) (by omega)
    rw [show i + (j-i) = j by omega, show i + q + (j-i) = j + q by omega] at this
    exact this
  have hG : Per f (Nat.gcd p q) (max a i) (min (w+k-c) (i+q+k)) :=
    fine_wilf _ p q le_rfl hp hq (by omega) (h1.mono (by omega) (by omega))
      (hQ.mono (by omega) (by omega))
  have hG2 := h1.ext hG (Nat.gcd_dvd_left p q) hp (by omega) (by omega) (by omega)
  have hg : Nat.gcd p q = p := by
    by_contra hne
    exact h2 _ (Nat.gcd_dvd_left p q)
      (lt_of_le_of_ne (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hne) hG2
  have hpq : p ∣ q := hg ▸ Nat.gcd_dvd_right p q
  rw [hg] at hG
  have hQ2 := hQ.ext hG hpq hq (by omega) (by omega) (by omega)
  have hple := Nat.le_of_dvd hq hpq
  have hU := per_union h1 hQ2 (by omega) (by omega)
  refine ⟨?_, ?_, hpq⟩
  · by_contra h
    rcases h3 with h3 | h3
    · omega
    · exact h3 (hU.mono (by omega) (by omega))
  · by_contra h
    rcases h4 with h4 | h4
    · omega
    · exact h4 (hU.mono (by omega) (by omega))

lemma rep_of_mem {w k p a c i : ℕ} (hX : Xx f (w+k) p a c)
    (h1 : a ≤ i) (h2 : i + p + c ≤ w) : ∀ j < k, f (i + j) = f (i + p + j) := by
  intro j hj
  rw [hX.1.1.step (i := i + j) (by omega) (by omega)]
  congr 1; ring

lemma Xx_unique {w k p a c p' a' c' : ℕ} (hwk : w ≤ k) (hX : Xx f (w+k) p a c) (hp : 1 ≤ p)
    (hpac : p + a + c ≤ w) (hX' : Xx f (w+k) p' a' c') (hp' : 1 ≤ p') (hpac' : p' + a' + c' ≤ w) :
    p = p' ∧ a = a' ∧ c = c' := by
  have A := loc hX hp hpac hwk hp' (i := a') (by omega) (rep_of_mem hX' le_rfl (by omega))
  have B := loc hX hp hpac hwk hp' (i := w - p' - c') (by omega)
    (rep_of_mem hX' (by omega) (by omega))
  have A' := loc hX' hp' hpac' hwk hp (i := a) (by omega) (rep_of_mem hX le_rfl (by omega))
  have B' := loc hX' hp' hpac' hwk hp (i := w - p - c) (by omega)
    (rep_of_mem hX (by omega) (by omega))
  have := Nat.dvd_antisymm A.2.2 A'.2.2
  omega

lemma Xx_exists {w k q i : ℕ} (hq : 1 ≤ q) (hiq : i + q ≤ w)
    (hrep : ∀ j < k, f (i + j) = f (i + q + j)) :
    ∃ p a c, 1 ≤ p ∧ p + a + c ≤ w ∧ Xx f (w+k) p a c := by
  classical
  have hQ : Per f q i (i+q+k) := by
    apply per_of_step
    intro j hj1 hj2
    have := hrep (j - i) (by omega)
    rw [show i + (j-i) = j by omega, show i + q + (j-i) = j + q by omega] at this
    exact this
  have hex : ∃ p, 1 ≤ p ∧ ∃ a c, p + a + c ≤ w ∧ Per f p a (w+k-c) :=
    ⟨q, hq, i, w - q - i, by omega, hQ.mono le_rfl (by omega)⟩
  obtain ⟨h1, hex2⟩ := Nat.find_spec hex
  have hmin := fun m (h : m < Nat.find hex) => Nat.find_min hex h
  set p := Nat.find hex
  have hex3 : ∃ s a c, a + c = s ∧ p + a + c ≤ w ∧ Per f p a (w+k-c) := by
    obtain ⟨a, c, h⟩ := hex2; exact ⟨a+c, a, c, rfl, h⟩
  obtain ⟨a, c, e, h2, h3⟩ := Nat.find_spec hex3
  have hmin3 := fun m (h : m < Nat.find hex3) => Nat.find_min hex3 h
  refine ⟨p, a, c, h1, h2, ⟨h3, ?_⟩, ?_, ?_⟩
  · intro d hd hdp hP
    exact hmin d hdp ⟨Nat.pos_of_dvd_of_pos hd h1, a, c, by omega, hP⟩
  · by_contra h
    push Not at h
    exact hmin3 (a-1+c) (by omega) ⟨a-1, c, rfl, by omega, h.2⟩
  · by_contra h
    push Not at h
    exact hmin3 (a+(c-1)) (by omega) ⟨a, c-1, rfl, by omega, h.2⟩

end per

lemma card_image_last {β : Type*} [DecidableEq β] (g : ℕ → β) (w : ℕ)
    [DecidablePred fun i => ∀ j, i < j → j ≤ w → g i ≠ g j] :
    ((range (w+1)).image g).card =
      ((range (w+1)).filter fun i => ∀ j, i < j → j ≤ w → g i ≠ g j).card := by
  classical
  symm
  apply card_bij (fun i _ => g i)
  · intro i hi; exact mem_image_of_mem _ (mem_filter.1 hi).1
  · intro i hi j hj h
    simp only [mem_filter, mem_range] at hi hj
    rcases lt_trichotomy i j with hl | hl | hl
    · exact absurd h (hi.2 j hl (by omega))
    · exact hl
    · exact absurd h.symm (hj.2 i hl (by omega))
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
    have hne : ((range (w+1)).filter fun j => g j = g i).Nonempty := ⟨i, by simp [mem_range.1 hi]⟩
    obtain ⟨m, hm, hmax⟩ := exists_max_image _ id hne
    simp only [mem_filter, mem_range, id] at hm hmax
    refine ⟨m, ?_, hm.2⟩
    simp only [mem_filter, mem_range]
    refine ⟨hm.1, fun j h1 h2 h3 => ?_⟩
    have := hmax j ⟨by omega, by rw [← h3, hm.2]⟩
    omega

section words
variable {σ : ℕ} [NeZero σ]

lemma letter_lt {n : ℕ} (s : Fin n → Fin σ) (i : ℕ) (h : i < n) : letter s i = s ⟨i, h⟩ := by
  simp [letter, h]

lemma letter_ext {n : ℕ} {s t : Fin n → Fin σ} (h : ∀ i < n, letter s i = letter t i) : s = t := by
  funext ⟨i, hi⟩
  have := h i hi
  rwa [letter_lt _ _ hi, letter_lt _ _ hi] at this

lemma kmer_eq_iff {k n : ℕ} (s : Fin n → Fin σ) (i i' : ℕ) :
    kmer k s i = kmer k s i' ↔ ∀ j < k, letter s (i+j) = letter s (i'+j) := by
  constructor
  · intro h j hj; exact congrFun h ⟨j, hj⟩
  · intro h; funext j; exact h j j.2

variable (σ) in
/-- number of primitive words -/
noncomputable def prim (p : ℕ) : ℕ := by
  classical exact (univ.filter fun u : Fin p → Fin σ => Mm (letter u) p p 0 0).card

open Classical in
lemma card_Mm (n p a c : ℕ) (hp : 1 ≤ p) (h : a + p + c ≤ n) :
    (univ.filter fun v : Fin n → Fin σ => Mm (letter v) n p a c).card = prim σ p * σ ^ (a+c) := by
  have e : prim σ p * σ^(a+c) = ((univ : Finset (Fin a → Fin σ)) ×ˢ
      ((univ.filter fun u : Fin p → Fin σ => Mm (letter u) p p 0 0) ×ˢ
        (univ : Finset (Fin c → Fin σ)))).card := by
    rw [card_product, card_product]
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
    unfold prim
    rw [pow_add]; ring
  rw [e]
  refine card_nbij'
    (fun v => (fun j => letter v j, fun j => letter v (a+j), fun j => letter v (n-c+j)))
    (fun x j => if (j:ℕ) < a then letter x.1 j else if (j:ℕ) < n - c then
      letter x.2.1 ((j-a) % p) else letter x.2.2 (j-(n-c))) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    simp only [coe_product, coe_univ, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_univ,
      Set.mem_ofPred_eq, and_true]
    have hl : ∀ i < p, letter (fun j : Fin p => letter v (a+j)) i = letter v (a+i) :=
      fun i hi => letter_lt _ _ hi
    refine ⟨?_, ?_⟩
    · intro i j _ hi _ hj hij
      simp only [Nat.sub_zero] at hi hj
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
      rw [hij]
    · intro d hd hdp hP
      refine hv.2 d hd hdp (hv.1.ext (l' := a) (r' := a+p) ?_ hd hp le_rfl (by omega) le_rfl)
      intro i j h1 h2 h3 h4 h5
      have := hP (i-a) (j-a) (by omega) (by omega) (by omega) (by omega) ?_
      · rw [hl _ (by omega), hl _ (by omega)] at this
        rwa [show a + (i-a) = i by omega, show a + (j-a) = j by omega] at this
      · apply Nat.ModEq.add_left_cancel' a
        rwa [show a + (i-a) = i by omega, show a + (j-a) = j by omega]
  · rintro ⟨x, u, y⟩ hx
    simp only [coe_product, coe_univ, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_univ,
      Set.mem_ofPred_eq, and_true] at hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    set v : Fin n → Fin σ := fun j => if (j:ℕ) < a then letter x j else if (j:ℕ) < n - c then
      letter u ((j-a) % p) else letter y (j-(n-c)) with hv
    have hl : ∀ i, a ≤ i → i < n - c → letter v i = letter u ((i-a) % p) := by
      intro i h1 h2
      rw [letter_lt _ _ (by omega), hv]
      simp [show ¬ i < a by omega, h2]
    refine ⟨?_, ?_⟩
    · intro i j h1 h2 h3 h4 h5
      rw [hl i h1 h2, hl j h3 h4]
      congr 1
      have : i - a ≡ j - a [MOD p] := by
        apply Nat.ModEq.add_left_cancel' a
        rwa [show a + (i-a) = i by omega, show a + (j-a) = j by omega]
      exact this
    · intro d hd hdp hP
      refine hx.2 d hd hdp ?_
      intro i j _ hi _ hj hij
      simp only [Nat.sub_zero] at hi hj
      have := hP (a+i) (a+j) (by omega) (by omega) (by omega) (by omega) (hij.add_left a)
      rw [hl _ (by omega) (by omega), hl _ (by omega) (by omega)] at this
      rwa [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt hj] at this
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    funext ⟨j, hj⟩
    simp only
    split_ifs with h1 h2
    · rw [letter_lt _ _ h1, letter_lt _ _ hj]
    · have hm := Nat.mod_lt (j-a) hp
      rw [letter_lt _ _ hm]
      simp only
      rw [← letter_lt v j hj]
      apply hv.1 _ _ (by omega) (by omega) (by omega) h2
      calc a + (j-a) % p ≡ a + (j-a) [MOD p] := (Nat.mod_modEq _ _).add_left a
        _ = j := by omega
    · rw [letter_lt _ _ (by omega)]
      simp only
      rw [← letter_lt v j hj]; congr 1; omega
  · rintro ⟨x, u, y⟩ hx
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext ⟨j, hj⟩
      rw [letter_lt _ _ (by simp only; omega)]
      simp [hj, letter]
    · funext ⟨j, hj⟩
      rw [letter_lt _ _ (by simp only; omega)]
      simp [show a + j < n - c by omega, letter, Nat.mod_eq_of_lt hj, hj]
    · funext ⟨j, hj⟩
      rw [letter_lt _ _ (by simp only; omega)]
      simp [show ¬ (n - c + j < a) by omega, letter, hj]

open Classical in
lemma prim_sum (n : ℕ) (hn : 1 ≤ n) : ∑ d ∈ n.divisors, prim σ d = σ ^ n := by
  have h1 : ∀ d ∈ n.divisors, prim σ d =
      (univ.filter fun v : Fin n → Fin σ => Mm (letter v) n d 0 0).card := by
    intro d hd
    rw [card_Mm n d 0 0 (Nat.pos_of_mem_divisors hd) (by have := Nat.divisor_le hd; omega)]
    simp
  rw [sum_congr rfl h1, ← card_biUnion]
  · rw [show σ^n = (univ : Finset (Fin n → Fin σ)).card by simp]
    congr 1
    apply eq_univ_of_forall
    intro v
    have hex : ∃ d, d ∣ n ∧ Per (letter v) d 0 n := by
      refine ⟨n, dvd_rfl, ?_⟩
      intro i j _ hi _ hj hij
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
      rw [hij]
    rw [mem_biUnion]
    refine ⟨Nat.find hex, Nat.mem_divisors.2 ⟨(Nat.find_spec hex).1, by omega⟩, ?_⟩
    rw [mem_filter]
    refine ⟨mem_univ _, (Nat.find_spec hex).2, ?_⟩
    intro d hd hlt hP
    exact Nat.find_min hex hlt ⟨hd.trans (Nat.find_spec hex).1, hP⟩
  · intro d hd d' hd' hne
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    rw [mem_filter] at hv hv'
    obtain ⟨-, a1, a2⟩ := hv
    obtain ⟨-, b1, b2⟩ := hv'
    simp only [Finset.mem_coe] at hd hd'
    have hdn := Nat.dvd_of_mem_divisors hd
    have hdn' := Nat.dvd_of_mem_divisors hd'
    have hd0 := Nat.pos_of_mem_divisors hd
    have hd0' := Nat.pos_of_mem_divisors hd'
    have half : ∀ e, e ∣ n → e ≠ n → 2 * e ≤ n := by
      rintro e ⟨m, rfl⟩ h
      have : m ≠ 0 := by rintro rfl; omega
      have : m ≠ 1 := by rintro rfl; simp at h
      have : 2 ≤ m := by omega
      nlinarith
    by_cases h1 : d = n
    · subst h1
      exact a2 d' hdn' (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn') (Ne.symm hne)) b1
    by_cases h2 : d' = n
    · subst h2
      exact b2 d hdn (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn) hne) a1
    have i1 := half d hdn h1
    have i2 := half d' hdn' h2
    have hG := fine_wilf _ d d' le_rfl hd0 hd0' (by omega) a1 b1
    apply hne
    have g1 : Nat.gcd d d' = d := by
      by_contra h
      exact a2 _ (Nat.gcd_dvd_left _ _) (lt_of_le_of_ne (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left _ _)) h) hG
    have g2 : Nat.gcd d d' = d' := by
      by_contra h
      exact b2 _ (Nat.gcd_dvd_right _ _) (lt_of_le_of_ne (Nat.le_of_dvd hd0' (Nat.gcd_dvd_right _ _)) h) hG
    rw [← g1, g2]

/-- number of ways to stop a periodic stretch at distance `m` from the border -/
noncomputable def ee (s : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 else s^m - s^(m-1)

lemma Mm_of_left {α : Type*} {f : ℕ → α} {n p a c a' c' : ℕ} (hp : 1 ≤ p) (h : a + p + c ≤ n)
    (ha : a' ≤ a) (hc : c' ≤ c) (hM : Mm f n p a' c') : Mm f n p a c :=
  ⟨hM.1.mono ha (by omega), fun d hd hdp hP =>
    hM.2 d hd hdp (hM.1.ext hP hd hp ha (by omega) (by omega))⟩

lemma Mm_shrink {α : Type*} {f : ℕ → α} {n p a c a' c' : ℕ} (ha : a' ≤ a) (hc : c' ≤ c)
    (hM : Mm f n p a c) (hP : Per f p a' (n-c')) : Mm f n p a' c' :=
  ⟨hP, fun d hd hdp h => hM.2 d hd hdp (h.mono ha (by omega))⟩

open Classical in
lemma card_Xx (n p a c : ℕ) (hp : 1 ≤ p) (h : a + p + c ≤ n) :
    ((univ.filter fun v : Fin n → Fin σ => Xx (letter v) n p a c).card : ℝ)
      = prim σ p * ee σ a * ee σ c := by
  set M : ℕ → ℕ → Finset (Fin n → Fin σ) := fun a c => univ.filter fun v => Mm (letter v) n p a c
    with hMdef
  have hM : ∀ a' c', a' ≤ a → c' ≤ c → ((M a' c').card : ℝ) = prim σ p * (σ:ℝ)^a' * (σ:ℝ)^c' := by
    intro a' c' h1 h2
    rw [hMdef]; simp only
    rw [card_Mm n p a' c' hp (by omega)]; push_cast; rw [pow_add]; ring
  have hsub : ∀ a' c', a' ≤ a → c' ≤ c → M a' c' ⊆ M a c := by
    intro a' c' h1 h2 v hv
    rw [hMdef] at *
    simp only [mem_filter, mem_univ, true_and] at *
    exact Mm_of_left hp h h1 h2 hv
  have mM : ∀ a c v, v ∈ M a c ↔ Mm (letter v) n p a c := by intro a c v; simp [hMdef]
  have mX : ∀ v, v ∈ (univ.filter fun v : Fin n → Fin σ => Xx (letter v) n p a c) ↔
    Xx (letter v) n p a c := by intro v; simp
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos c with hc | hc
  · have : (univ.filter fun v : Fin n → Fin σ => Xx (letter v) n p a c) = M a c := by
      ext v; rw [mX, mM]; simp [Xx, ha, hc]
    rw [this, hM a c le_rfl le_rfl]; simp [ee, ha, hc]
  · have : (univ.filter fun v : Fin n → Fin σ => Xx (letter v) n p a c) = M a c \ M a (c-1) := by
      ext v
      rw [mX, Finset.mem_sdiff, mM, mM]; unfold Xx
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, fun h => (h3.resolve_left (by omega)) h.1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inl ha, Or.inr fun h => h2 (Mm_shrink le_rfl (by omega) h1 h)⟩
    rw [this, cast_card_sdiff (hsub a (c-1) le_rfl (by omega)), hM a c le_rfl le_rfl,
      hM a (c-1) le_rfl (by omega)]
    simp [ee, ha, hc.ne']; ring
  · have : (univ.filter fun v : Fin n → Fin σ => Xx (letter v) n p a c) = M a c \ M (a-1) c := by
      ext v
      rw [mX, Finset.mem_sdiff, mM, mM]; unfold Xx
      constructor
      · rintro ⟨h1, h3, -⟩; exact ⟨h1, fun h => (h3.resolve_left (by omega)) h.1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inr fun h => h2 (Mm_shrink (by omega) le_rfl h1 h), Or.inl hc⟩
    rw [this, cast_card_sdiff (hsub (a-1) c (by omega) le_rfl), hM a c le_rfl le_rfl,
      hM (a-1) c (by omega) le_rfl]
    simp [ee, hc, ha.ne']; ring
  · have : (univ.filter fun v : Fin n → Fin σ => Xx (letter v) n p a c)
        = M a c \ (M (a-1) c ∪ M a (c-1)) := by
      ext v
      rw [mX, Finset.mem_sdiff, mem_union, mM, mM, mM, not_or]; unfold Xx
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun h => (h2.resolve_left (by omega)) h.1, fun h => (h3.resolve_left (by omega)) h.1⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, Or.inr fun h => h2 (Mm_shrink (by omega) le_rfl h1 h),
          Or.inr fun h => h3 (Mm_shrink le_rfl (by omega) h1 h)⟩
    have hint : M (a-1) c ∩ M a (c-1) = M (a-1) (c-1) := by
      ext v
      rw [mem_inter, mM, mM, mM]
      constructor
      · rintro ⟨h1, h2⟩
        refine Mm_shrink le_rfl (by omega) h1 ?_
        have := per_union h1.1 h2.1 (by omega) (by omega)
        exact this.mono (by omega) (by omega)
      · intro h1
        exact ⟨Mm_of_left hp (by omega) le_rfl (by omega) h1, Mm_of_left hp (by omega) (by omega) le_rfl h1⟩
    have hun := card_union_add_card_inter (M (a-1) c) (M a (c-1))
    rw [hint] at hun
    have hun' : ((M (a-1) c ∪ M a (c-1)).card : ℝ) + (M (a-1) (c-1)).card
      = (M (a-1) c).card + (M a (c-1)).card := by exact_mod_cast hun
    rw [this, cast_card_sdiff (union_subset (hsub (a-1) c (by omega) le_rfl)
      (hsub a (c-1) le_rfl (by omega))), hM a c le_rfl le_rfl]
    rw [hM (a-1) (c-1) (by omega) (by omega), hM (a-1) c (by omega) le_rfl,
      hM a (c-1) le_rfl (by omega)] at hun'
    simp only [ee, ha.ne', hc.ne', ite_false]
    linear_combination -hun'

end words
/-! ### Part III: from the density to words of length `w + k` -/

section avg
variable {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}

open Classical in
lemma avg_min [Nonempty X] (K : Finset X) (x : X) (hx : x ∈ K) :
    (univ.filter fun ρ : X ≃ Fin N => ∀ y ∈ K, ρ x ≤ ρ y).card * K.card
      = Fintype.card (X ≃ Fin N) := by
  have h1 : ∀ y ∈ K, (univ.filter fun ρ : X ≃ Fin N => ∀ z ∈ K, ρ y ≤ ρ z).card
      = (univ.filter fun ρ : X ≃ Fin N => ∀ z ∈ K, ρ x ≤ ρ z).card := by
    intro y hy
    have hs : ∀ z ∈ K, Equiv.swap x y z ∈ K := by
      intro z hz
      rcases Equiv.swap_apply_eq_iff.1 (rfl : Equiv.swap x y z = _) with _
      by_cases h1 : z = x
      · subst h1; simpa using hy
      by_cases h2 : z = y
      · subst h2; simpa using hx
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine card_nbij' (fun ρ => (Equiv.swap x y).trans ρ) (fun ρ => (Equiv.swap x y).trans ρ)
      ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Equiv.trans_apply,
        Equiv.swap_apply_left] at hρ ⊢
      exact fun z hz => hρ _ (hs z hz)
    · intro ρ hρ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Equiv.trans_apply,
        Equiv.swap_apply_right] at hρ ⊢
      exact fun z hz => hρ _ (hs z hz)
    · intro ρ _; ext z; simp
    · intro ρ _; ext z; simp
  have h2 : ∑ y ∈ K, (univ.filter fun ρ : X ≃ Fin N => ∀ z ∈ K, ρ y ≤ ρ z).card
      = Fintype.card (X ≃ Fin N) := by
    rw [← card_biUnion]
    · rw [← card_univ]
      congr 1
      apply eq_univ_of_forall
      intro ρ
      obtain ⟨m, hm, hmin⟩ := exists_min_image K ρ ⟨x, hx⟩
      rw [mem_biUnion]
      exact ⟨m, hm, by simpa using hmin⟩
    · intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro ρ h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hab (ρ.injective (le_antisymm (h1 b hb) (h2 a ha)))
  rw [← h2, sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]

end avg

section dens
variable {σ : ℕ} [NeZero σ]

/-- `v` (of length `w + k`) is a gamechanger for `ρ`. -/
def GC {k : ℕ} (ρ : KOrder σ k) (w : ℕ) (g : ℕ → Fin k → Fin σ) : Prop :=
  (∀ i ≤ w, ρ (g 0) ≤ ρ (g i)) ∨ ∀ i < w, ρ (g w) < ρ (g i)

lemma Selects.unique {k : ℕ} {ρ : KOrder σ k} {w n : ℕ} {s : Fin n → Fin σ} {j i i' : ℕ}
    (h : Selects ρ w s j i) (h' : Selects ρ w s j i') : i = i' := by
  rcases lt_trichotomy i i' with hl | hl | hl
  · exact absurd (h.2.2.1 i' h'.1 h'.2.1) (not_le.2 (h'.2.2.2 i h.1 hl))
  · exact hl
  · exact absurd (h'.2.2.1 i h.1 h.2.1) (not_le.2 (h.2.2.2 i' h'.1 hl))

lemma Selects.exists {k : ℕ} (ρ : KOrder σ k) {w n : ℕ} (hw : 1 ≤ w) (s : Fin n → Fin σ) (j : ℕ) :
    ∃ i, Selects ρ w s j i := by
  classical
  have hex : ∃ i, j ≤ i ∧ i < j + w ∧ ∀ l, j ≤ l → l < j + w → ρ (kmer k s i) ≤ ρ (kmer k s l) := by
    obtain ⟨m, hm, hmin⟩ := exists_min_image (Ico j (j+w)) (fun i => ρ (kmer k s i))
      ⟨j, by rw [mem_Ico]; omega⟩
    rw [mem_Ico] at hm
    exact ⟨m, hm.1, hm.2, fun l h1 h2 => hmin l (by rw [mem_Ico]; omega)⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, h3, fun l hl hl' => ?_⟩
  by_contra h
  exact Nat.find_min hex hl' ⟨hl, by omega, fun l' a b => (not_lt.1 h).trans (h3 l' a b)⟩

/-- the position selected in the window that starts at `j` -/
noncomputable def pos {k : ℕ} (ρ : KOrder σ k) {w n : ℕ} (hw : 1 ≤ w) (s : Fin n → Fin σ) (j : ℕ) : ℕ :=
  Classical.choose (Selects.exists ρ hw s j)

lemma pos_spec {k : ℕ} (ρ : KOrder σ k) {w n : ℕ} (hw : 1 ≤ w) (s : Fin n → Fin σ) (j : ℕ) :
    Selects ρ w s j (pos ρ hw s j) := Classical.choose_spec (Selects.exists ρ hw s j)

lemma pos_mono {k : ℕ} (ρ : KOrder σ k) {w n : ℕ} (hw : 1 ≤ w) (s : Fin n → Fin σ) (j : ℕ) :
    pos ρ hw s j ≤ pos ρ hw s (j+1) := by
  have h1 := pos_spec ρ hw s j
  have h2 := pos_spec ρ hw s (j+1)
  by_contra h
  push Not at h
  have a := h1.2.2.2 _ (by have := h2.1; omega) h
  have b := h2.2.2.1 (pos ρ hw s j) (by have := h2.1; omega) (by have := h1.2.1; omega)
  exact absurd b (not_le.2 a)

lemma pos_ne_iff {k : ℕ} (ρ : KOrder σ k) {w n : ℕ} (hw : 1 ≤ w) (s : Fin n → Fin σ) (j : ℕ) :
    pos ρ hw s (j+1) ≠ pos ρ hw s j ↔ GC ρ w fun i => kmer k s (j+i) := by
  have h1 := pos_spec ρ hw s j
  have h2 := pos_spec ρ hw s (j+1)
  constructor
  · intro hne
    by_contra hG
    unfold GC at hG
    push Not at hG
    obtain ⟨⟨i, hi, hi'⟩, l, hl, hl'⟩ := hG
    rw [Nat.add_zero] at hi'
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    set x := pos ρ hw s j
    set y := pos ρ hw s (j+1)
    have hx : ρ (kmer k s x) ≤ ρ (kmer k s (j+w)) := (a3 (j+l) (by omega) (by omega)).trans hl'
    have hy : j < x := by
      by_contra h
      have hxj : x = j := by omega
      rw [hxj] at hx a3
      by_cases hiw : i = w
      · subst hiw; exact absurd hx (not_le.2 hi')
      · exact absurd (a3 (j+i) (by omega) (by omega)) (not_le.2 hi')
    have : Selects ρ w s (j+1) x := by
      refine ⟨hy, by omega, ?_, fun l h1 h2 => a4 l (by omega) h2⟩
      intro l h1 h2
      by_cases hlw : l = j + w
      · rw [hlw]; exact hx
      · exact a3 l (by omega) (by omega)
    exact hne (Selects.unique (pos_spec ρ hw s (j+1)) this)
  · rintro (hG | hG)
    · have : Selects ρ w s j j := by
        refine ⟨le_rfl, by omega, ?_, fun l h1 h2 => by omega⟩
        intro l h3 h4
        have := hG (l-j) (by omega)
        simp only [Nat.add_zero] at this
        rwa [show j + (l-j) = l by omega] at this
      rw [Selects.unique h1 this]
      have := h2.1; omega
    · have : Selects ρ w s (j+1) (j+w) := by
        refine ⟨by omega, by omega, ?_, ?_⟩
        · intro l h3 h4
          by_cases hlw : l = j + w
          · rw [hlw]
          · have := hG (l-j) (by omega)
            simp only at this
            rw [show j + (l-j) = l by omega] at this
            exact this.le
        · intro l h3 h4
          have := hG (l-j) (by omega)
          simp only at this
          rwa [show j + (l-j) = l by omega] at this
      rw [Selects.unique h2 this]
      have := h1.2.1; omega

open Classical in
lemma card_image_mono (f : ℕ → ℕ) (hf : ∀ j, f j ≤ f (j+1)) (m : ℕ) :
    ((range (m+1)).image f).card = 1 + ((range m).filter fun j => f (j+1) ≠ f j).card := by
  have hm : Monotone f := monotone_nat_of_le_succ hf
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, image_insert, range_add_one (n := m), filter_insert]
    by_cases h : f (m+1) = f m
    · rw [ite_eq_right (by simpa using h), insert_eq_of_mem, ← range_add_one, ih]
      rw [h, ← range_add_one]; exact mem_image_of_mem _ (by simp)
    · rw [ite_eq_left h, card_insert_of_notMem, card_insert_of_notMem (by simp), ← range_add_one, ih]
      · ring
      · intro hc
        rw [← range_add_one] at hc
        obtain ⟨i, hi, hi'⟩ := mem_image.1 hc
        have := hm (Nat.lt_succ_iff.1 (mem_range.1 hi))
        have := hf m
        omega

open Classical in
lemma card_marked {k : ℕ} (ρ : KOrder σ k) {w : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) (m : ℕ)
    (s : Fin (m + (w + k - 1)) → Fin σ) :
    (marked ρ w s).card =
      1 + ((range m).filter fun j => GC ρ w fun i => kmer k s (j+i)).card := by
  have h1 : marked ρ w s = (range (m+1)).image (pos ρ hw s) := by
    ext i
    simp only [marked, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hi, j, hj, hS⟩
      exact ⟨j, by omega, Selects.unique (pos_spec ρ hw s j) hS⟩
    · rintro ⟨j, hj, rfl⟩
      have := pos_spec ρ hw s j
      exact ⟨by have := this.2.1; omega, j, by omega, this⟩
  rw [h1, card_image_mono _ (pos_mono ρ hw s)]
  congr 2
  ext j
  simp only [mem_filter, pos_ne_iff]

/-- factor of length `L` at position `j` -/
def fac {n : ℕ} (L : ℕ) (s : Fin n → Fin σ) (j : ℕ) : Fin L → Fin σ := fun i => letter s (j+i)

lemma kmer_fac {n k L : ℕ} (s : Fin n → Fin σ) (j i : ℕ) (h : i + k ≤ L) :
    kmer k (fac L s j) i = kmer k s (j+i) := by
  funext x
  unfold kmer fac
  rw [letter_lt _ _ (by omega)]
  simp only
  congr 1; ring

open Classical in
lemma card_fac (L j r : ℕ) (v : Fin L → Fin σ) :
    (univ.filter fun s : Fin (j + L + r) → Fin σ => fac L s j = v).card = σ ^ (j + r) := by
  have e : σ^(j+r) = ((univ : Finset (Fin j → Fin σ)) ×ˢ (univ : Finset (Fin r → Fin σ))).card := by
    rw [card_product]; simp [pow_add]
  rw [e]
  refine card_nbij' (fun s => (fun i => letter s i, fun i => letter s (j+L+i)))
    (fun x i => if (i:ℕ) < j then letter x.1 i else if (i:ℕ) < j + L then letter v (i-j)
      else letter x.2 (i-(j+L))) ?_ ?_ ?_ ?_
  · intro s _; simp
  · rintro ⟨x, y⟩ _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    funext ⟨i, hi⟩
    unfold fac
    rw [letter_lt _ _ (by simp only; omega)]
    simp [hi, letter]
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs
    funext ⟨i, hi⟩
    simp only
    split_ifs with h1 h2
    · rw [letter_lt _ _ h1, letter_lt _ _ hi]
    · rw [← hs, letter_lt _ _ (by omega), fac, ← letter_lt s i hi]
      simp only
      congr 1; omega
    · rw [letter_lt _ _ (by omega)]
      simp only
      rw [← letter_lt s i hi]; congr 1; omega
  · rintro ⟨x, y⟩ _
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext ⟨i, hi⟩
      rw [letter_lt _ _ (by simp only; omega)]
      simp [hi, letter]
    · funext ⟨i, hi⟩
      rw [letter_lt _ _ (by simp only; omega)]
      simp [show ¬ (j + L + i < j) by omega, hi, letter]

open Classical in
/-- number of gamechangers -/
noncomputable def nGC {k : ℕ} (ρ : KOrder σ k) (w : ℕ) : ℕ :=
  (univ.filter fun v : Fin (w+k) → Fin σ => GC ρ w (kmer k v)).card

omit [NeZero σ] in
lemma GC_congr {k : ℕ} {ρ : KOrder σ k} {w : ℕ} {g g' : ℕ → Fin k → Fin σ}
    (h : ∀ i ≤ w, g i = g' i) : GC ρ w g ↔ GC ρ w g' := by
  unfold GC
  rw [h 0 (by omega), h w le_rfl]
  constructor
  · rintro (h1 | h1)
    · exact Or.inl fun i hi => by rw [← h i hi]; exact h1 i hi
    · exact Or.inr fun i hi => by rw [← h i hi.le]; exact h1 i hi
  · rintro (h1 | h1)
    · exact Or.inl fun i hi => by rw [h i hi]; exact h1 i hi
    · exact Or.inr fun i hi => by rw [h i hi.le]; exact h1 i hi

open Classical in
lemma card_GC_at {k : ℕ} (ρ : KOrder σ k) (w n j : ℕ) (h : j + (w+k) ≤ n) :
    (univ.filter fun s : Fin n → Fin σ => GC ρ w fun i => kmer k s (j+i)).card
      = nGC ρ w * σ ^ (n - (w+k)) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = j + (w+k) + r := ⟨n - (j + (w+k)), by omega⟩
  have h1 : (univ.filter fun s : Fin (j+(w+k)+r) → Fin σ => GC ρ w fun i => kmer k s (j+i))
      = (univ.filter fun v : Fin (w+k) → Fin σ => GC ρ w (kmer k v)).biUnion
        fun v => univ.filter fun s => fac (w+k) s j = v := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, exists_eq_right']
    exact GC_congr fun i hi => (kmer_fac s j i (by omega)).symm
  rw [h1, card_biUnion]
  · rw [sum_congr rfl fun v _ => card_fac (w+k) j r v, sum_const, smul_eq_mul, nGC]
    congr 2; omega
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro s h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hab (h1.symm.trans h2)

open Classical in
lemma expectedDensity_eq {k : ℕ} (ρ : KOrder σ k) {w : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) (m : ℕ) :
    expectedDensity ρ w (m + (w + k - 1)) =
      (1 + m * ((nGC ρ w : ℝ) / (σ:ℝ)^(w+k))) / ((m + (w+k-1) : ℕ) : ℝ) := by
  have hs : (0:ℝ) < σ := by exact_mod_cast Nat.pos_of_neZero σ
  unfold expectedDensity
  rw [← sum_div]
  have h1 : ∑ s : Fin (m + (w+k-1)) → Fin σ, ((marked ρ w s).card : ℝ)
      = (σ:ℝ)^(m+(w+k-1)) * (1 + m * ((nGC ρ w : ℝ) / (σ:ℝ)^(w+k))) := by
    have h2 : ∑ s : Fin (m + (w+k-1)) → Fin σ, (marked ρ w s).card
        = σ^(m+(w+k-1)) + ∑ j ∈ range m, nGC ρ w * σ^(m+(w+k-1) - (w+k)) := by
      rw [sum_congr rfl fun s _ => card_marked ρ hw hk m s, sum_add_distrib]
      congr 1
      · simp
      · simp_rw [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [← card_filter, card_GC_at ρ w _ j (by omega)]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have h2' : ∑ s : Fin (0 + (w+k-1)) → Fin σ, ((marked ρ w s).card : ℝ) = (σ:ℝ)^(0+(w+k-1)) := by
        rw [range_zero, sum_empty, add_zero] at h2
        exact_mod_cast h2
      rw [h2']; simp
    · have h2' : ∑ s : Fin (m + (w+k-1)) → Fin σ, ((marked ρ w s).card : ℝ)
        = (σ:ℝ)^(m+(w+k-1)) + m * (nGC ρ w * (σ:ℝ)^(m+(w+k-1) - (w+k))) := by
        rw [sum_const, card_range, smul_eq_mul] at h2
        exact_mod_cast h2
      rw [h2']
      have : (σ:ℝ)^(m+(w+k-1)) = (σ:ℝ)^(m+(w+k-1) - (w+k)) * (σ:ℝ)^(w+k) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
  rw [h1]; field_simp

/-- The limit in the definition of the density exists; it is the proportion of gamechangers. -/
theorem tendsto_expectedDensity {k : ℕ} (ρ : KOrder σ k) {w : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) :
    Tendsto (fun n => expectedDensity ρ w n) atTop (nhds ((nGC ρ w : ℝ) / (σ:ℝ)^(w+k))) := by
  rw [← tendsto_add_atTop_iff_nat (w+k-1)]
  simp_rw [expectedDensity_eq ρ hw hk]
  set g := (nGC ρ w : ℝ) / (σ:ℝ)^(w+k)
  set c := w+k-1
  have hc : 1 ≤ c := by omega
  have h0 : Tendsto (fun m : ℕ => ((m + c : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat c)
  have h1 : Tendsto (fun m : ℕ => g + (1 - c * g) / ((m + c : ℕ) : ℝ)) atTop (nhds (g + 0)) :=
    tendsto_const_nhds.add (h0.const_div_atTop _)
  rw [add_zero] at h1
  refine h1.congr fun m => ?_
  have : ((m + c : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast; ring

lemma density_eq {k : ℕ} (ρ : KOrder σ k) {w : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) :
    density ρ w = (nGC ρ w : ℝ) / (σ:ℝ)^(w+k) :=
  (tendsto_expectedDensity ρ hw hk).limUnder_eq

/-- the number of distinct `k`-mers among the first `w + 1` -/
noncomputable def nk {k : ℕ} (w : ℕ) (g : ℕ → Fin k → Fin σ) : ℕ := by
  classical exact ((range (w+1)).image g).card

open Classical in
/-- the probability that `v` is a gamechanger (Lemma 1 of the paper) -/
noncomputable def PP {k : ℕ} (w : ℕ) (g : ℕ → Fin k → Fin σ) : ℝ :=
  (if ∃ i < w, g i = g w then 1 else 2) / (nk w g : ℝ)

open Classical in
lemma avg_GC {k : ℕ} {w : ℕ} (hw : 1 ≤ w) (g : ℕ → Fin k → Fin σ) :
    ((univ.filter fun ρ : KOrder σ k => GC ρ w g).card : ℝ) =
      (Fintype.card (KOrder σ k) : ℝ) * PP w g := by
  set K := (range (w+1)).image g with hK
  have m0 : g 0 ∈ K := mem_image_of_mem _ (by simp)
  have mw : g w ∈ K := mem_image_of_mem _ (by simp)
  have hKc : (0:ℝ) < K.card := by exact_mod_cast card_pos.2 ⟨_, m0⟩
  have a0 := avg_min (N := σ^k) K (g 0) m0
  have aw := avg_min (N := σ^k) K (g w) mw
  have a0' : ((univ.filter fun ρ : KOrder σ k => ∀ y ∈ K, ρ (g 0) ≤ ρ y).card : ℝ)
      = Fintype.card (KOrder σ k) / K.card := by
    rw [eq_div_iff hKc.ne']; exact_mod_cast a0
  have aw' : ((univ.filter fun ρ : KOrder σ k => ∀ y ∈ K, ρ (g w) ≤ ρ y).card : ℝ)
      = Fintype.card (KOrder σ k) / K.card := by
    rw [eq_div_iff hKc.ne']; exact_mod_cast aw
  have e0 : ∀ ρ : KOrder σ k, (∀ y ∈ K, ρ (g 0) ≤ ρ y) ↔ ∀ i ≤ w, ρ (g 0) ≤ ρ (g i) := by
    intro ρ; rw [hK]; simp
  have hPP : PP w g = (if ∃ i < w, g i = g w then 1 else 2) / (K.card : ℝ) := by
    unfold PP nk; rw [hK]
  rw [hPP]
  by_cases hu : ∃ i < w, g i = g w
  · rw [ite_eq_left hu]
    have : (univ.filter fun ρ : KOrder σ k => GC ρ w g)
        = univ.filter fun ρ : KOrder σ k => ∀ y ∈ K, ρ (g 0) ≤ ρ y := by
      ext ρ
      simp only [mem_filter, mem_univ, true_and]
      rw [e0]
      constructor
      · rintro (h | h)
        · exact h
        · obtain ⟨i, hi, hi'⟩ := hu
          exact absurd (h i hi) (by rw [hi']; exact lt_irrefl _)
      · exact Or.inl
    rw [this, a0']; ring
  · rw [ite_eq_right hu]
    have hu' : ∀ i < w, g i ≠ g w := fun i hi h => hu ⟨i, hi, h⟩
    have : (univ.filter fun ρ : KOrder σ k => GC ρ w g)
        = (univ.filter fun ρ : KOrder σ k => ∀ y ∈ K, ρ (g 0) ≤ ρ y) ∪
          univ.filter fun ρ : KOrder σ k => ∀ y ∈ K, ρ (g w) ≤ ρ y := by
      ext ρ
      simp only [mem_filter, mem_univ, true_and, mem_union]
      rw [e0]
      unfold GC
      refine or_congr Iff.rfl ?_
      constructor
      · intro h y hy
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        rw [mem_range] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
        · exact (h i h1).le
        · rw [h1]
      · intro h i hi
        refine lt_of_le_of_ne (h _ (mem_image_of_mem _ (by simp; omega))) fun he => ?_
        exact hu' i hi (ρ.injective he).symm
    rw [this, card_union_of_disjoint]
    · push_cast; rw [a0', aw']; ring
    · rw [disjoint_left]
      intro ρ h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hu' 0 (by omega) (ρ.injective (le_antisymm (h1 _ mw) (h2 _ m0)))

open Classical in
/-- Lemmas 1 and 2 of the paper. -/
lemma DR_eq_avg {k w : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) :
    DR σ k w = (∑ v : Fin (w+k) → Fin σ, PP w (kmer k v)) / (σ:ℝ)^(w+k) := by
  have hN : (0:ℝ) < Fintype.card (KOrder σ k) := by
    have : Nonempty (KOrder σ k) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
    exact_mod_cast Fintype.card_pos
  unfold DR
  rw [sum_congr rfl fun ρ _ => density_eq ρ hw hk, ← sum_div]
  have : ∑ ρ : KOrder σ k, (nGC ρ w : ℝ)
      = Fintype.card (KOrder σ k) * ∑ v : Fin (w+k) → Fin σ, PP w (kmer k v) := by
    rw [mul_sum, ← sum_congr rfl fun v _ => avg_GC hw (kmer k v)]
    have : ∑ ρ : KOrder σ k, nGC ρ w
        = ∑ v : Fin (w+k) → Fin σ, (univ.filter fun ρ : KOrder σ k => GC ρ w (kmer k v)).card := by
      simp_rw [nGC, card_filter]
      exact sum_comm
    exact_mod_cast this
  rw [this]; field_simp

/-- the index set of the triples (period, distance from the left end, distance from the right end) -/
def trip (w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 w).biUnion fun p => (range (w-p+1)).biUnion fun m =>
    (antidiagonal m).image fun x => (p, x.1, x.2)

lemma mem_trip {w p a c : ℕ} : (p, a, c) ∈ trip w ↔ 1 ≤ p ∧ p + a + c ≤ w := by
  simp only [trip, mem_biUnion, mem_Icc, mem_range, mem_image, HasAntidiagonal.mem_antidiagonal, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨p, h1, m, h2, a, c, h3, rfl, rfl, rfl⟩; omega
  · intro h; exact ⟨p, by omega, a+c, by omega, a, c, rfl, rfl, rfl, rfl⟩

lemma sum_trip (w : ℕ) (F : ℕ → ℕ → ℕ → ℝ) : ∑ x ∈ trip w, F x.1 x.2.1 x.2.2 =
    ∑ p ∈ Icc 1 w, ∑ m ∈ range (w-p+1), ∑ x ∈ antidiagonal m, F p x.1 x.2 := by
  unfold trip
  rw [sum_biUnion]
  · refine sum_congr rfl fun p _ => ?_
    rw [sum_biUnion]
    · refine sum_congr rfl fun m _ => ?_
      rw [sum_image]
      intro x _ y _ h
      simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    · intro m _ m' _ hne
      rw [Function.onFun, disjoint_left]
      intro x h1 h2
      simp only [mem_image, HasAntidiagonal.mem_antidiagonal] at h1 h2
      obtain ⟨y, hy, rfl⟩ := h1
      obtain ⟨z, hz, h⟩ := h2
      simp only [Prod.mk.injEq, true_and] at h
      omega
  · intro p _ p' _ hne
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    simp only [mem_biUnion, mem_image] at h1 h2
    obtain ⟨_, _, y, hy, rfl⟩ := h1
    obtain ⟨_, _, z, hz, h⟩ := h2
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm

lemma PP_of_Xx {k w p a c : ℕ} (hwk : w ≤ k) (hp : 1 ≤ p) (hpac : p + a + c ≤ w)
    (v : Fin (w+k) → Fin σ) (hX : Xx (letter v) (w+k) p a c) :
    PP w (kmer k v) = (if c = 0 then 1 else 2) / ((p:ℝ) + (a + c : ℕ)) := by
  classical
  have h1 : (∃ i < w, kmer k v i = kmer k v w) ↔ c = 0 := by
    constructor
    · rintro ⟨i, hi, h⟩
      rw [kmer_eq_iff] at h
      have := loc hX hp hpac hwk (q := w - i) (i := i) (by omega) (by omega)
        (by rw [show i + (w-i) = w by omega]; exact h)
      omega
    · intro hc
      refine ⟨w-p, by omega, ?_⟩
      rw [kmer_eq_iff]
      have := rep_of_mem hX (i := w-p) (by omega) (by omega)
      rwa [show w - p + p = w by omega] at this
  have h2 : nk w (kmer k v) = p + (a + c) := by
    unfold nk
    rw [card_image_last]
    have : ((range (w+1)).filter fun i => ∀ j, i < j → j ≤ w → kmer k v i ≠ kmer k v j)
        = range (w+1) \ Ico a (w+1-p-c) := by
      ext i
      simp only [mem_filter, mem_range, Finset.mem_sdiff, mem_Ico, not_and, not_lt]
      refine and_congr_right fun hi => ?_
      constructor
      · intro h h3
        by_contra h4
        exact h (i+p) (by omega) (by omega)
          ((kmer_eq_iff _ _ _).2 (rep_of_mem hX (by omega) (by omega)))
      · intro h j hj hj' he
        rw [kmer_eq_iff] at he
        have := loc hX hp hpac hwk (q := j - i) (i := i) (by omega) (by omega)
          (by rw [show i + (j-i) = j by omega]; exact he)
        have hpq := Nat.le_of_dvd (by omega) this.2.2
        have := h this.1
        omega
    rw [this, card_sdiff_of_subset]
    · simp; omega
    · intro i; simp only [mem_Ico, mem_range]; omega
  unfold PP
  rw [h2]
  simp only [h1]
  push_cast; rfl

lemma PP_of_not {k w : ℕ} (v : Fin (w+k) → Fin σ)
    (h : ¬ ∃ p a c, 1 ≤ p ∧ p + a + c ≤ w ∧ Xx (letter v) (w+k) p a c) :
    PP w (kmer k v) = 2 / ((w:ℝ)+1) := by
  classical
  have hinj : ∀ i j, i < j → j ≤ w → kmer k v i ≠ kmer k v j := by
    intro i j hij hj he
    rw [kmer_eq_iff] at he
    exact h (Xx_exists (q := j - i) (i := i) (by omega) (by omega)
      (by rw [show i + (j-i) = j by omega]; exact he))
  have h1 : ¬ ∃ i < w, kmer k v i = kmer k v w := by
    rintro ⟨i, hi, he⟩; exact hinj i w hi le_rfl he
  have h2 : nk w (kmer k v) = w + 1 := by
    unfold nk
    rw [card_image_last, filter_true_of_mem, card_range]
    intro i _ j h1 h2; exact hinj i j h1 h2
  unfold PP
  rw [h2, ite_eq_right h1]; push_cast; rfl

/-- the deviation -/
noncomputable def Dev (P : ℕ → ℕ) (s : ℝ) (w : ℕ) : ℝ :=
  ∑ p ∈ Icc 1 w, ∑ m ∈ range (w-p+1), ∑ x ∈ antidiagonal m,
    (P p : ℝ) * ee s x.1 * ee s x.2 *
      ((if x.2 = 0 then 1 else 2) / ((p:ℝ) + (x.1 + x.2 : ℕ)) - 2 / ((w:ℝ)+1))

open Classical in
lemma sum_PP {k w : ℕ} (hwk : w ≤ k) :
    ∑ v : Fin (w+k) → Fin σ, PP w (kmer k v)
      = (σ:ℝ)^(w+k) * (2 / ((w:ℝ)+1)) + Dev (prim σ) σ w := by
  set F : ℕ → ℕ → ℕ → ℝ := fun p a c =>
    (if c = 0 then 1 else 2) / ((p:ℝ) + (a + c : ℕ)) - 2 / ((w:ℝ)+1) with hF
  have h1 : ∀ v : Fin (w+k) → Fin σ, PP w (kmer k v) = 2 / ((w:ℝ)+1) +
      ∑ x ∈ trip w, if Xx (letter v) (w+k) x.1 x.2.1 x.2.2 then F x.1 x.2.1 x.2.2 else 0 := by
    intro v
    by_cases h : ∃ p a c, 1 ≤ p ∧ p + a + c ≤ w ∧ Xx (letter v) (w+k) p a c
    · obtain ⟨p, a, c, hp, hpac, hX⟩ := h
      rw [sum_eq_single (p, a, c)]
      · rw [ite_eq_left hX, PP_of_Xx hwk hp hpac v hX, hF]; ring
      · rintro ⟨p', a', c'⟩ hm hne
        rw [mem_trip] at hm
        rw [ite_eq_right]
        intro hX'
        obtain ⟨rfl, rfl, rfl⟩ := Xx_unique hwk hX hp hpac hX' hm.1 hm.2
        exact hne rfl
      · intro hm; exact absurd (mem_trip.2 ⟨hp, hpac⟩) hm
    · rw [PP_of_not v h, sum_eq_zero, add_zero]
      rintro ⟨p, a, c⟩ hm
      rw [mem_trip] at hm
      rw [ite_eq_right]
      intro hX; exact h ⟨p, a, c, hm.1, hm.2, hX⟩
  rw [sum_congr rfl fun v _ => h1 v, sum_add_distrib, sum_comm]
  congr 1
  · simp
  · unfold Dev
    rw [← sum_trip w fun p a c => (prim σ p : ℝ) * ee σ a * ee σ c *
      ((if c = 0 then 1 else 2) / ((p:ℝ) + (a + c : ℕ)) - 2 / ((w:ℝ)+1))]
    refine sum_congr rfl ?_
    rintro ⟨p, a, c⟩ hm
    rw [mem_trip] at hm
    simp only
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_Xx (w+k) p a c hm.1 (by omega)]

/-- Theorem 2 of the paper. -/
theorem DR_formula {k w : ℕ} (hw : 1 ≤ w) (hwk : w ≤ k) :
    DR σ k w = 2 / ((w:ℝ)+1) + Dev (prim σ) σ w / (σ:ℝ)^(w+k) := by
  have hs : (0:ℝ) < σ := by exact_mod_cast Nat.pos_of_neZero σ
  rw [DR_eq_avg hw (by omega), sum_PP hwk]
  field_simp

end dens

/-! ### Part IV: the recurrence for the deviation -/

section recur
variable (s : ℝ)

lemma ee_succ (m : ℕ) : ee s (m+1) = (s-1) * s^m := by
  simp [ee, pow_succ]; ring

/-- number of pairs, unweighted -/
noncomputable def cc (m : ℕ) : ℝ := ∑ x ∈ antidiagonal m, ee s x.1 * ee s x.2

lemma hh (m : ℕ) : (∑ x ∈ antidiagonal m, s^x.1 * ee s x.2) * s = s^(m+1) + m * (s-1) * s^m := by
  cases m with
  | zero => simp [ee]
  | succ m =>
    rw [Nat.sum_antidiagonal_succ']
    have : ∑ x ∈ antidiagonal m, s^x.1 * ee s (x.2+1) = ∑ x ∈ antidiagonal m, (s-1) * s^m := by
      refine sum_congr rfl fun x hx => ?_
      rw [ee_succ, ← HasAntidiagonal.mem_antidiagonal.1 hx, pow_add]; ring
    simp only at this ⊢
    rw [this]
    simp [ee]; ring

lemma cc_succ (m : ℕ) : cc s (m+1) * s = (s-1) * (2 * s^(m+1) + m * (s-1) * s^m) := by
  unfold cc
  rw [Nat.sum_antidiagonal_succ]
  have : ∑ x ∈ antidiagonal m, ee s (x.1+1) * ee s x.2
      = (s-1) * ∑ x ∈ antidiagonal m, s^x.1 * ee s x.2 := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [ee_succ]; ring
  simp only at this ⊢
  rw [this, ee_succ, add_mul, mul_assoc (s-1) _ s, hh]
  simp [ee]; ring

/-- partial sums -/
noncomputable def AA (t : ℕ) : ℝ := ∑ m ∈ range (t+1), cc s m

lemma AA_eq (t : ℕ) : AA s t * s = s^(t+1) + t * (s-1) * s^t := by
  induction t with
  | zero => simp [AA, cc, ee]
  | succ t ih =>
    have : AA s (t+1) = AA s t + cc s (t+1) := by unfold AA; rw [sum_range_succ]
    rw [this, add_mul, ih, cc_succ]; push_cast; ring

lemma bb_eq (m : ℕ) : ∑ x ∈ antidiagonal m, ee s x.1 * ee s x.2 * (if x.2 = 0 then 1 else 2)
    = 2 * cc s m - ee s m := by
  have h : ∑ x ∈ antidiagonal m, (if x.2 = 0 then ee s x.1 * ee s x.2 else 0) = ee s m := by
    rw [sum_eq_single (m, 0)]
    · simp [ee]
    · rintro ⟨a, b⟩ hx hne
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [ite_eq_right]
      rintro h; simp only at h hx; subst h; apply hne; simp at hx; rw [hx]
    · intro h; simp at h
  rw [← h, cc, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

lemma Dev_eq (P : ℕ → ℕ) (w : ℕ) : Dev P s w = ∑ p ∈ Icc 1 w, (P p : ℝ) *
    (∑ m ∈ range (w-p+1), (2 * cc s m - ee s m) / ((p:ℝ) + m) - 2 / ((w:ℝ)+1) * AA s (w-p)) := by
  unfold Dev
  refine sum_congr rfl fun p _ => ?_
  rw [AA, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← bb_eq, cc, sum_div, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal.1 hx]; ring

lemma sum_lin (w : ℕ) (x : ℝ) : ∑ p ∈ Icc 1 w, (2 * s + (x - 2 * p) * (s-1))
    = w * (2 * s + x * (s-1)) - w * (w+1) * (s-1) := by
  induction w with
  | zero => simp
  | succ w ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

lemma Dev_succ (P : ℕ → ℕ) (hs : 0 < s) (w : ℕ) :
    Dev P s (w+1) = Dev P s w + s^w * TT P s w / ((w+1)*(w+2)) := by
  rw [Dev_eq, Dev_eq, sum_Icc_succ_top (by omega)]
  have hw1 : (w:ℝ) + 1 ≠ 0 := by positivity
  have hw2 : (w:ℝ) + 2 ≠ 0 := by positivity
  have h1 : ∀ p ∈ Icc 1 w, (P p : ℝ) * (∑ m ∈ range (w+1-p+1), (2 * cc s m - ee s m) / ((p:ℝ) + m)
      - 2 / (((w+1:ℕ):ℝ)+1) * AA s (w+1-p))
      = (P p : ℝ) * (∑ m ∈ range (w-p+1), (2 * cc s m - ee s m) / ((p:ℝ) + m)
        - 2 / ((w:ℝ)+1) * AA s (w-p))
        + (P p : ℝ) / s^p * (2 * s + ((w:ℝ) - 2*p) * (s-1)) * (s^w / ((w+1)*(w+2))) := by
    intro p hp
    rw [mem_Icc] at hp
    obtain ⟨t, rfl⟩ : ∃ t, w = p + t := ⟨w - p, by omega⟩
    rw [show p + t + 1 - p = t + 1 by omega, show p + t - p = t by omega, sum_range_succ _ (t+1)]
    have e1 : AA s (t+1) = AA s t + cc s (t+1) := by unfold AA; rw [sum_range_succ]
    have e2 : AA s t = (s^(t+1) + t * (s-1) * s^t) / s := by rw [eq_div_iff hs.ne', AA_eq]
    have e3 : cc s (t+1) = (s-1) * (2 * s^(t+1) + t * (s-1) * s^t) / s := by
      rw [eq_div_iff hs.ne', cc_succ]
    rw [e1, e2, e3, ee_succ]
    push_cast at hw1 hw2 ⊢
    have hw1' : (p:ℝ) + (t+1) ≠ 0 := by rwa [← add_assoc]
    have hw2' : (p:ℝ) + t + 1 + 1 ≠ 0 := by rwa [add_assoc _ (1:ℝ) 1, one_add_one_eq_two]
    rw [pow_add s p t, pow_succ s t]
    field_simp
    ring
  rw [sum_congr rfl h1, sum_add_distrib, ← sum_mul]
  have h2 : TT P s w = -(w * P (w+1)) / s^w
      + ∑ p ∈ Icc 1 w, (P p : ℝ) / s^p * (2 * s + ((w:ℝ) - 2*p) * (s-1)) := by
    have : ∑ p ∈ Icc 1 w, rh P s p * (2 * s + ((w : ℝ) - 2 * p) * (s - 1))
        = ∑ p ∈ Icc 1 w, (2 * s + ((w : ℝ) - 2 * p) * (s - 1))
          - ∑ p ∈ Icc 1 w, (P p : ℝ) / s^p * (2 * s + ((w:ℝ) - 2*p) * (s-1)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ => ?_
      unfold rh; ring
    unfold TT
    rw [this, sum_lin]
    unfold rh
    rw [pow_succ]
    field_simp
    ring
  rw [h2]
  have e0 : cc s 0 = 1 := by simp [cc, ee]
  have e0' : ee s 0 = 1 := by simp [ee]
  have e0'' : AA s 0 = 1 := by simp [AA, e0]
  simp only [Nat.sub_self, zero_add, range_one, sum_singleton, e0, e0', e0'']
  generalize ∑ p ∈ Icc 1 w, (P p : ℝ) / s^p * (2 * s + ((w:ℝ) - 2*p) * (s-1)) = B
  generalize ∑ p ∈ Icc 1 w, (P p : ℝ) * (∑ m ∈ range (w-p+1), (2 * cc s m - ee s m) / ((p:ℝ) + m)
        - 2 / ((w:ℝ)+1) * AA s (w-p)) = A
  have hw3 : (w:ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma Dev_one (P : ℕ → ℕ) : Dev P s 1 = 0 := by
  simp [Dev]; norm_num

end recur

/-- The crossing point is `17` for `σ = 2, 3`, `19` for `σ = 4` and `2 σ + 10` for `σ ≥ 5`. -/
theorem crossing (σ : ℕ) [NeZero σ] (hσ : 2 ≤ σ) (k w : ℕ) (h2 : 2 ≤ w) (hwk : w ≤ k) :
    (w < cross σ → 2 / ((w : ℝ) + 1) < DR σ k w) ∧ (cross σ ≤ w → DR σ k w < 2 / ((w : ℝ) + 1)) := by
  have hs : (0:ℝ) < σ := by exact_mod_cast (by omega : 0 < σ)
  have key := dev_sign (P := prim σ) (D := Dev (prim σ) σ) hσ (fun n hn => prim_sum n hn)
    (Dev_one _ _) (fun w _ => Dev_succ _ _ hs w)
  rw [DR_formula (by omega) hwk]
  constructor
  · intro h
    have := key.1 w h2 h
    have : 0 < Dev (prim σ) σ w / (σ:ℝ)^(w+k) := by positivity
    linarith
  · intro h
    have := div_neg_of_neg_of_pos (key.2 w h) (show (0:ℝ) < (σ:ℝ)^(w+k) by positivity)
    linarith

theorem solution : Statement := by
  intro σ _ hσ
  refine ⟨cross σ, ?_, fun k w h2 hwk => crossing σ hσ k w h2 hwk⟩
  unfold cross; split_ifs <;> omega

end Swarm
