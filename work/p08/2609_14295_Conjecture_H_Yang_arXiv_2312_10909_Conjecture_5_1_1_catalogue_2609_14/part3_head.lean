
/-! ### The conjecture -/

/-- The Laguerre expression of order `m`:
`L_m(a)(n) = (1/2) ∑_{j=0}^{2m} (-1)^{j+m} C(2m,j) a(n+j) a(n+2m-j)`. -/
def laguerre (m : ℕ) (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  (1 / 2) * ∑ j ∈ Finset.range (2 * m + 1),
    (-1) ^ (j + m) * ((2 * m).choose j : ℚ) * a (n + j) * a (n + 2 * m - j)

/-- Table 1 of arXiv:2312.10909, rows `k = 1..5`, columns `m = 1..11`. -/
def table1 : List (List ℕ) :=
  TABP

/-- Table 2 of arXiv:2312.10909, rows `k = 1..5`, columns `m = 1..11`. -/
def table2 : List (List ℕ) :=
  TABB

/-- The threshold `L_p(k,m)`, for `1 ≤ k ≤ 5` and `1 ≤ m ≤ 11`. -/
def Lp (k m : ℕ) : ℕ := (table1.getD (k - 1) []).getD (m - 1) 0

/-- The threshold `L_p̄(k,m)`, for `1 ≤ k ≤ 5` and `1 ≤ m ≤ 11`. -/
def Lpbar (k m : ℕ) : ℕ := (table2.getD (k - 1) []).getD (m - 1) 0

/-- Yang, arXiv:2312.10909, Conjecture 5.1 (1), with the thresholds printed in Tables 1 and 2:
for `1 ≤ m ≤ 11` and `1 ≤ k ≤ 5`, `Δ^k p(n)` (resp. `Δ^k p̄(n)`) satisfies the Laguerre inequality
of order `m` when `n ≥ L_p(k,m)` (resp. `n ≥ L_p̄(k,m)`). Here `Δ f(n) = f(n+1) - f(n)`, which is
Mathlib's `fwdDiff 1`. -/
def Statement : Prop :=
  ∀ m k : ℕ, 1 ≤ m → m ≤ 11 → 1 ≤ k → k ≤ 5 →
    (∀ n : ℕ, Lp k m ≤ n → 0 ≤ laguerre m ((fwdDiff 1)^[k] p) n) ∧
    (∀ n : ℕ, Lpbar k m ≤ n → 0 ≤ laguerre m ((fwdDiff 1)^[k] pbar) n)

/-- The backward difference `a(n) - a(n-1)`, the convention of arXiv:2609.14295. -/
def bwdDiff (a : ℕ → ℚ) (n : ℕ) : ℚ := a n - a (n - 1)

/-- Conjecture H of arXiv:2609.14295: the same claim, with the same tables, for iterated backward
differences. (All the thresholds are larger than `k`, so the value of `a (n - 1)` at `n = 0`
plays no role.) -/
def StatementBackward : Prop :=
  ∀ m k : ℕ, 1 ≤ m → m ≤ 11 → 1 ≤ k → k ≤ 5 →
    (∀ n : ℕ, Lp k m ≤ n → 0 ≤ laguerre m (bwdDiff^[k] p) n) ∧
    (∀ n : ℕ, Lpbar k m ≤ n → 0 ≤ laguerre m (bwdDiff^[k] pbar) n)

/-! ### Evaluation from a list of values -/

/-- integer iterated difference -/
def dZ (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => a i
  | k + 1, i => dZ a k (i + 1) - dZ a k i

/-- integer Laguerre sum -/
def LZ (m : ℕ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => LZ m a j + (-1) ^ (j + m) * ((2 * m).choose j : ℤ) * a j * a (2 * m - j)

lemma LZ_eq (m : ℕ) (a : ℕ → ℤ) (N : ℕ) : LZ m a N = ∑ j ∈ Finset.range N,
    (-1) ^ (j + m) * ((2 * m).choose j : ℤ) * a j * a (2 * m - j) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, LZ, ih]

lemma iter_eq (f : ℕ → ℚ) (a : ℕ → ℤ) (n k L : ℕ) (h : ∀ i ≤ L + k, f (n + i) = a i) :
    ∀ i ≤ L, (fwdDiff 1)^[k] f (n + i) = dZ a k i := by
  induction k generalizing L with
  | zero => intro i hi; exact h i (by omega)
  | succ k ih =>
    have h1 := ih (L + 1) (fun i hi => h i (by omega))
    intro i hi
    rw [Function.iterate_succ_apply', fwdDiff, add_assoc, h1 (i + 1) (by omega), h1 i (by omega),
      dZ]
    push_cast; rfl

lemma neg_of_vals (f : ℕ → ℚ) (k m n : ℕ) (vs : List ℕ)
    (h : ∀ i ≤ 2 * m + k, f (n + i) = ((vs.getD i 0 : ℕ) : ℚ))
    (hn : LZ m (dZ (fun i => ((vs.getD i 0 : ℕ) : ℤ)) k) (2 * m + 1) < 0) :
    laguerre m ((fwdDiff 1)^[k] f) n < 0 := by
  have h1 := iter_eq f (fun i => ((vs.getD i 0 : ℕ) : ℤ)) n k (2 * m)
    (fun i hi => by rw [h i hi]; simp)
  have h2 : laguerre m ((fwdDiff 1)^[k] f) n
      = (1 / 2) * ((LZ m (dZ (fun i => ((vs.getD i 0 : ℕ) : ℤ)) k) (2 * m + 1) : ℤ) : ℚ) := by
    rw [laguerre, LZ_eq]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j ≤ 2 * m := by simpa [Nat.lt_succ_iff] using hj
    rw [h1 j hj, Nat.add_sub_assoc hj, h1 (2 * m - j) (by omega)]
  rw [h2]
  have : ((LZ m (dZ (fun i => ((vs.getD i 0 : ℕ) : ℤ)) k) (2 * m + 1) : ℤ) : ℚ) < 0 := by
    exact_mod_cast hn
  linarith

/-! ### The six failing entries of the tables -/
