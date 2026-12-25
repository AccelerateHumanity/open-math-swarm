import Mathlib

namespace Swarm

open scoped Matrix.Norms.L2Operator
open Matrix

/-- A discrete growth rate (Definition 2.1): a non-decreasing map `μ : ℤ → (0, ∞)` with
`μ 0 = 1`, `μ n → ∞` as `n → ∞` and `μ n → 0` as `n → -∞`. -/
structure IsGrowthRate (μ : ℤ → ℝ) : Prop where
  pos : ∀ n, 0 < μ n
  mono : Monotone μ
  zero : μ 0 = 1
  atTop : Filter.Tendsto μ Filter.atTop Filter.atTop
  atBot : Filter.Tendsto μ Filter.atBot (nhds 0)

/-- `m` steps of the system `x (n + 1) = A n * x n` started at time `n`:
the product `A (n + m - 1) * ... * A (n + 1) * A n`. -/
def steps {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (n : ℤ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | m + 1 => A (n + m) * steps A n m

/-- The evolution operator `Φ(k, n)` of `x (n + 1) = A n * x n` for `k ≥ n`:
`A (k - 1) * ... * A n` if `k > n` and the identity if `k = n`. It is only used for `k ≥ n`. -/
def Phi {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (k n : ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  steps A n (k - n).toNat

/-- `P` is an invariant projector for `x (n + 1) = A n * x n`: every `P n` is idempotent,
`A n * P n = P (n + 1) * A n`, and `A n` restricts to an isomorphism (a bijection, as it is linear)
from `ker P n` onto `ker P (n + 1)`. The matrices `A n` may be singular. -/
structure IsInvariantProjector {d : ℕ} (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  idem : ∀ n, P n * P n = P n
  comm : ∀ n, A n * P n = P (n + 1) * A n
  bij : ∀ n, Set.BijOn (fun x => A n *ᵥ x) {x | P n *ᵥ x = 0} {x | P (n + 1) *ᵥ x = 0}

/-- For an invariant projector and `k ≤ n`, `Φ(n, k)` is a bijection from `ker P k` onto
`ker P n`. -/
theorem steps_bijOn {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : IsInvariantProjector A P)
    (k : ℤ) (m : ℕ) :
    Set.BijOn (fun x => steps A k m *ᵥ x) {x | P k *ᵥ x = 0} {x | P (k + m) *ᵥ x = 0} := by
  induction m with
  | zero =>
    have h0 : (fun x => steps A k 0 *ᵥ x) = id := by ext x; simp [steps]
    rw [h0]
    simpa using Set.bijOn_id {x | P k *ᵥ x = 0}
  | succ m ih =>
    have := (h.bij (k + m)).comp ih
    have e : k + ((m + 1 : ℕ) : ℤ) = k + m + 1 := by push_cast; ring
    rw [e]
    simpa [steps, Function.comp_def, Matrix.mulVec_mulVec] using this

/-- For `k ≤ n` there is exactly one matrix `B` with range in `ker P k` and
`Φ(n, k) * B = Id - P n`: it is the inverse of `Φ(n, k) : ker P k → ker P n` applied after
the projection `Id - P n` onto `ker P n`. -/
theorem existsUnique_back {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (h : IsInvariantProjector A P) {k n : ℤ} (hkn : k ≤ n) :
    ∃! B : Matrix (Fin d) (Fin d) ℝ, P k * B = 0 ∧ Phi A n k * B = 1 - P n := by
  have hb := steps_bijOn h k (n - k).toNat
  have e : k + ((n - k).toNat : ℤ) = n := by omega
  rw [e] at hb
  have hmem : ∀ j, P n *ᵥ (1 - P n).col j = 0 := by
    intro j
    have : P n * (1 - P n) = 0 := by rw [mul_sub, mul_one, h.idem, sub_self]
    ext i
    have := congrFun (congrFun this i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  choose f hf1 hf2 using fun j => hb.surjOn (hmem j)
  refine ⟨Matrix.of fun i j => f j i, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    exact congrFun (hf1 j) i
  · ext i j
    exact congrFun (hf2 j) i
  · rintro C ⟨h1, h2⟩
    ext i j
    have hC : (fun i => C i j) ∈ {x | P k *ᵥ x = 0} := by
      ext i; exact congrFun (congrFun h1 i) j
    have : (fun i => C i j) = f j := by
      apply hb.injOn hC (hf1 j)
      refine Eq.trans ?_ (hf2 j).symm
      ext i; exact congrFun (congrFun h2 i) j
    exact congrFun this i

/-- The operator `Φ(k, n) (Id - P n)` for `k ≤ n`, where `Φ(k, n) : ker P n → ker P k` is the
inverse of the restriction of `Φ(n, k)` to `ker P k`: the unique matrix `B` with range in
`ker P k` and `Φ(n, k) * B = Id - P n`. -/
noncomputable def backPhi {d : ℕ} {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (h : IsInvariantProjector A P) {k n : ℤ} (hkn : k ≤ n) : Matrix (Fin d) (Fin d) ℝ :=
  (existsUnique_back h hkn).choose

/-- The system `x (n + 1) = A n * x n` admits a slow nonuniform `μ`-dichotomy (Definition 2.2)
with invariant projector `P`: there are `K ≥ 1`, `α < 0`, `β > 0`, `θ, ν ≥ 0` with
`‖Φ(k,n) P(n)‖ ≤ K (μ(k)/μ(n))^α μ(n)^(sgn(n) θ)` for `k ≥ n` and
`‖Φ(k,n) (Id - P(n))‖ ≤ K (μ(k)/μ(n))^β μ(n)^(sgn(n) ν)` for `k ≤ n`.
The norm is the Euclidean operator norm (all matrix norms are equivalent, which only
affects `K`). -/
def HasSlowDichotomy {d : ℕ} (μ : ℤ → ℝ) (A P : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ h : IsInvariantProjector A P, ∃ K α β θ ν : ℝ, 1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧
    (∀ k n : ℤ, n ≤ k →
      ‖Phi A k n * P n‖ ≤ K * (μ k / μ n) ^ α * μ n ^ ((n.sign : ℝ) * θ)) ∧
    (∀ (k n : ℤ) (hkn : k ≤ n),
      ‖backPhi h hkn‖ ≤ K * (μ k / μ n) ^ β * μ n ^ ((n.sign : ℝ) * ν))

/-- Conjecture 2.16 of Castañeda, Gallegos and Jara, "Discrete μ-dichotomy spectrum: beyond
uniformity and new insights" (arXiv:2501.04676): if `P` and `P'` are both invariant projectors
with which the system `x (n + 1) = A n * x n` on `ℝ^d` has a slow nonuniform `μ`-dichotomy,
then `P n` and `P' n` commute for every `n ∈ ℤ`; moreover, either for every `n ∈ ℕ` there is
`ξ ≠ 0` with `P n ξ = ξ` and `P' n ξ = 0`, or `P n = P' n` for every `n ∈ ℕ`. -/
def Statement : Prop :=
  ∀ (d : ℕ) (μ : ℤ → ℝ) (A P P' : ℤ → Matrix (Fin d) (Fin d) ℝ),
    1 ≤ d → IsGrowthRate μ → HasSlowDichotomy μ A P → HasSlowDichotomy μ A P' →
      (∀ n : ℤ, P n * P' n = P' n * P n) ∧
      ((∀ n : ℕ, ∃ ξ : Fin d → ℝ, ξ ≠ 0 ∧ P n *ᵥ ξ = ξ ∧ P' n *ᵥ ξ = 0) ∨
        (∀ n : ℕ, P n = P' n))

/-- The exponential growth rate. -/
noncomputable def expRate (n : ℤ) : ℝ := Real.exp n

theorem expRate_growth : IsGrowthRate expRate where
  pos n := Real.exp_pos _
  mono a b h := Real.exp_le_exp.2 (by exact_mod_cast h)
  zero := by simp [expRate]
  atTop := Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop
  atBot := Real.tendsto_exp_atBot.comp (Int.cast_strictMono.monotone.tendsto_atBot_atBot fun b =>
    ⟨⌊b⌋, Int.floor_le b⟩)

/-- The scalar system of Example 2.12 times the identity: `A n = e` for `n < 0` and
`A n = e⁻¹` for `n ≥ 0`, so that `exp (-|n|)` is a solution. -/
noncomputable def bump (d : ℕ) (n : ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  (if n < 0 then Real.exp 1 else Real.exp (-1)) • 1

theorem bump_eq (d : ℕ) (n : ℤ) :
    bump d n = Real.exp (|(n : ℝ)| - |((n + 1 : ℤ) : ℝ)|) • 1 := by
  unfold bump
  congr 1
  split_ifs with h
  · have h1 : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast h
    push_cast
    rw [abs_of_nonpos h1, abs_of_nonpos (by linarith)]
    congr 1; ring
  · have h1 : (0 : ℝ) ≤ n := by exact_mod_cast not_lt.1 h
    push_cast
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    congr 1; ring

theorem steps_bump (d : ℕ) (n : ℤ) (m : ℕ) :
    steps (bump d) n m = Real.exp (|(n : ℝ)| - |((n + m : ℤ) : ℝ)|) • 1 := by
  induction m with
  | zero => simp [steps]
  | succ m ih =>
    rw [steps, ih, bump_eq, smul_mul_smul_comm, ← Real.exp_add, mul_one]
    congr 2
    push_cast
    ring_nf

theorem Phi_bump (d : ℕ) {k n : ℤ} (h : n ≤ k) :
    Phi (bump d) k n = Real.exp (|(n : ℝ)| - |(k : ℝ)|) • 1 := by
  rw [Phi, steps_bump]
  have e : n + ((k - n).toNat : ℤ) = k := by omega
  rw [e]

theorem bump_invariant {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q * Q = Q) :
    IsInvariantProjector (bump d) (fun _ => Q) where
  idem _ := hQ
  comm n := by simp [bump]
  bij n := by
    rw [bump_eq]
    set c := Real.exp (|(n : ℝ)| - |((n + 1 : ℤ) : ℝ)|) with hc
    have c0 : c ≠ 0 := (Real.exp_pos _).ne'
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      simp [Matrix.smul_mulVec, Matrix.mulVec_smul, hx]
    · intro x _ y _ hxy
      simpa [Matrix.smul_mulVec, c0] using hxy
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      refine ⟨c⁻¹ • x, ?_, ?_⟩
      · simp [Matrix.mulVec_smul, hx]
      · simp [Matrix.smul_mulVec, smul_smul, c0]

theorem rate_sign (n : ℤ) : expRate n ^ ((n.sign : ℝ) * 2) = Real.exp (2 * |(n : ℝ)|) := by
  rw [expRate, ← Real.exp_mul]
  congr 1
  have : ((n.sign * n : ℤ) : ℝ) = ((|n| : ℤ) : ℝ) := by rw [Int.sign_mul_self_eq_abs]
  push_cast at this
  linear_combination 2 * this

/-- Every constant idempotent gives a slow nonuniform exponential dichotomy of `bump`. -/
theorem bump_dichotomy {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q * Q = Q) :
    HasSlowDichotomy expRate (bump d) (fun _ => Q) := by
  have h1 := norm_nonneg Q
  have h2 := norm_nonneg (1 - Q)
  refine ⟨bump_invariant hQ, 1 + ‖Q‖ + ‖1 - Q‖, -1, 1, 2, 2, by linarith, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro k n hkn
    rw [Phi_bump d hkn, smul_mul_assoc, one_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), rate_sign, expRate, expRate, ← Real.exp_sub, ← Real.exp_mul,
      mul_assoc, ← Real.exp_add, mul_comm]
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
    linarith [le_abs_self (k : ℝ), neg_abs_le (n : ℝ)]
  · intro k n hkn
    have hB : backPhi (bump_invariant hQ) hkn
        = Real.exp (|(n : ℝ)| - |(k : ℝ)|) • (1 - Q) := by
      refine (existsUnique_back (bump_invariant hQ) hkn).unique
        (existsUnique_back (bump_invariant hQ) hkn).choose_spec.1 ⟨?_, ?_⟩
      · simp [mul_sub, hQ]
      · rw [Phi_bump d hkn, smul_mul_smul_comm, ← Real.exp_add, one_mul]
        simp
    rw [hB, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), rate_sign, expRate, expRate, ← Real.exp_sub, ← Real.exp_mul,
      mul_assoc, ← Real.exp_add, mul_comm]
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
    linarith [le_abs_self (n : ℝ), neg_abs_le (k : ℝ)]

/-- The projector of `ℝ²` onto `span (1, 0)` along `span (0, 1)`. -/
def Q₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The projector of `ℝ²` onto `span (1, 1)` along `span (0, 1)`. -/
def Q₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]

theorem Q₁_idem : Q₁ * Q₁ = Q₁ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁, Matrix.mul_apply, Fin.sum_univ_two]
theorem Q₂_idem : Q₂ * Q₂ = Q₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first claim of the conjecture (commutation) is false. -/
theorem not_commute : Q₁ * Q₂ ≠ Q₂ * Q₁ := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [Q₁, Q₂] at this

/-- For the same pair neither alternative (i), in either order of the two projectors,
nor alternative (ii) holds. -/
theorem no_alternative :
    (¬ ∃ ξ : Fin 2 → ℝ, ξ ≠ 0 ∧ Q₁ *ᵥ ξ = ξ ∧ Q₂ *ᵥ ξ = 0) ∧
    (¬ ∃ ξ : Fin 2 → ℝ, ξ ≠ 0 ∧ Q₂ *ᵥ ξ = ξ ∧ Q₁ *ᵥ ξ = 0) ∧ Q₁ ≠ Q₂ := by
  refine ⟨?_, ?_, fun h => not_commute (by rw [h])⟩
  · rintro ⟨ξ, h0, h1, h2⟩
    apply h0
    have a := congrFun h1 1
    have b := congrFun h2 0
    simp [Q₁, Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b
    ext i; fin_cases i <;> simp [a, b]
  · rintro ⟨ξ, h0, h1, h2⟩
    apply h0
    have a := congrFun h1 1
    have b := congrFun h2 0
    simp [Q₁, Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b
    ext i; fin_cases i <;> simp [← a, b]

theorem solution : ¬ Statement := by
  intro H
  exact not_commute ((H 2 expRate (bump 2) (fun _ => Q₁) (fun _ => Q₂) (by norm_num)
    expRate_growth (bump_dichotomy Q₁_idem) (bump_dichotomy Q₂_idem)).1 0)

end Swarm
