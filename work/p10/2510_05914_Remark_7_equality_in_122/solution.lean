import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

namespace Swarm

/-- The probability that the tree at `(j, k)` is burnt (`true`), given the status `l` of the tree at
`(j - 1, k)` and the status `d` of the tree at `(j, k - 1)`: formula (4) of the paper. -/
def burnProb (α β γ : ℝ) (l d : Bool) : ℝ :=
  match l, d with
  | false, false => 0
  | true, false => α
  | false, true => β
  | true, true => γ

/-- The probability that the tree at `(j, k)` has status `e`, given the statuses `l`, `d` of its two
neighbours `(j - 1, k)` and `(j, k - 1)`. -/
def statusProb (α β γ : ℝ) (l d e : Bool) : ℝ :=
  if e then burnProb α β γ l d else 1 - burnProb α β γ l d

/-- The σ-algebra `F_n = σ(X(j, k), j, k ≥ 0, j + k ≤ n)`: formula (3) of the paper. -/
@[reducible] def pastSigma {Ω : Type*} (X : ℤ → ℤ → Ω → Bool) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (j : ℕ) (k : ℕ) (_ : j + k ≤ n), MeasurableSpace.comap (X j k) ⊤

/-- The random field `X(j, k)` of the forest fire model with parameters `α, β, γ` on the probability
space `(Ω, P)`; `X j k ω = true` means that the tree at `(j, k)` is burnt. The field starts with
`X(0, 0) = 1`, vanishes for `j < 0` or `k < 0` (formula (2)), and the statuses
`X^{n+1}_j = X(j, n + 1 - j)`, `0 ≤ j ≤ n + 1`, are conditionally independent given `F_n`, with the
conditional laws of formula (4) (formula (6)). -/
structure IsForestFire {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α β γ : ℝ)
    (X : ℤ → ℤ → Ω → Bool) : Prop where
  measurable : ∀ j k, Measurable (X j k)
  origin : ∀ ω, X 0 0 ω = true
  boundary : ∀ j k, j < 0 ∨ k < 0 → ∀ ω, X j k ω = false
  condLaw : ∀ (n : ℕ) (e : ℕ → Bool),
    P[Set.indicator {ω | ∀ j ∈ Finset.range (n + 2), X j (n + 1 - j) ω = e j} (fun _ => (1 : ℝ))
        | pastSigma X n]
      =ᵐ[P] fun ω => ∏ j ∈ Finset.range (n + 2),
        statusProb α β γ (X ((j : ℤ) - 1) (n + 1 - j) ω) (X j (n - j) ω) (e j)

/-- `Y_n = X(0, n) + X(1, n - 1) + ... + X(n, 0)`, the number of burnt trees on the `n`-th
antidiagonal. -/
def burntCount {Ω : Type*} (X : ℤ → ℤ → Ω → Bool) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), if X j (n - j) ω = true then 1 else 0

/-- Remark 7 of V. G. Papanicolaou, "A Probabilistic Model for Forest Fires" (arXiv:2510.05914):
inequality (122) is an equality whenever `α + β > 1` and `γ = 1`, that is, for the forest fire model
with `0 < α, β ≤ 1`, `α + β > 1` and `γ = 1`, one has
`lim P(Y_n = 0) = (1 - α) (1 - β) / (α β)`. -/
def Statement : Prop :=
  ∀ (α β : ℝ), 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 1 < α + β →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℤ → ℤ → Ω → Bool), IsForestFire P α β 1 X →
      Tendsto (fun n : ℕ => P.real {ω | burntCount X n ω = 0}) atTop
        (𝓝 ((1 - α) * (1 - β) / (α * β)))

/-- Extension by `false` of a finite level to all integers. -/
def ext {n : ℕ} (v : Fin n → Bool) (j : ℤ) : Bool :=
  if h : 0 ≤ j ∧ j < n then v ⟨j.toNat, by omega⟩ else false

/-- One-step transition weights between levels. -/
noncomputable def ker (α β : ℝ) {n : ℕ} (v : Fin (n + 1) → Bool) (e : Fin (n + 2) → Bool) : ℝ :=
  ∏ j : Fin (n + 2), statusProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ)) (e j)

/-- The number of `true` entries. -/
def cnt {n : ℕ} (v : Fin n → Bool) : ℕ := ∑ j, if v j = true then 1 else 0

/-- The entries equal to `true` form an interval. -/
def IsInt {n : ℕ} (v : Fin n → Bool) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧ ∀ j : Fin n, v j = true ↔ a ≤ (j : ℕ) ∧ (j : ℕ) < b

lemma ext_iff {n : ℕ} {v : Fin n → Bool} {a b : ℕ} (hb : b ≤ n)
    (h : ∀ j : Fin n, v j = true ↔ a ≤ (j : ℕ) ∧ (j : ℕ) < b) (j : ℤ) :
    ext v j = true ↔ (a : ℤ) ≤ j ∧ j < b := by
  unfold ext
  split_ifs with hj
  · rw [h]; simp only []; omega
  · simp only [false_iff]; omega

lemma ext_fin {n : ℕ} (v : Fin n → Bool) (j : Fin n) : ext v ((j : ℕ) : ℤ) = v j := by
  have := j.2
  unfold ext
  rw [dite_eq_left (by omega)]
  simp

lemma cnt_int {n : ℕ} {v : Fin n → Bool} {a b : ℕ} (hb : b ≤ n)
    (h : ∀ j : Fin n, v j = true ↔ a ≤ (j : ℕ) ∧ (j : ℕ) < b) : cnt v = b - a := by
  unfold cnt
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => if a ≤ j ∧ j < b then 1 else 0) n,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← Nat.card_Ico]
  congr 1
  ext j; simp; omega

lemma ker_nonneg {α β : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (h2 : 0 < β) (h3 : β ≤ 1) {n : ℕ}
    (v : Fin (n + 1) → Bool) (e : Fin (n + 2) → Bool) : 0 ≤ ker α β v e := by
  unfold ker
  refine Finset.prod_nonneg fun j _ => ?_
  cases ext v ((j : ℕ) - 1 : ℤ) <;> cases ext v (j : ℕ) <;> cases e j <;>
    simp [statusProb, burnProb] <;> linarith

/-- A transition of positive weight keeps the interval shape. -/
lemma ker_int {α β : ℝ} {n : ℕ} {v : Fin (n + 1) → Bool} {e : Fin (n + 2) → Bool}
    (hv : IsInt v) (hk : ker α β v e ≠ 0) : IsInt e := by
  obtain ⟨a, b, hab, hb, h⟩ := hv
  have hE := ext_iff hb h
  have hj : ∀ j : Fin (n + 2),
      statusProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ)) (e j) ≠ 0 := by
    intro j hj
    exact hk (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have h00 : ∀ j : Fin (n + 2), ((j : ℕ) < a ∨ b < (j : ℕ) ∨ a = b) → e j = false := by
    intro j hc
    have h1 : ext v ((j : ℕ) - 1 : ℤ) = false := by
      rw [← Bool.not_eq_true, hE]; omega
    have h2 : ext v ((j : ℕ) : ℤ) = false := by
      rw [← Bool.not_eq_true, hE]; omega
    have := hj j
    rw [h1, h2] at this
    cases he : e j
    · rfl
    · simp [he, statusProb, burnProb] at this
  have h11 : ∀ j : Fin (n + 2), a < (j : ℕ) → (j : ℕ) < b → e j = true := by
    intro j hc hc'
    have h1 : ext v ((j : ℕ) - 1 : ℤ) = true := by rw [hE]; omega
    have h2 : ext v ((j : ℕ) : ℤ) = true := by rw [hE]; omega
    have := hj j
    rw [h1, h2] at this
    cases he : e j
    · simp [he, statusProb, burnProb] at this
    · rfl
  rcases hab.eq_or_lt with hab' | hab'
  · refine ⟨0, 0, le_rfl, by omega, fun j => ?_⟩
    rw [h00 j (by omega)]; simp
  · refine ⟨if e ⟨a, by omega⟩ = true then a else a + 1,
      if e ⟨b, by omega⟩ = true then b + 1 else b, by split_ifs <;> omega,
      by split_ifs <;> omega, fun j => ?_⟩
    rcases lt_trichotomy (j : ℕ) a with hja | hja | hja
    · rw [h00 j (by omega)]; split_ifs <;> simp <;> omega
    · rw [show e j = e ⟨a, by omega⟩ from congrArg e (Fin.ext hja), hja]
      split_ifs with ha hb <;> simp [*]
    · rcases lt_trichotomy (j : ℕ) b with hjb | hjb | hjb
      · rw [h11 j hja hjb]; split_ifs <;> simp <;> omega
      · rw [show e j = e ⟨b, by omega⟩ from congrArg e (Fin.ext hjb), hjb]
        split_ifs with ha hb <;> simp [*]
      · rw [h00 j (by omega)]; split_ifs <;> simp <;> omega

/-- The generating function of one step is a product over sites. -/
lemma ker_gen (α β t : ℝ) {n : ℕ} (v : Fin (n + 1) → Bool) :
    ∑ e, ker α β v e * t ^ cnt e =
      ∏ j : Fin (n + 2), (1 - burnProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ))
        + burnProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ)) * t) := by
  have : ∀ j : Fin (n + 2), (1 - burnProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ))
        + burnProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ)) * t)
      = ∑ x : Bool, statusProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ)) x
          * t ^ (if x = true then 1 else 0) := by
    intro j; simp [statusProb]; ring
  simp_rw [this]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

lemma ker_gen_zero (α β t : ℝ) {n : ℕ} {v : Fin (n + 1) → Bool} (hv : IsInt v) (hc : cnt v = 0) :
    ∑ e, ker α β v e * t ^ cnt e = 1 := by
  obtain ⟨a, b, hab, hb, h⟩ := hv
  have hE := ext_iff hb h
  rw [cnt_int hb h] at hc
  rw [ker_gen]
  refine Finset.prod_eq_one fun j _ => ?_
  have h1 : ext v ((j : ℕ) - 1 : ℤ) = false := by
    rw [← Bool.not_eq_true, hE]; omega
  have h2 : ext v ((j : ℕ) : ℤ) = false := by
    rw [← Bool.not_eq_true, hE]; omega
  rw [h1, h2]; simp [burnProb]

lemma ker_gen_pos (α β t : ℝ) {n : ℕ} {v : Fin (n + 1) → Bool} (hv : IsInt v) (hc : cnt v ≠ 0) :
    t * ∑ e, ker α β v e * t ^ cnt e =
      (1 - β + β * t) * (1 - α + α * t) * t ^ cnt v := by
  obtain ⟨a, b, hab, hb, h⟩ := hv
  have hE := ext_iff hb h
  rw [cnt_int hb h] at hc ⊢
  rw [ker_gen]
  have key : ∀ j : Fin (n + 2), (1 - burnProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ))
        + burnProb α β 1 (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ)) * t) =
      (if (j : ℕ) = a then (1 - β + β * t) else 1) * (if (j : ℕ) = b then (1 - α + α * t) else 1)
        * (if a + 1 ≤ (j : ℕ) ∧ (j : ℕ) < b then t else 1) := by
    intro j
    have h1 := hE ((j : ℕ) - 1 : ℤ)
    have h2 := hE ((j : ℕ) : ℤ)
    cases h3 : ext v ((j : ℕ) - 1 : ℤ) <;> cases h4 : ext v ((j : ℕ) : ℤ) <;>
      simp only [h3, h4, Bool.false_eq_true, false_iff, true_iff] at h1 h2 <;>
      simp only [burnProb]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; ring
  simp_rw [key]
  rw [Fin.prod_univ_eq_prod_range (fun j => (if j = a then (1 - β + β * t) else 1)
      * (if j = b then (1 - α + α * t) else 1) * (if a + 1 ≤ j ∧ j < b then t else 1)) (n + 2),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
    ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 (by omega)),
    ← Finset.prod_filter, Finset.prod_const]
  have : (Finset.filter (fun j => a + 1 ≤ j ∧ j < b) (Finset.range (n + 2))).card
      = b - a - 1 := by
    rw [show b - a - 1 = b - (a + 1) by omega, ← Nat.card_Ico]
    congr 1
    ext j; simp; omega
  rw [this]
  obtain ⟨m, hm⟩ : ∃ m, b - a = m + 1 := ⟨b - a - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]; ring

/-- The analytic core: a family of level laws `w n` evolving by `ker` from a single `true`. -/
lemma core {α β : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (h2 : 0 < β) (h3 : β ≤ 1) (h4 : 1 < α + β)
    (w : (n : ℕ) → (Fin (n + 1) → Bool) → ℝ) (hw0 : ∀ v, 0 ≤ w 0 v)
    (hw1 : ∑ v, w 0 v = 1) (hwt : ∀ v, w 0 v ≠ 0 → v 0 = true)
    (hs : ∀ n e, w (n + 1) e = ∑ v, w n v * ker α β v e) :
    Tendsto (fun n => ∑ v, if cnt v = 0 then w n v else 0) atTop
      (𝓝 ((1 - α) * (1 - β) / (α * β))) := by
  have hnn : ∀ n v, 0 ≤ w n v := by
    intro n
    induction n with
    | zero => exact hw0
    | succ n ih =>
      intro v; rw [hs]
      exact Finset.sum_nonneg fun u _ => mul_nonneg (ih u) (ker_nonneg h0 h1 h2 h3 _ _)
  have hint : ∀ n v, w n v ≠ 0 → IsInt v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      refine ⟨0, 1, by omega, by omega, fun j => ?_⟩
      have : j = (0 : Fin (0 + 1)) := Fin.ext (by simp)
      rw [this]
      simp [hwt v hv]
    | succ n ih =>
      intro v hv
      rw [hs] at hv
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
      exact ker_int (ih u (left_ne_zero_of_mul hu)) (right_ne_zero_of_mul hu)
  set p : ℕ → ℝ := fun n => ∑ v, if cnt v = 0 then w n v else 0 with hp
  let H : ℝ → ℕ → ℝ := fun t n => ∑ v, if cnt v = 0 then 0 else w n v * t ^ cnt v
  have hG : ∀ t n, ∑ v, w n v * t ^ cnt v = p n + H t n := by
    intro t n
    simp only [hp, H, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h <;> simp [h]
  -- the recursion of the generating function
  have hrec : ∀ t n, t * (p (n + 1) + H t (n + 1)) =
      t * p n + (1 - β + β * t) * (1 - α + α * t) * H t n := by
    intro t n
    rw [← hG]
    simp only [hs, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hp, H, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : w n v = 0
    · simp [hv]
    · have e1 : ∑ e, t * (w n v * ker α β v e * t ^ cnt e)
          = w n v * (t * ∑ e, ker α β v e * t ^ cnt e) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [e1]
      split_ifs with hc
      · rw [ker_gen_zero α β t (hint n v hv) hc]; ring
      · rw [ker_gen_pos α β t (hint n v hv) hc]; ring
  have hH0 : ∀ t, 0 ≤ t → ∀ n, 0 ≤ H t n := by
    intro t ht n
    refine Finset.sum_nonneg fun v _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hnn n v) (pow_nonneg ht _)
  have hHmono : ∀ s t, 0 ≤ s → s ≤ t → ∀ n, H s n ≤ H t n := by
    intro s t hs0 hst n
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hst _) (hnn n v)
  have hcnt0 : ∀ v : Fin (0 + 1) → Bool, w 0 v ≠ 0 → cnt v = 1 := by
    intro v hv
    unfold cnt
    rw [Fin.sum_univ_succ, hwt v hv]; simp
  have hp0 : p 0 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hc
    · by_contra hv; rw [hcnt0 v hv] at hc; omega
    · rfl
  have hHt0 : ∀ t, H t 0 = t := by
    intro t
    have : H t 0 = ∑ v, w 0 v * t := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : w 0 v = 0
      · simp [hv]
      · rw [hcnt0 v hv]; simp
    rw [this, ← Finset.sum_mul, hw1, one_mul]
  have hab : 0 < α * β := mul_pos h0 h2
  set r : ℝ := (1 - α) * (1 - β) / (α * β) with hr
  have hr' : r * (α * β) = (1 - α) * (1 - β) := div_mul_cancel₀ _ hab.ne'
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) (by linarith)) hab.le
  have hr1 : r < 1 := by rw [hr, div_lt_one hab]; nlinarith
  -- the factor and its position relative to `t`
  have hfac : ∀ t, (1 - β + β * t) * (1 - α + α * t) = t - (1 - t) * (t - r) * (α * β) := by
    intro t
    linear_combination (1 - t) * (-hr')
  have hpmono : ∀ n, p n ≤ p (n + 1) := by
    intro n
    have := hrec 0 n
    -- compare coefficients through the direct formula
    have hd : p (n + 1) = ∑ v, w n v * ∑ e, ker α β v e * (0 : ℝ) ^ cnt e := by
      have e1 : p (n + 1) = ∑ e, w (n + 1) e * (0 : ℝ) ^ cnt e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h <;> simp [h]
      rw [e1]
      simp only [hs, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
    rw [hd]
    refine Finset.sum_le_sum fun v _ => ?_
    have hk : 0 ≤ ∑ e, ker α β v e * (0 : ℝ) ^ cnt e :=
      Finset.sum_nonneg fun e _ => mul_nonneg (ker_nonneg h0 h1 h2 h3 _ _) (by positivity)
    split_ifs with hc
    · by_cases hv : w n v = 0
      · simp [hv]
      · rw [ker_gen_zero α β 0 (hint n v hv) hc, mul_one]
    · exact mul_nonneg (hnn n v) hk
  -- upper bound
  have hup : ∀ t, r < t → t ≤ 1 → ∀ n, p n + H t n ≤ t := by
    intro t hrt ht1 n
    have ht : 0 < t := lt_of_le_of_lt hr0 hrt
    induction n with
    | zero => rw [hp0, hHt0, zero_add]
    | succ n ih =>
      have e := hrec t n
      rw [hfac] at e
      have : 0 ≤ (1 - t) * (t - r) * (α * β) * H t n :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hab.le) (hH0 t ht.le n)
      have : t * (p (n + 1) + H t (n + 1)) ≤ t * (p n + H t n) := by rw [e]; linarith
      exact (le_of_mul_le_mul_left this ht).trans ih
  have hple : ∀ n, p n ≤ r := by
    intro n
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases le_total t 1 with h | h
    · have := hup t ht h n
      have := hH0 t (hr0.trans ht.le) n
      linarith
    · have := hup 1 hr1 le_rfl n
      have := hH0 1 zero_le_one n
      linarith
  -- exponential decay of the surviving part
  obtain ⟨t, hrt, ht1⟩ := exists_between hr1
  have ht : 0 < t := lt_of_le_of_lt hr0 hrt
  set φ : ℝ := (1 - β + β * t) * (1 - α + α * t) / t with hφ
  have hφ0 : 0 ≤ φ := by
    apply div_nonneg _ ht.le
    have := mul_pos h0 ht
    have := mul_pos h2 ht
    exact mul_nonneg (by linarith) (by linarith)
  have hφ1 : φ < 1 := by
    rw [hφ, div_lt_one ht, hfac]
    have : 0 < (1 - t) * (t - r) * (α * β) :=
      mul_pos (mul_pos (by linarith) (by linarith)) hab
    linarith
  have hdec : ∀ n, H t n ≤ φ ^ n * t := by
    intro n
    induction n with
    | zero => rw [hHt0]; simp
    | succ n ih =>
      have e := hrec t n
      have e2 : (1 - β + β * t) * (1 - α + α * t) = t * φ := by rw [hφ]; field_simp
      rw [e2] at e
      have : p (n + 1) + H t (n + 1) = p n + φ * H t n := by
        apply mul_left_cancel₀ ht.ne'; rw [e]; ring
      have := hpmono n
      have := mul_le_mul_of_nonneg_left ih hφ0
      rw [pow_succ]; linarith
  have hlow : ∀ n, r - φ ^ n * t ≤ p n := by
    intro n
    rcases hr0.eq_or_lt with h | h
    · rw [← h]
      have h5 : 0 ≤ p n := by
        rw [← hp0]; exact monotone_nat_of_le_succ hpmono (Nat.zero_le n)
      have : 0 ≤ φ ^ n * t := by positivity
      linarith
    · have hc : ∀ n, p n + H r n = r := by
        intro n
        induction n with
        | zero => rw [hp0, hHt0, zero_add]
        | succ n ih =>
          have e := hrec r n
          rw [hfac, sub_self, mul_zero, zero_mul, sub_zero, ← mul_add, ih] at e
          exact mul_left_cancel₀ h.ne' e
      have := hc n
      have := hHmono r t hr0 hrt.le n
      have := hdec n
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hple
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hφ0 hφ1).mul_const t).const_sub r
  simpa using this

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `n`-th antidiagonal of the field as a finite vector. -/
def lev (X : ℤ → ℤ → Ω → Bool) (n : ℕ) (ω : Ω) : Fin (n + 1) → Bool :=
  fun j => X (j : ℕ) (n - (j : ℕ)) ω

lemma ext_lev {P : Measure Ω} {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool} (hX : IsForestFire P α β γ X)
    (n : ℕ) (ω : Ω) (j : ℤ) : ext (lev X n ω) j = X j (n - j) ω := by
  unfold ext
  split_ifs with h
  · simp only [lev]
    rw [show ((j.toNat : ℕ) : ℤ) = j from Int.toNat_of_nonneg h.1]
  · rw [hX.boundary]; push_cast at h; omega

lemma measurable_lev {P : Measure Ω} {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (n : ℕ) : Measurable (lev X n) :=
  Measurable.of_eval fun _ => hX.measurable _ _

lemma pastSigma_le {P : Measure Ω} {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (n : ℕ) : pastSigma X n ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup_le fun j => iSup_le fun k => iSup_le fun _ => (hX.measurable j k).comap_le

lemma lev_step {P : Measure Ω} [IsProbabilityMeasure P] {α β : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β 1 X) (n : ℕ) (e : Fin (n + 2) → Bool) :
    P.real (lev X (n + 1) ⁻¹' {e}) = ∑ v, P.real (lev X n ⁻¹' {v}) * ker α β v e := by
  have h := hX.condLaw n (fun j => ext e j)
  have hset : {ω | ∀ j ∈ Finset.range (n + 2), X j (n + 1 - j) ω = ext e j}
      = lev X (n + 1) ⁻¹' {e} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, lev]
    constructor
    · intro h j
      have := h j (Finset.mem_range.2 j.2)
      push_cast
      rw [this]; exact ext_fin e j
    · intro h j hj
      have := h ⟨j, Finset.mem_range.1 hj⟩
      push_cast at this
      rw [this]
      have hj' : j < n + 2 := Finset.mem_range.1 hj
      simp only [ext]
      rw [dite_eq_left (by push_cast; omega)]
      simp
  rw [hset] at h
  have hm : MeasurableSet (lev X (n + 1) ⁻¹' {e}) :=
    measurable_lev hX (n + 1) (MeasurableSet.singleton e)
  calc P.real (lev X (n + 1) ⁻¹' {e})
      = ∫ ω, Set.indicator (lev X (n + 1) ⁻¹' {e}) (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_indicator_const _ hm]; simp
    _ = ∫ ω, ker α β (lev X n ω) e ∂P := by
        rw [← integral_condExp (pastSigma_le hX n), integral_congr_ae h]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [ker, ext_lev hX]
        rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => statusProb α β 1
          (X ((j : ℤ) - 1) (n + 1 - j) ω) (X j (n - j) ω) (ext e j)) (n + 2)]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [show (n : ℤ) - ((j : ℕ) - 1) = n + 1 - (j : ℕ) by ring]
        rw [ext_fin]
    _ = ∑ v, P.real (lev X n ⁻¹' {v}) * ker α β v e := by
        have := integral_map (μ := P) (measurable_lev hX n).aemeasurable
          (f := fun v => ker α β v e) (measurable_of_countable _).aestronglyMeasurable
        rw [← this, integral_fintype (Integrable.of_finite)]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_measureReal_apply (measurable_lev hX n) (MeasurableSet.singleton v), smul_eq_mul]

end

/-! ### The model exists

The following shows that the hypothesis `IsForestFire` of `Statement` is satisfiable for all
parameters, so that `Statement` is not vacuous. -/

/-- A concrete construction of the levels of the field from independent uniform variables. -/
noncomputable def fld (α β γ : ℝ) : ℕ → (ℕ × ℤ → unitInterval) → ℤ → Bool
  | 0, _, j => decide (j = 0)
  | n + 1, u, j =>
    decide ((u (n + 1, j) : ℝ) < burnProb α β γ (fld α β γ n u (j - 1)) (fld α β γ n u j))

lemma fld_out (α β γ : ℝ) (n : ℕ) (u : ℕ × ℤ → unitInterval) :
    ∀ j : ℤ, j < 0 ∨ (n : ℤ) < j → fld α β γ n u j = false := by
  induction n with
  | zero => intro j hj; simp only [fld, decide_eq_false_iff_not]; push_cast at hj; omega
  | succ n ih =>
    intro j hj
    push_cast at hj
    have h1 := ih (j - 1) (by omega)
    have h2 := ih j (by omega)
    simp only [fld, h1, h2, burnProb, decide_eq_false_iff_not, not_lt]
    exact (u _).2.1

/-- The field `X(j, k)` of the construction. -/
noncomputable def field (α β γ : ℝ) (j k : ℤ) (u : ℕ × ℤ → unitInterval) : Bool :=
  if 0 ≤ j ∧ 0 ≤ k then fld α β γ (j + k).toNat u j else false

lemma field_eq (α β γ : ℝ) (n : ℕ) (j : ℤ) (u : ℕ × ℤ → unitInterval) :
    field α β γ j (n - j) u = fld α β γ n u j := by
  unfold field
  split_ifs with h
  · congr 1; omega
  · rw [fld_out]; omega

/-- The σ-algebra of the uniform variables with index in `S`. -/
@[reducible] def sig (S : Set (ℕ × ℤ)) : MeasurableSpace (ℕ × ℤ → unitInterval) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun u => u i) inferInstance

lemma sig_eval {S : Set (ℕ × ℤ)} {i : ℕ × ℤ} (hi : i ∈ S) :
    Measurable[sig S] (fun u : ℕ × ℤ → unitInterval => u i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

lemma sig_le (S : Set (ℕ × ℤ)) : sig S ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

lemma meas_dec (p : ℝ) : Measurable (fun x : unitInterval => decide ((x : ℝ) < p)) := by
  refine measurable_to_bool ?_
  have : (fun x : unitInterval => decide ((x : ℝ) < p)) ⁻¹' {true}
      = {x : unitInterval | (x : ℝ) < p} := by ext x; simp
  rw [this]
  exact measurableSet_lt measurable_subtype_coe measurable_const

lemma fld_meas (α β γ : ℝ) (n : ℕ) :
    ∀ j, Measurable[sig {i | i.1 ≤ n}] (fun u => fld α β γ n u j) := by
  induction n with
  | zero => intro j; exact measurable_const
  | succ n ih =>
    intro j
    have hle : sig {i | i.1 ≤ n} ≤ sig {i | i.1 ≤ n + 1} :=
      biSup_mono fun i (hi : i.1 ≤ n) => (Nat.le_succ_of_le hi : i.1 ≤ n + 1)
    have a1 := (ih (j - 1)).mono hle le_rfl
    have a2 := (ih j).mono hle le_rfl
    have a3 : Measurable[sig {i | i.1 ≤ n + 1}]
        (fun u : ℕ × ℤ → unitInterval => u (n + 1, j)) := sig_eval (by simp)
    have a4 : Measurable (fun x : unitInterval × Bool × Bool =>
        decide ((x.1 : ℝ) < burnProb α β γ x.2.1 x.2.2)) := by
      refine measurable_from_prod_countable_left fun y => ?_
      exact meas_dec (burnProb α β γ y.1 y.2)
    exact a4.comp (a3.prodMk (a1.prodMk a2))

lemma vol_status {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : Bool) :
    (volume : Measure unitInterval).real {x | decide ((x : ℝ) < p) = e} =
      if e then p else 1 - p := by
  have h : (volume : Measure unitInterval).real {x | (x : ℝ) < p} = p := by
    have : {x : unitInterval | (x : ℝ) < p} = Set.Iio ⟨p, h0, h1⟩ := by
      ext x; simp [← Subtype.coe_lt_coe]
    rw [this, measureReal_def, unitInterval.volume_Iio]
    simp [h0]
  cases e
  · have h2 : {x : unitInterval | decide ((x : ℝ) < p) = false}
        = {x : unitInterval | (x : ℝ) < p}ᶜ := by ext x; simp
    rw [h2, probReal_compl_eq_one_sub (measurableSet_lt measurable_subtype_coe measurable_const), h]
    simp
  · simpa using h

/-- The forest fire model exists for all parameters `0 ≤ α, β, γ ≤ 1`. -/
theorem exists_isForestFire {α β γ : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℤ → ℤ → Ω → Bool), IsForestFire P α β γ X := by
  let P : Measure (ℕ × ℤ → unitInterval) := Measure.infinitePi fun _ => volume
  have hb0 : ∀ l d, 0 ≤ burnProb α β γ l d := by
    intro l d; cases l <;> cases d <;> simp [burnProb, *]
  have hb1 : ∀ l d, burnProb α β γ l d ≤ 1 := by
    intro l d; cases l <;> cases d <;> simp [burnProb, *]
  have hmeas : ∀ (n : ℕ) (j k : ℤ), (j + k).toNat ≤ n →
      Measurable[sig {i | i.1 ≤ n}] (field α β γ j k) := by
    intro n j k h
    unfold field
    split_ifs
    · refine (fld_meas α β γ _ j).mono ?_ le_rfl
      exact biSup_mono fun i (hi : i.1 ≤ _) => (hi.trans h : i.1 ≤ n)
    · exact measurable_const
  refine ⟨_, inferInstance, P, inferInstance, field α β γ, ?_, ?_, ?_, ?_⟩
  · exact fun j k => (hmeas _ j k le_rfl).mono (sig_le _) le_rfl
  · intro u; simp [field, fld]
  · intro j k h u; unfold field; rw [ite_eq_right (by omega)]
  intro n e
  set F := pastSigma (field α β γ) n with hF
  have hFle : F ≤ sig {i | i.1 ≤ n} :=
    iSup_le fun j => iSup_le fun k => iSup_le fun h => (hmeas n j k (by omega)).comap_le
  have hFm : F ≤ MeasurableSpace.pi := hFle.trans (sig_le _)
  -- the finite vector of level `n`
  let V : (ℕ × ℤ → unitInterval) → Fin (n + 1) → Bool := fun u j => field α β γ (j : ℕ) (n - (j : ℕ)) u
  have hV : Measurable[F] V := by
    refine Measurable.of_eval fun j => ?_
    have : ((n : ℤ) - ((j : ℕ) : ℤ)) = ((n - (j : ℕ) : ℕ) : ℤ) := by have := j.2; omega
    simp only [V, this]
    refine Measurable.of_comap_le ?_
    exact le_iSup_of_le (j : ℕ) (le_iSup_of_le (n - (j : ℕ)) (le_iSup_of_le (by omega) le_rfl))
  have hVext : ∀ u (j : ℤ), fld α β γ n u j = ext (V u) j := by
    intro u j
    unfold ext
    split_ifs with h
    · simp only [V, field_eq]
      rw [show ((j.toNat : ℕ) : ℤ) = j from Int.toNat_of_nonneg h.1]
    · rw [fld_out]; push_cast at h; omega
  let B : (Fin (n + 1) → Bool) → ℕ → Set unitInterval := fun v j =>
    {x | decide ((x : ℝ) < burnProb α β γ (ext v ((j : ℤ) - 1)) (ext v j)) = e j}
  have hBm : ∀ v j, MeasurableSet (B v j) := fun v j =>
    (meas_dec _) (MeasurableSet.singleton (e j))
  let C : (Fin (n + 1) → Bool) → Set (ℕ × ℤ → unitInterval) := fun v =>
    {u | ∀ j ∈ Finset.range (n + 2), u (n + 1, (j : ℤ)) ∈ B v j}
  have hCm : ∀ v, MeasurableSet[sig {i | i.1 = n + 1}] (C v) := by
    intro v
    have : C v = ⋂ j ∈ Finset.range (n + 2), (fun u => u (n + 1, (j : ℤ))) ⁻¹' B v j := by
      ext u; simp [C]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ => sig_eval (by simp) (hBm v j)
  have hCP : ∀ v, P.real (C v) = ∏ j ∈ Finset.range (n + 2),
      statusProb α β γ (ext v ((j : ℤ) - 1)) (ext v j) (e j) := by
    intro v
    let g : ℕ ↪ ℕ × ℤ := ⟨fun j => (n + 1, (j : ℤ)), fun a b h => by simpa using h⟩
    have hg : ∀ j, g j = (n + 1, (j : ℤ)) := fun _ => rfl
    have : C v = Set.pi ((Finset.range (n + 2)).map g) (fun i => B v i.2.toNat) := by
      ext u; simp [C, Set.mem_pi, hg]
    rw [this, measureReal_def, Measure.infinitePi_pi _ (fun i _ => hBm v _), Finset.prod_map,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := vol_status (hb0 (ext v ((j : ℤ) - 1)) (ext v j)) (hb1 _ _) (e j)
    simpa [hg, B, statusProb, measureReal_def] using this
  have hindep : Indep (sig {i | i.1 = n + 1}) F P := by
    have h1 : iIndepFun (fun (i : ℕ × ℤ) (u : ℕ × ℤ → unitInterval) => u i) P :=
      iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
    have h2 := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) h1
      (S := {i | i.1 = n + 1}) (T := {i | i.1 ≤ n}) (by
        rw [Set.disjoint_left]; intro i hi hi'; simp at hi hi'; omega)
    exact indep_of_indep_of_le_right h2 hFle
  have hdecomp : Set.indicator {u | ∀ j ∈ Finset.range (n + 2),
      field α β γ j (n + 1 - j) u = e j} (fun _ => (1 : ℝ))
      = ∑ v, (V ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) * (C v).indicator (fun _ => (1 : ℝ)) := by
    funext u
    rw [Finset.sum_apply, Finset.sum_eq_single (V u)]
    · have : u ∈ {u | ∀ j ∈ Finset.range (n + 2), field α β γ j (n + 1 - j) u = e j}
          ↔ u ∈ C (V u) := by
        simp only [C, B, Set.mem_ofPred_eq]
        refine forall₂_congr fun j _ => ?_
        have := field_eq α β γ (n + 1) j u
        push_cast at this
        rw [this, fld, hVext, hVext]
      by_cases h : u ∈ C (V u)
      · rw [Set.indicator_of_mem (this.2 h)]; simp [h]
      · rw [Set.indicator_of_notMem (fun h' => h (this.1 h'))]; simp [h]
    · intro v _ hv
      simp [Set.indicator, Ne.symm hv]
    · simp
  rw [hdecomp]
  have hint1 : ∀ v, Integrable ((C v).indicator (fun _ => (1 : ℝ))) P := fun v =>
    (integrable_const 1).indicator (sig_le _ _ (hCm v))
  have hVs : ∀ v, MeasurableSet[F] (V ⁻¹' {v}) := fun v => hV (MeasurableSet.singleton v)
  have hint2 : ∀ v, Integrable ((V ⁻¹' {v}).indicator (fun _ => (1 : ℝ))
      * (C v).indicator (fun _ => (1 : ℝ))) P := by
    intro v
    have : (V ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) * (C v).indicator (fun _ => (1 : ℝ))
        = (V ⁻¹' {v} ∩ C v).indicator (fun _ => (1 : ℝ)) := by
      funext u
      by_cases h1 : u ∈ V ⁻¹' {v} <;> by_cases h2 : u ∈ C v <;> simp [Set.indicator, h1, h2]
    rw [this]
    exact (integrable_const 1).indicator ((hFm _ (hVs v)).inter (sig_le _ _ (hCm v)))
  refine (condExp_finsetSum (fun v _ => hint2 v) F).trans ?_
  have hterm : ∀ v, P[(V ⁻¹' {v}).indicator (fun _ => (1 : ℝ))
      * (C v).indicator (fun _ => (1 : ℝ)) | F]
      =ᵐ[P] fun u => (V ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) u * P.real (C v) := by
    intro v
    refine (condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_const.indicator (hVs v)) (hint2 v) (hint1 v)).trans ?_
    have := condExp_indep_eq (μ := P) (sig_le _) hFm
      (stronglyMeasurable_const.indicator (hCm v) :
        StronglyMeasurable[sig {i | i.1 = n + 1}] ((C v).indicator (fun _ => (1 : ℝ)))) hindep
    filter_upwards [this] with u hu
    rw [Pi.mul_apply, hu, integral_indicator_const _ (sig_le _ _ (hCm v))]
    simp
  filter_upwards [ae_all_iff.2 hterm] with u hu
  rw [Finset.sum_apply]
  simp only [hu]
  rw [Finset.sum_eq_single (V u)]
  · rw [hCP]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hVext, ← hVext, ← field_eq, ← field_eq]
    rw [show (n : ℤ) - ((j : ℤ) - 1) = n + 1 - j by ring]
  · intro v _ hv
    simp [Set.indicator, Ne.symm hv]
  · simp

theorem solution : Statement := by
  intro α β h0 h1 h2 h3 h4 Ω _ P _ X hX
  have hsum : ∀ n (q : (Fin (n + 1) → Bool) → Prop) [DecidablePred q],
      P.real {ω | q (lev X n ω)} = ∑ v, if q v then P.real (lev X n ⁻¹' {v}) else 0 := by
    intro n q _
    rw [← Finset.sum_filter, sum_measureReal_preimage_singleton _
      (fun v _ => measurable_lev hX n (MeasurableSet.singleton v))]
    congr 1
    ext ω; simp
  have := core h0 h1 h2 h3 h4 (fun n v => P.real (lev X n ⁻¹' {v})) (fun v => measureReal_nonneg)
    (by simpa using (hsum 0 (fun _ => True)).symm) (by
      intro v hv
      by_contra hc
      apply hv
      have : lev X 0 ⁻¹' {v} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro rfl
        exact hc (by simpa [lev] using hX.origin ω)
      simp [this]) (fun n e => lev_step hX n e)
  refine this.congr fun n => ?_
  rw [← hsum n (fun v => cnt v = 0)]
  congr 1
  ext ω
  have hc : cnt (lev X n ω) = burntCount X n ω :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => if X j (n - j) ω = true then 1 else 0) (n + 1)
  simp only [Set.mem_ofPred_eq, hc]

end Swarm
