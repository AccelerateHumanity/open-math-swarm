import Mathlib

namespace Swarm

open MeasureTheory ENNReal

/-- The measure `P = ∑_{j=1}^{k-1} p_j δ_j + ∑_{j=k}^∞ 2^{-j} δ_j` on `ℝ` of Definition 1.2 of the
paper (the second sum is indexed by `j = k + i`, `i = 0, 1, 2, …`). -/
noncomputable def P (k : ℕ) (p : ℕ → ℝ) : Measure ℝ :=
  (∑ j ∈ Finset.Icc 1 (k - 1), ENNReal.ofReal (p j) • Measure.dirac (j : ℝ)) +
    Measure.sum (fun i : ℕ =>
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + i)) • Measure.dirac ((k + i : ℕ) : ℝ))

/-- `(p_1, …, p_{k-1})` is a permutation of `{1/2, 1/2^2, …, 1/2^{k-1}}`: the map `j ↦ p_j` is a
bijection from `{1, …, k-1}` onto that set. -/
def IsPermutationOfPowers (k : ℕ) (p : ℕ → ℝ) : Prop :=
  Set.BijOn p (Set.Icc 1 (k - 1)) ((fun i : ℕ => (1 / 2 : ℝ) ^ i) '' Set.Icc 1 (k - 1))

/-- The distortion error `V(μ; A) = ∫ min_{a ∈ A} (x - a)^2 dμ(x)` of a finite set `A`, as an
extended nonnegative number. -/
noncomputable def distortion (μ : Measure ℝ) (A : Finset ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ⨅ a ∈ A, ENNReal.ofReal ((x - a) ^ 2) ∂μ

/-- `A` is an optimal set of `n`-means for `μ`: it has at least one and at most `n` points, and its
distortion error is minimal among all such sets. -/
def IsOptimalSet (μ : Measure ℝ) (n : ℕ) (A : Finset ℝ) : Prop :=
  (1 ≤ A.card ∧ A.card ≤ n) ∧
    ∀ B : Finset ℝ, 1 ≤ B.card → B.card ≤ n → distortion μ A ≤ distortion μ B

/-- Conjecture 1.5 of J. Gomez, H. Martinez, M. Roychowdhury, A. Salazar, D. Vallez,
"Quantization for a set of discrete distributions on the set of natural numbers"
(arXiv:2305.02372). Let `k ≥ 2`, let `(p_1, …, p_{k-1})` be a permutation of
`{1/2, …, 1/2^{k-1}}` and `P = ∑_{j<k} p_j δ_j + ∑_{j≥k} 2^{-j} δ_j`. If `n ≥ k + 2` and
`{a_1 < a_2 < ⋯ < a_n}` is an optimal set of `n`-means for `P`, then
`a_1 = 1, a_2 = 2, …, a_{n-3} = n - 3`. (Here `a_i` is `a i` with `i : Fin n` counted from `0`, so
the conclusion reads `a i = i + 1` whenever `i + 1 ≤ n - 3`.) -/
def Statement : Prop :=
  ∀ (k : ℕ) (p : ℕ → ℝ), 2 ≤ k → IsPermutationOfPowers k p →
    ∀ (n : ℕ) (a : Fin n → ℝ), k + 2 ≤ n → StrictMono a →
      IsOptimalSet (P k p) n (Finset.univ.image a) →
        ∀ i : Fin n, (i : ℕ) + 1 ≤ n - 3 → a i = ((i : ℕ) : ℝ) + 1

/-- The mass of the point `j`. -/
noncomputable def q (k : ℕ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j < k then p j else (1 / 2 : ℝ) ^ j

/-- Pointwise error at `x`. -/
noncomputable def E (A : Finset ℝ) (x : ℝ) : ℝ≥0∞ := ⨅ a ∈ A, ENNReal.ofReal ((x - a) ^ 2)

lemma E_le {A : Finset ℝ} {a : ℝ} (h : a ∈ A) (x : ℝ) : E A x ≤ ENNReal.ofReal ((x - a) ^ 2) :=
  iInf₂_le a h

lemma E_exists {A : Finset ℝ} (hA : A.Nonempty) (x : ℝ) :
    ∃ a ∈ A, E A x = ENNReal.ofReal ((x - a) ^ 2) ∧ ∀ b ∈ A, (x - a) ^ 2 ≤ (x - b) ^ 2 := by
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun a => (x - a) ^ 2) hA
  exact ⟨a, ha, le_antisymm (E_le ha x)
    (le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal (hmin b hb)), hmin⟩

lemma E_self {A : Finset ℝ} {x : ℝ} (h : x ∈ A) : E A x = 0 := by
  have := E_le h x
  simpa using this

lemma E_pos {A : Finset ℝ} (hA : A.Nonempty) {x : ℝ} (h : x ∉ A) : 0 < E A x := by
  obtain ⟨a, ha, he, -⟩ := E_exists hA x
  rw [he, ENNReal.ofReal_pos]
  have : x - a ≠ 0 := fun h0 => h (by rwa [sub_eq_zero.mp h0])
  positivity

lemma measurable_E (A : Finset ℝ) : Measurable (E A) := by
  unfold E
  exact Measurable.biInf _ A.countable_toSet (fun a _ => by fun_prop)

lemma split_tsum (f : ℕ → ℝ≥0∞) (m : ℕ) :
    ∑' j, f j = ∑ j ∈ Finset.range m, f j + ∑' i, f (i + m) :=
  (Summable.sum_add_tsum_nat_add' (f := f) (k := m) ENNReal.summable).symm

lemma distortion_eq (k : ℕ) (hk : 2 ≤ k) (p : ℕ → ℝ) (A : Finset ℝ) :
    distortion (P k p) A = ∑' j : ℕ, ENNReal.ofReal (q k p j) * E A j := by
  have hm := measurable_E A
  have h1 : distortion (P k p) A =
      (∑ j ∈ Finset.Icc 1 (k - 1), ENNReal.ofReal (p j) * E A j) +
        ∑' i : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + i)) * E A ((k + i : ℕ) : ℝ) := by
    change ∫⁻ x, E A x ∂(P k p) = _
    unfold P
    rw [lintegral_add_measure, lintegral_finsetSum_measure, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have h2 : ∑ j ∈ Finset.range k, ENNReal.ofReal (q k p j) * E A j =
      ∑ j ∈ Finset.Icc 1 (k - 1), ENNReal.ofReal (p j) * E A j := by
    have h3 : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h4 : q k p 0 = 0 := by simp [q]
    rw [h3, Finset.sum_insert (by simp), h4, ENNReal.ofReal_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have h5 : q k p j = p j := by
      unfold q; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [h5]
  have h6 : ∀ i : ℕ, ENNReal.ofReal (q k p (i + k)) * E A ((i + k : ℕ) : ℝ) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + i)) * E A ((k + i : ℕ) : ℝ) := by
    intro i
    have h7 : q k p (i + k) = (1 / 2 : ℝ) ^ (k + i) := by
      unfold q; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_comm]
    rw [h7, add_comm i k]
  rw [h1, split_tsum (fun j : ℕ => ENNReal.ofReal (q k p j) * E A j) k, h2, tsum_congr h6]

/-- Every point `1 ≤ j ≤ m` (`m ≥ k - 1`) has mass `2^{-e}` with `1 ≤ e ≤ m`. -/
lemma q_pow {k : ℕ} {p : ℕ → ℝ} (hp : IsPermutationOfPowers k p) {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ m) (hm : k ≤ m + 1) : ∃ e ≤ m, q k p j = (1 / 2 : ℝ) ^ e := by
  by_cases h : j < k
  · obtain ⟨e, he, hpe⟩ := hp.mapsTo (show j ∈ Set.Icc 1 (k - 1) from ⟨hj, by omega⟩)
    refine ⟨e, by have := he.2; omega, ?_⟩
    unfold q; rw [ite_eq_right (by omega), ite_eq_left h]; exact hpe.symm
  · exact ⟨j, hjm, by unfold q; rw [ite_eq_right (by omega), ite_eq_right h]⟩

lemma q_pos {k : ℕ} {p : ℕ → ℝ} (hp : IsPermutationOfPowers k p) {j : ℕ} (hj : 1 ≤ j) :
    0 < q k p j := by
  obtain ⟨e, -, he⟩ := q_pow hp hj (Nat.le_add_right j k) (by omega)
  rw [he]; positivity

lemma q_inj {k : ℕ} {p : ℕ → ℝ} (hp : IsPermutationOfPowers k p) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) : q k p i ≠ q k p j := by
  have hinj : Function.Injective (fun e : ℕ => (1 / 2 : ℝ) ^ e) :=
    pow_right_injective₀ (by norm_num) (by norm_num)
  by_cases h : j < k
  · unfold q
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
    intro he
    have := hp.injOn (show i ∈ Set.Icc 1 (k - 1) from ⟨hi, by omega⟩)
      (show j ∈ Set.Icc 1 (k - 1) from ⟨by omega, by omega⟩) he
    omega
  · obtain ⟨e, he, hqe⟩ := q_pow hp (m := j - 1) hi (by omega) (by omega)
    rw [hqe]
    unfold q; rw [ite_eq_right (by omega), ite_eq_right h]
    intro h2
    have := hinj h2
    omega

/-- Two points at distance one with distinct masses `2^{-e}, 2^{-f}`, `e, f ≤ m`, sharing a centre
contribute at least `2^{1-m}/3`. -/
lemma pair_bound {e f m : ℕ} (he : e ≤ m) (hf : f ≤ m) (hne : e ≠ f) (x : ℝ) :
    2 * (1 / 2 : ℝ) ^ m / 3 ≤ (1 / 2 : ℝ) ^ e * x ^ 2 + (1 / 2 : ℝ) ^ f * (x + 1) ^ 2 := by
  have key : ∀ e f : ℕ, e < f → f ≤ m →
      2 * (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ e ∧ (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ f := by
    intro e f hef hf
    refine ⟨?_, pow_le_pow_of_le_one (by norm_num) (by norm_num) hf⟩
    calc 2 * (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ (e + 1) := by
          have := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (show e + 1 ≤ m by omega)
          linarith
      _ = _ := by rw [pow_succ]; ring
  have hw : (0 : ℝ) < (1 / 2) ^ m := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨h1, h2⟩ := key e f h hf
    have a1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
    have a2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (x + 1))
    nlinarith [mul_nonneg hw.le (sq_nonneg (3 * x + 1))]
  · obtain ⟨h1, h2⟩ := key f e h he
    have a1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (x + 1))
    have a2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
    nlinarith [mul_nonneg hw.le (sq_nonneg (3 * x + 2))]

lemma tail_sum (m : ℕ) : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i * ((i : ℝ) - 1) ^ 2 =
    4 - (2 * (m : ℝ) ^ 2 + 4) * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- The upper bound: some set of at most `n` points has error at most `2^{3-n}/3`; `n = m + 2`. -/
lemma upper {k : ℕ} (hk : 2 ≤ k) (p : ℕ → ℝ) {m : ℕ} (hm : k ≤ m) :
    ∃ B : Finset ℝ, 1 ≤ B.card ∧ B.card ≤ m + 2 ∧
      distortion (P k p) B ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m / 3) := by
  classical
  set B : Finset ℝ := insert ((m : ℝ) + 4 / 3) (insert ((m : ℝ) + 4)
    ((Finset.Icc 1 m).image (fun j : ℕ => (j : ℝ)))) with hB
  have hqt : ∀ i, q k p (m + 1 + i) = (1 / 2 : ℝ) ^ m * (1 / 2) ^ (i + 1) := by
    intro i; unfold q; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  refine ⟨B, Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_insert_le ((m : ℝ) + 4)
      ((Finset.Icc 1 m).image (fun j : ℕ => (j : ℝ)))
    have h2 : ((Finset.Icc 1 m).image (fun j : ℕ => (j : ℝ))).card ≤ m :=
      Finset.card_image_le.trans (by simp)
    omega
  · rw [distortion_eq k hk, split_tsum _ (m + 1)]
    have h0 : ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (q k p j) * E B j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp [q]
      · rw [E_self, mul_zero]
        simp only [hB, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
        exact Or.inr (Or.inr ⟨j, ⟨h, by omega⟩, rfl⟩)
    rw [h0, zero_add]
    have m1 : ((m : ℝ) + 4 / 3) ∈ B := by simp [hB]
    have m2 : ((m : ℝ) + 4) ∈ B := by simp [hB]
    set w : ℝ := (1 / 2 : ℝ) ^ m with hw
    have hw0 : 0 < w := by positivity
    have hpt : ∀ (i : ℕ) (b : ℝ), b ∈ B → ENNReal.ofReal (q k p (i + (m + 1))) *
        E B ((i + (m + 1) : ℕ) : ℝ) ≤
        ENNReal.ofReal (w * (1 / 2) ^ (i + 1) * (((i + (m + 1) : ℕ) : ℝ) - b) ^ 2) := by
      intro i b hb
      rw [add_comm i (m + 1), hqt, ENNReal.ofReal_mul (p := w * (1 / 2) ^ (i + 1)) (by positivity)]
      exact mul_le_mul_right (E_le hb _) _
    rw [split_tsum _ 2]
    have hA : ∑ i ∈ Finset.range 2, ENNReal.ofReal (q k p (i + (m + 1))) *
        E B ((i + (m + 1) : ℕ) : ℝ) ≤ ENNReal.ofReal (w / 6) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      refine (add_le_add (hpt 0 _ m1) (hpt 1 _ m1)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast; ring
    have hC : ∑' i : ℕ, ENNReal.ofReal (q k p (i + 2 + (m + 1))) *
        E B ((i + 2 + (m + 1) : ℕ) : ℝ) ≤ ENNReal.ofReal (w / 2) := by
      refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
      refine (Finset.sum_le_sum fun i _ => hpt (i + 2) _ m2).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : ∀ i : ℕ, w * (1 / 2) ^ (i + 2 + 1) * (((i + 2 + (m + 1) : ℕ) : ℝ) - ((m : ℝ) + 4)) ^ 2
          = w / 8 * ((1 / 2 : ℝ) ^ i * ((i : ℝ) - 1) ^ 2) := by
        intro i; push_cast; ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, tail_sum]
      have : 0 ≤ (2 * (N : ℝ) ^ 2 + 4) * (1 / 2 : ℝ) ^ N := by positivity
      nlinarith
    refine (add_le_add hA hC).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- There are arbitrarily large integers outside a finite set. -/
lemma exists_not_mem (A : Finset ℝ) (m : ℕ) : ∃ j : ℕ, m < j ∧ (j : ℝ) ∉ A := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max (m : ℝ) (∑ a ∈ A, |a|))
  refine ⟨j, by exact_mod_cast (le_max_left _ _).trans_lt hj, fun h => ?_⟩
  have h1 := Finset.single_le_sum (f := fun a : ℝ => |a|) (fun a _ => abs_nonneg a) h
  have h2 := (le_max_right (m : ℝ) (∑ a ∈ A, |a|)).trans_lt hj
  have h3 := le_abs_self (j : ℝ)
  linarith

section main

variable {k m : ℕ} {p : ℕ → ℝ} {A : Finset ℝ}

lemma opt_le (hk : 2 ≤ k) (hm : k ≤ m) (hA : IsOptimalSet (P k p) (m + 2) A) :
    ∑' j : ℕ, ENNReal.ofReal (q k p j) * E A j ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m / 3) := by
  obtain ⟨B, h1, h2, h3⟩ := upper hk p hm
  rw [← distortion_eq k hk]
  exact (hA.2 B h1 h2).trans h3

/-- Consecutive integers `i, i + 1 ≤ n - 2` have no common nearest point. -/
lemma no_pair (hk : 2 ≤ k) (hm : k ≤ m) (hp : IsPermutationOfPowers k p)
    (hA : IsOptimalSet (P k p) (m + 2) A) {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (a : ℝ)
    (h1 : ∀ b ∈ A, ((i : ℝ) - a) ^ 2 ≤ (i - b) ^ 2)
    (h2 : ∀ b ∈ A, ((i : ℝ) + 1 - a) ^ 2 ≤ (i + 1 - b) ^ 2) : False := by
  have hne : A.Nonempty := Finset.card_pos.mp hA.1.1
  obtain ⟨t, hmt, htA⟩ := exists_not_mem A m
  have hub := opt_le hk hm hA
  have hs := ENNReal.sum_le_tsum (f := fun j : ℕ => ENNReal.ofReal (q k p j) * E A j)
    {t, i, i + 1}
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton] at hs
  have hE1 : ENNReal.ofReal (((i : ℝ) - a) ^ 2) ≤ E A i :=
    le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal (h1 b hb)
  have hE2 : ENNReal.ofReal (((i : ℝ) + 1 - a) ^ 2) ≤ E A ((i + 1 : ℕ) : ℝ) :=
    le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal (by push_cast; exact h2 b hb)
  obtain ⟨e, he, hqe⟩ := q_pow hp (m := m) hi (by omega) (by omega)
  obtain ⟨f, hf, hqf⟩ := q_pow hp (m := m) (j := i + 1) (by omega) him (by omega)
  have hef : e ≠ f := by
    rintro rfl; exact q_inj hp hi (Nat.lt_succ_self i) (hqe.trans hqf.symm)
  have hb := pair_bound he hf hef ((i : ℝ) - a)
  have hlow : ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m / 3) ≤
      ENNReal.ofReal (q k p i) * E A i + ENNReal.ofReal (q k p (i + 1)) * E A ((i + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_right hE1 _) (mul_le_mul_right hE2 _))
    rw [hqe, hqf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hb.trans (le_of_eq (by ring)))
  have hpos : 0 < ENNReal.ofReal (q k p t) * E A t :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (q_pos hp (by omega))).ne' (E_pos hne htA).ne'
  have hlt : ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m / 3) <
      ENNReal.ofReal (q k p t) * E A t + ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m / 3) := by
    rw [add_comm]
    exact ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos.ne'
  exact absurd (hlt.trans_le ((add_le_add le_rfl hlow).trans (hs.trans hub))) (lt_irrefl _)

/-- Exchange argument: in an optimal set, no point `a` can be replaced by an integer `t ∉ A` when `a`
is not needed by any other integer `j ≥ 1`. -/
lemma no_exchange (hk : 2 ≤ k) (hm : k ≤ m) (hp : IsPermutationOfPowers k p)
    (hA : IsOptimalSet (P k p) (m + 2) A) {a : ℝ} (ha : a ∈ A) {t : ℕ} (ht : 1 ≤ t)
    (htA : (t : ℝ) ∉ A)
    (h : ∀ j : ℕ, 1 ≤ j → j ≠ t → ¬ ∀ b ∈ A, ((j : ℝ) - a) ^ 2 ≤ (j - b) ^ 2) : False := by
  classical
  have hne : A.Nonempty := ⟨a, ha⟩
  have hcard : (insert (t : ℝ) (A.erase a)).card ≤ m + 2 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_erase_add_one ha]; exact hA.1.2
  have hle := hA.2 (insert (t : ℝ) (A.erase a))
    (Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩) hcard
  rw [distortion_eq k hk, distortion_eq k hk] at hle
  have hfin := ((opt_le hk hm hA).trans_lt ENNReal.ofReal_lt_top).ne
  have ht0 : E (insert (t : ℝ) (A.erase a)) t = 0 := E_self (Finset.mem_insert_self _ _)
  have hpt : ∀ j : ℕ, ENNReal.ofReal (q k p j) * E (insert (t : ℝ) (A.erase a)) j ≤
      ENNReal.ofReal (q k p j) * E A j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [q]
    by_cases hjt : j = t
    · subst hjt; rw [ht0, mul_zero]; exact bot_le
    · obtain ⟨c, hc, hEc, hcmin⟩ := E_exists hne (j : ℝ)
      have hca : c ≠ a := by rintro rfl; exact h j hj hjt hcmin
      rw [hEc]
      exact mul_le_mul_right
        (E_le (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hca, hc⟩)) _) _
  have hst : ENNReal.ofReal (q k p t) * E (insert (t : ℝ) (A.erase a)) t <
      ENNReal.ofReal (q k p t) * E A t := by
    rw [ht0, mul_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (q_pos hp ht)).ne' (E_pos hne htA).ne'
  have hfin' : ∑' j : ℕ, ENNReal.ofReal (q k p j) * E (insert (t : ℝ) (A.erase a)) j ≠ ∞ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum hpt)
  exact absurd hle (not_le.mpr (ENNReal.tsum_lt_tsum hfin' hpt hst))

lemma int_mem (hk : 2 ≤ k) (hm : k ≤ m) (hp : IsPermutationOfPowers k p)
    (hA : IsOptimalSet (P k p) (m + 2) A) {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) :
    (i : ℝ) ∈ A := by
  by_contra hiA
  obtain ⟨a, ha, -, hmin⟩ := E_exists (Finset.card_pos.mp hA.1.1) (i : ℝ)
  refine no_exchange hk hm hp hA ha hi hiA fun j hj hji hjmin => ?_
  rcases lt_or_gt_of_ne hji with h | h
  · refine no_pair hk hm hp hA hj (by omega) a hjmin fun b hb => ?_
    have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    have e1 := hmin b hb
    have e2 := hjmin b hb
    rcases le_total a b with hab | hab <;> nlinarith
  · refine no_pair hk hm hp hA hi him a hmin fun b hb => ?_
    have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have e1 := hmin b hb
    have e2 := hjmin b hb
    rcases le_total a b with hab | hab <;> nlinarith

lemma small_is_int (hk : 2 ≤ k) (hm : k ≤ m) (hp : IsPermutationOfPowers k p)
    (hA : IsOptimalSet (P k p) (m + 2) A) {a : ℝ} (ha : a ∈ A) (ham : a ≤ (m : ℝ) - 1) :
    ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ m ∧ a = i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, hmt, htA⟩ := exists_not_mem A m
  refine no_exchange hk hm hp hA ha (by omega) htA fun j hj _ hjmin => ?_
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  by_cases h1 : a < 1
  · have := hjmin 1 (by exact_mod_cast int_mem hk hm hp hA (i := 1) le_rfl (by omega))
    nlinarith
  · push Not at h1
    have hfl := Nat.floor_le (show 0 ≤ a by linarith)
    have hlf := Nat.lt_floor_add_one a
    have hf1 : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    have hfm : ⌊a⌋₊ + 1 ≤ m := by
      have : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ m := by push_cast; linarith
      exact_mod_cast this
    have hne := hcon _ hf1 hfm
    have hlt : (⌊a⌋₊ : ℝ) < a := lt_of_le_of_ne hfl (Ne.symm hne)
    have hfm' : ⌊a⌋₊ + 1 + 1 ≤ m := by
      have : ((⌊a⌋₊ + 1 : ℕ) : ℝ) < m := by push_cast; linarith
      have : ⌊a⌋₊ + 1 < m := by exact_mod_cast this
      omega
    have g1 := hjmin _ (int_mem hk hm hp hA hf1 hfm)
    have g2 := hjmin _ (int_mem hk hm hp hA (i := ⌊a⌋₊ + 1) (by omega) hfm')
    push_cast at g2
    rcases Nat.lt_or_ge ⌊a⌋₊ j with h | h
    · have : (⌊a⌋₊ : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
    · have : (j : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast h
      nlinarith

end main

/-- Conjecture 1.5 is true. -/
theorem solution : Statement := by
  classical
  intro k p hk hp n a hn hmono hopt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : k ≤ m := by omega
  suffices H : ∀ s : ℕ, ∀ i : Fin (m + 2), (i : ℕ) = s → (i : ℕ) + 1 ≤ m + 2 - 3 →
      a i = ((i : ℕ) : ℝ) + 1 from fun i hi => H i i rfl hi
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i his hi
    have hmem := int_mem hk hm hp hopt (i := (i : ℕ) + 1) (by omega) (by omega)
    obtain ⟨l, -, hl⟩ := Finset.mem_image.mp hmem
    push_cast at hl
    have hil : i ≤ l := by
      by_contra hlt
      push Not at hlt
      have hlt' : (l : ℕ) < i := hlt
      have := ih l (by omega) l rfl (by omega)
      rw [this] at hl
      have : ((l : ℕ) : ℝ) < (i : ℕ) := by exact_mod_cast hlt'
      linarith
    have hle : a i ≤ ((i : ℕ) : ℝ) + 1 := hl ▸ hmono.monotone hil
    have him : ((i : ℕ) : ℝ) + 1 + 1 ≤ m := by
      have : (i : ℕ) + 1 + 1 ≤ m := by omega
      exact_mod_cast this
    obtain ⟨t, ht1, htm, hat⟩ := small_is_int hk hm hp hopt
      (Finset.mem_image_of_mem a (Finset.mem_univ i)) (by linarith)
    have hti : t ≤ (i : ℕ) + 1 := by rw [hat] at hle; exact_mod_cast hle
    rcases Nat.lt_or_ge (i : ℕ) t with h | h
    · have : t = (i : ℕ) + 1 := by omega
      rw [hat, this]; push_cast; ring
    · exfalso
      have hlt : t - 1 < m + 2 := by omega
      have h3 := ih (t - 1) (by omega) ⟨t - 1, hlt⟩ rfl (by simp only; omega)
      have h4 : a ⟨t - 1, hlt⟩ = a i := by
        rw [h3, hat]; simp only; rw [Nat.cast_sub ht1]; push_cast; ring
      have h5 := congrArg Fin.val (hmono.injective h4)
      simp only at h5
      omega

end Swarm
