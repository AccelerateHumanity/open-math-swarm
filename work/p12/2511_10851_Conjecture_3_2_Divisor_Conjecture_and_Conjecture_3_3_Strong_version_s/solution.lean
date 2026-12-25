import Mathlib

namespace Swarm

/-- `DivisorProperty n A` : the finite set `A` of positive integers has the *`n`-divisor
property* of Umans and Wang (Definition 3.1 of arXiv:2511.10851): `A` consists of positive
integers and for all `i ∈ {1, …, n}` there exists `a ∈ A` such that `i ∣ a`. -/
def DivisorProperty (n : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 0 < a) ∧ ∀ i ∈ Finset.Icc 1 n, ∃ a ∈ A, i ∣ a

/-- `diffSet S T` : the set of pairwise differences `A = {s - t | s ∈ S, t ∈ T}` of
Conjectures 3.2 and 3.3 of arXiv:2511.10851, taken inside the positive integers (the
`n`-divisor property of Definition 3.1 is defined for sets of positive integers, so only
the positive differences are retained; note that admitting the difference `0` as a witness
would make the conjectures vacuous, since every integer divides `0`). -/
def diffSet (S T : Finset ℕ) : Finset ℕ :=
  ((S ×ˢ T).filter fun p => p.2 < p.1).image fun p => p.1 - p.2

/-- `IsAP A` : the finite set `A` is an arithmetic progression. -/
def IsAP (A : Finset ℕ) : Prop :=
  ∃ b d L : ℕ, A = (Finset.range L).image fun i => b + i * d

/-- `IsSumOfAPs c S` : `S = S₁ + ⋯ + S_c` is the sumset of `c ≥ 1` arithmetic progressions,
i.e. `S` is a generalized arithmetic progression of rank at most `c`; this is requirement 3
of Conjecture 3.3 of arXiv:2511.10851. -/
def IsSumOfAPs : ℕ → Finset ℕ → Prop
  | 0, _ => False
  | 1, A => IsAP A
  | (c + 2), A => ∃ B P : Finset ℕ, IsSumOfAPs (c + 1) B ∧ IsAP P ∧
      A = (B ×ˢ P).image fun p => p.1 + p.2

/-- **Conjecture 3.2 of arXiv:2511.10851 ((α, β)-Divisor Conjecture)**, for the pair
`(α, β)`: for infinitely many `n` there exist subsets `S, T ⊆ ℤ₊` such that the set of
pairwise differences `A = {s - t | s ∈ S, t ∈ T}` satisfies the `n`-divisor property, and
(1) all elements of `S`, `T` have magnitude at most `exp (n ^ α)`, (2) `|S|, |T| ≤ n ^ β`. -/
def DivisorConjecture (α β : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S T : Finset ℕ,
    (∀ s ∈ S, 0 < s ∧ (s : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
    (∀ t ∈ T, 0 < t ∧ (t : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
    ((S.card : ℝ) ≤ (n : ℝ) ^ β) ∧ ((T.card : ℝ) ≤ (n : ℝ) ^ β) ∧
    DivisorProperty n (diffSet S T)

/-- **Conjecture 3.3 of arXiv:2511.10851 (Strong (α, β)-Divisor Conjecture)**, for the pair
`(α, β)`: Conjecture 3.2 together with requirement (3), that along the sequence of `n` the
sets are generalized arithmetic progressions `S = S₁ + ⋯ + S_c`, `T = T₁ + ⋯ + T_{c'}` of
ranks `c, c' ≤ n ^ o(1)`.  The infinitude of the set of good `n` is expressed by a strictly
monotone sequence `ns`, which also lets the sub-polynomial bound on the ranks `c`, `c'` be
stated: for every `ε > 0` one has `c, c' ≤ n ^ ε` for all large members of the sequence. -/
def StrongDivisorConjecture (α β : ℝ) : Prop :=
  ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ S T : ℕ → Finset ℕ, ∃ c c' : ℕ → ℕ,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        ((c k : ℝ) ≤ (ns k : ℝ) ^ ε ∧ (c' k : ℝ) ≤ (ns k : ℝ) ^ ε)) ∧
    ∀ k : ℕ,
      (∀ s ∈ S k, 0 < s ∧ (s : ℝ) ≤ Real.exp ((ns k : ℝ) ^ α)) ∧
      (∀ t ∈ T k, 0 < t ∧ (t : ℝ) ≤ Real.exp ((ns k : ℝ) ^ α)) ∧
      (((S k).card : ℝ) ≤ (ns k : ℝ) ^ β) ∧ (((T k).card : ℝ) ≤ (ns k : ℝ) ^ β) ∧
      IsSumOfAPs (c k) (S k) ∧ IsSumOfAPs (c' k) (T k) ∧
      DivisorProperty (ns k) (diffSet (S k) (T k))

/-- The challenge singled out by Umans and Wang after Conjecture 3.2 of arXiv:2511.10851 --
"In fact, we do not even know if `α < 1 − β` is achievable" -- for Conjecture 3.2 and for
the Strong version, Conjecture 3.3: is there a pair `(α, β)` of nonnegative reals with
`α < 1 − β` for which the conjecture holds? -/
def Statement : Prop :=
  (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α < 1 - β ∧ DivisorConjecture α β) ∧
  (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α < 1 - β ∧ StrongDivisorConjecture α β)

/-! ### The construction

For `n = m ^ 4` put `S = {i * m ^ 2 + 1 : 1 ≤ i ≤ m ^ 2}` and `T = {1, …, m ^ 2}`.  Both are
arithmetic progressions with `m ^ 2 = n ^ (1/2)` terms and with all elements at most
`n + 1 ≤ exp (n ^ (1/4))`, and every `v ∈ {1, …, n}` is itself a difference `s - t`, so the
set of pairwise differences contains `{1, …, n}` and has the `n`-divisor property. -/

/-- The set `S` of the construction, for the parameter `m`. -/
private def bigS (m : ℕ) : Finset ℕ := (Finset.Icc 1 (m ^ 2)).image fun i => i * m ^ 2 + 1

/-- The set `T` of the construction, for the parameter `m`. -/
private def bigT (m : ℕ) : Finset ℕ := Finset.Icc 1 (m ^ 2)

private lemma card_bigS {m : ℕ} (hm : 1 ≤ m) : (bigS m).card = m ^ 2 := by
  have hinj : Function.Injective fun i : ℕ => i * m ^ 2 + 1 := by
    intro a b hab
    simp only [add_left_inj] at hab
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hm 2) hab
  rw [bigS, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  omega

private lemma card_bigT (m : ℕ) : (bigT m).card = m ^ 2 := by
  rw [bigT, Nat.card_Icc]
  omega

private lemma isAP_bigS (m : ℕ) : IsAP (bigS m) := by
  refine ⟨m ^ 2 + 1, m ^ 2, m ^ 2, ?_⟩
  ext x
  simp only [bigS, Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
    refine ⟨i - 1, by omega, ?_⟩
    have : (i - 1) * m ^ 2 + m ^ 2 = i * m ^ 2 := by
      cases i with
      | zero => omega
      | succ j => simp only [Nat.add_sub_cancel]; ring
    omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i + 1, by omega, ?_⟩
    have : (i + 1) * m ^ 2 = i * m ^ 2 + m ^ 2 := by ring
    omega

private lemma isAP_bigT (m : ℕ) : IsAP (bigT m) := by
  refine ⟨1, 1, m ^ 2, ?_⟩
  ext x
  simp only [bigT, Finset.mem_image, Finset.mem_Icc, Finset.mem_range, mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨x - 1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

/-- Every `v ∈ {1, …, m ^ 4}` is a positive pairwise difference of `bigS m` and `bigT m`. -/
private lemma mem_diffSet (m : ℕ) (hm : 1 ≤ m) {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ m ^ 4) :
    v ∈ diffSet (bigS m) (bigT m) := by
  have hkpos : 0 < m ^ 2 := pow_pos hm 2
  have hk4 : m ^ 4 = m ^ 2 * m ^ 2 := by ring
  obtain ⟨q, r, hrlt, hdm⟩ : ∃ q r, r < m ^ 2 ∧ m ^ 2 * q + r = v - 1 :=
    ⟨(v - 1) / m ^ 2, (v - 1) % m ^ 2, Nat.mod_lt _ hkpos, Nat.div_add_mod _ _⟩
  have hq_lt : q < m ^ 2 := by
    by_contra h
    have h2 : m ^ 2 * m ^ 2 ≤ m ^ 2 * q := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmul : (q + 1) * m ^ 2 = m ^ 2 * q + m ^ 2 := by ring
  have hS : (q + 1) * m ^ 2 + 1 ∈ bigS m :=
    Finset.mem_image.2 ⟨q + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  have hT : m ^ 2 - r ∈ bigT m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hlt : m ^ 2 - r < (q + 1) * m ^ 2 + 1 := by omega
  have hval : (q + 1) * m ^ 2 + 1 - (m ^ 2 - r) = v := by omega
  refine Finset.mem_image.2 ⟨((q + 1) * m ^ 2 + 1, m ^ 2 - r), Finset.mem_filter.2 ⟨?_, ?_⟩, hval⟩
  · exact Finset.mem_product.2 ⟨hS, hT⟩
  · simpa using hlt

private lemma divisorProperty_construction (m : ℕ) (hm : 1 ≤ m) :
    DivisorProperty (m ^ 4) (diffSet (bigS m) (bigT m)) := by
  constructor
  · intro a ha
    simp only [diffSet, Finset.mem_image, Finset.mem_filter] at ha
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := ha
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i, mem_diffSet m hm hi.1 hi.2, dvd_rfl⟩

/-- `m ^ 4 + 1 ≤ exp m` for `m ≥ 6250`. -/
private lemma height_bound {m : ℕ} (hm : 6250 ≤ m) :
    ((m : ℝ) ^ 4 + 1 : ℝ) ≤ Real.exp (m : ℝ) := by
  have hm0 : (6250 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < (m : ℝ) := by linarith
  have key : ((m : ℝ) / 5 + 1) ^ 5 ≤ Real.exp (m : ℝ) := by
    have h1 : ((m : ℝ) / 5 + 1) ≤ Real.exp ((m : ℝ) / 5) := Real.add_one_le_exp _
    have h2 : ((m : ℝ) / 5 + 1) ^ 5 ≤ (Real.exp ((m : ℝ) / 5)) ^ 5 := by
      apply pow_le_pow_left₀ (by positivity) h1
    calc ((m : ℝ) / 5 + 1) ^ 5 ≤ (Real.exp ((m : ℝ) / 5)) ^ 5 := h2
      _ = Real.exp (((5 : ℕ) : ℝ) * ((m : ℝ) / 5)) := by rw [Real.exp_nat_mul]
      _ = Real.exp (m : ℝ) := by congr 1; push_cast; ring
  refine le_trans ?_ key
  have e0 : (0 : ℝ) ≤ (m : ℝ) / 5 := by linarith
  have e1 : ((m : ℝ) / 5) ^ 5 ≤ ((m : ℝ) / 5 + 1) ^ 5 := by
    apply pow_le_pow_left₀ e0; linarith
  have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := by nlinarith [pow_pos hpos 4, sq_nonneg ((m : ℝ))]
  have e2 : (6250 : ℝ) * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 * (m : ℝ) := by
    nlinarith [pow_pos hpos 4]
  have e3 : ((m : ℝ) / 5) ^ 5 = (m : ℝ) ^ 4 * (m : ℝ) / 3125 := by ring
  linarith [e1, e2, e3, h4]

private lemma rpow_quarter (m : ℕ) : (((m ^ 4 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = (m : ℝ) := by
  have h0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  push_cast
  rw [show ((m : ℝ) ^ 4) = (m : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast],
    ← Real.rpow_mul h0]
  norm_num

private lemma rpow_half (m : ℕ) : (((m ^ 4 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) = ((m : ℝ)) ^ 2 := by
  have h0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  push_cast
  rw [show ((m : ℝ) ^ 4) = (m : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast],
    ← Real.rpow_mul h0]
  rw [show ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The elements of `S` and `T` are positive and bounded by `exp (n ^ (1/4))`, `n = m ^ 4`. -/
private lemma height_construction {m : ℕ} (hm : 6250 ≤ m) :
    (∀ s ∈ bigS m, 0 < s ∧ (s : ℝ) ≤ Real.exp ((((m ^ 4 : ℕ)) : ℝ) ^ (1 / 4 : ℝ))) ∧
    (∀ t ∈ bigT m, 0 < t ∧ (t : ℝ) ≤ Real.exp ((((m ^ 4 : ℕ)) : ℝ) ^ (1 / 4 : ℝ))) := by
  have hq := rpow_quarter m
  have hb := height_bound hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  constructor
  · intro s hs
    simp only [bigS, Finset.mem_image, Finset.mem_Icc] at hs
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hs
    refine ⟨by omega, ?_⟩
    rw [hq]
    refine le_trans ?_ hb
    have hic : (i : ℝ) ≤ ((m : ℝ)) ^ 2 := by exact_mod_cast hi2
    push_cast
    nlinarith [sq_nonneg ((m : ℝ)), mul_le_mul_of_nonneg_right hic (sq_nonneg ((m : ℝ)))]
  · intro t ht
    simp only [bigT, Finset.mem_Icc] at ht
    refine ⟨by omega, ?_⟩
    rw [hq]
    refine le_trans ?_ hb
    have htc : (t : ℝ) ≤ ((m : ℝ)) ^ 2 := by exact_mod_cast ht.2
    nlinarith [sq_nonneg ((m : ℝ) ^ 2 - 1), sq_nonneg ((m : ℝ))]

/-- In the construction every pairwise difference `s - t` (`s ∈ S`, `t ∈ T`) is already
positive, since `min S = m ^ 2 + 1 > m ^ 2 = max T`.  So the conclusion does not depend on
how one reads "the set of pairwise differences" for a pair of sets that are not separated:
the construction satisfies also the stricter reading in which *all* differences `s - t` are
required to be positive integers. -/
private lemma differences_pos (m : ℕ) : ∀ s ∈ bigS m, ∀ t ∈ bigT m, t < s := by
  intro s hs t ht
  simp only [bigS, Finset.mem_image, Finset.mem_Icc] at hs
  simp only [bigT, Finset.mem_Icc] at ht
  obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hs
  have : 1 * m ^ 2 ≤ i * m ^ 2 := Nat.mul_le_mul_right _ hi1
  omega

theorem solution : Statement := by
  constructor
  · -- Conjecture 3.2 with α = 1/4, β = 1/2
    refine ⟨1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    intro N
    refine ⟨(N + 6250) ^ 4, ?_, bigS (N + 6250), bigT (N + 6250), ?_, ?_, ?_, ?_, ?_⟩
    · calc N ≤ N + 6250 := by omega
        _ ≤ (N + 6250) ^ 4 := Nat.le_self_pow (by norm_num) _
    · exact (height_construction (by omega)).1
    · exact (height_construction (by omega)).2
    · rw [card_bigS (by omega), rpow_half]; push_cast; ring_nf; exact le_refl _
    · rw [card_bigT, rpow_half]; push_cast; ring_nf; exact le_refl _
    · exact divisorProperty_construction _ (by omega)
  · -- Conjecture 3.3 with α = 1/4, β = 1/2 and c = c' = 1
    refine ⟨1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    refine ⟨fun k => (k + 6250) ^ 4, ?_, fun k => bigS (k + 6250), fun k => bigT (k + 6250),
      fun _ => 1, fun _ => 1, ?_, ?_⟩
    · intro a b hab
      exact Nat.pow_lt_pow_left (by omega) (by norm_num)
    · intro ε hε
      filter_upwards with k
      have h1 : (1 : ℝ) ≤ (((k + 6250) ^ 4 : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ (k + 6250) ^ 4 := Nat.one_le_pow _ _ (by omega)
        exact_mod_cast this
      exact ⟨by simpa using Real.one_le_rpow h1 hε.le, by simpa using Real.one_le_rpow h1 hε.le⟩
    · intro k
      refine ⟨(height_construction (by omega)).1, (height_construction (by omega)).2, ?_, ?_,
        isAP_bigS _, isAP_bigT _, divisorProperty_construction _ (by omega)⟩
      · rw [card_bigS (by omega), rpow_half]; push_cast; ring_nf; exact le_refl _
      · rw [card_bigT, rpow_half]; push_cast; ring_nf; exact le_refl _

end Swarm
