import Mathlib

namespace Swarm

/-- `n` is representable as `a*x + b*y` with nonnegative, relatively prime `x, y`. -/
def IsRep (a b n : ℕ) : Prop := ∃ x y : ℕ, Nat.Coprime x y ∧ n = a * x + b * y

/-- `g a b`: the largest natural number that is not representable as `a*x + b*y` with
`x, y ≥ 0` and `gcd(x,y) = 1` (arXiv:2610.17267, Section 3). For `a, b ≥ 3` the number `1`
is not representable, so this agrees with the paper's integer-valued definition. -/
noncomputable def g (a b : ℕ) : ℕ := sSup {n : ℕ | ¬ IsRep a b n}

/-- `c a b`: the least integer `c > b` with `gcd(c, a) = 1`. -/
noncomputable def c (a b : ℕ) : ℕ := sInf {m : ℕ | b < m ∧ Nat.Coprime m a}

/-- Conjecture 7.3 of G. N. Jaffe, "Denominators in the Farey Sequence, the Stern Sequence,
and the Frobenius Problem with Relatively Prime Multipliers" (arXiv:2610.17267):
"For all a, b ≥ 3 relatively prime and for c(a, b) the minimum integer satisfying both
c(a, b) > b and gcd(c(a, b), a) = 1, we have g(a, c(a, b))/g(a, b) ≤ 5."
Here `g a b` is the largest integer not of the form `a*x + b*y` with `x, y ≥ 0`,
`gcd(x, y) = 1` (finite by Theorem 4.3 of the paper). -/
def Statement : Prop :=
  ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → Nat.Coprime a b →
    ((g a (c a b) : ℚ) / (g a b : ℚ)) ≤ 5

section Sieve
open Classical

/-- number of `k < L` avoiding the class `c p` modulo every `p ∈ S`. -/
noncomputable def cnt (S : Finset ℕ) (c : ∀ q : ℕ, ZMod q) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun k : ℕ => ∀ p ∈ S, (k : ZMod p) ≠ c p)).card

lemma cnt_split (S : Finset ℕ) (p : ℕ) (c : ∀ q : ℕ, ZMod q) (L : ℕ) :
    cnt S c L = cnt (insert p S) c L +
      ((Finset.range L).filter (fun k : ℕ => (∀ q ∈ S, (k : ZMod q) ≠ c q) ∧ (k : ZMod p) = c p)).card := by
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Finset.range L).filter (fun k : ℕ => ∀ q ∈ S, (k : ZMod q) ≠ c q)) (fun k : ℕ => (k : ZMod p) ≠ c p)]
  congr 1
  · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.forall_mem_insert]; tauto
  · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, not_not]; tauto

lemma cnt_sub (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (p : ℕ) (hp : p.Prime) (hpS : p ∉ S)
    (c : ∀ q : ℕ, ZMod q) (L : ℕ) :
    ((Finset.range L).filter (fun k : ℕ => (∀ q ∈ S, (k : ZMod q) ≠ c q) ∧ (k : ZMod p) = c p)).card
      = cnt S (fun q => (c q - ((c p).val : ZMod q)) * (p : ZMod q)⁻¹)
          ((L + p - 1 - (c p).val) / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : 0 < p := hp.pos
  have he : (c p).val < p := ZMod.val_lt _
  set e := (c p).val with he_def
  have hpq : ∀ q ∈ S, (p : ZMod q) ≠ 0 := by
    intro q hq h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := (Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp h
    exact hpS (this ▸ hq)
  have key : ∀ q ∈ S, ∀ j : ℕ, (((e + p * j : ℕ) : ZMod q) = c q ↔
      (j : ZMod q) = (c q - (e : ZMod q)) * (p : ZMod q)⁻¹) := by
    intro q hq j
    have : Fact q.Prime := ⟨hS q hq⟩
    rw [eq_mul_inv_iff_mul_eq₀ (hpq q hq)]
    push_cast
    constructor <;> intro h <;> linear_combination h
  unfold cnt
  symm
  apply Finset.card_bij (fun j _ => e + p * j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    obtain ⟨hj1, hj2⟩ := hj
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (j + 1) * p ≤ L + p - 1 - e := (Nat.le_div_iff_mul_le hp0).mp hj1
      have h2 : (j + 1) * p = p * j + p := by ring
      generalize p * j = u at *
      omega
    · intro q hq h
      exact hj2 q hq ((key q hq j).mp h)
    · push_cast
      simp [he_def]
  · intro j1 _ j2 _ h
    have : p * j1 = p * j2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkL, hkS, hkp⟩ := hk
    have hmod : k % p = e := by
      have := congrArg ZMod.val hkp
      rw [ZMod.val_natCast] at this
      exact this
    have hk' : e + p * (k / p) = k := by rw [← hmod]; exact Nat.mod_add_div k p
    refine ⟨k / p, ?_, hk'⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have h2 : (k / p + 1) * p = p * (k / p) + p := by ring
      have h3 : (k / p + 1) * p ≤ L + p - 1 - e := by
        generalize p * (k / p) = u at *
        omega
      exact (Nat.le_div_iff_mul_le hp0).mpr h3
    · intro q hq h
      apply hkS q hq
      rw [← hk']
      exact (key q hq (k / p)).mpr h


lemma prod_bounds (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ∧ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ 1 := by
  have h : ∀ p ∈ S, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith
  exact ⟨Finset.prod_nonneg (fun p hp => (h p hp).1),
    Finset.prod_le_one₀ (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)⟩

theorem sieve (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∀ (c : ∀ q : ℕ, ZMod q) (L : ℕ),
      |(cnt S c L : ℝ) - L * ∏ p ∈ S, (1 - 1 / (p : ℝ))| ≤ 2 ^ S.card - 1 := by
  induction S using Finset.induction_on with
  | empty =>
    intro c L
    simp [cnt]
  | insert p S hpS ih =>
    intro c L
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hsplit := cnt_split S p c L
    rw [cnt_sub S hS' p hp hpS c L] at hsplit
    set c' : ∀ q : ℕ, ZMod q := fun q => (c q - ((c p).val : ZMod q)) * (p : ZMod q)⁻¹
    set L' := (L + p - 1 - (c p).val) / p with hL'
    have h1 := ih hS' c L
    have h2 := ih hS' c' L'
    obtain ⟨hP0, hP1⟩ := prod_bounds S hS'
    set P := ∏ p ∈ S, (1 - 1 / (p : ℝ))
    rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS]
    have hcast : (cnt (insert p S) c L : ℝ) = (cnt S c L : ℝ) - (cnt S c' L' : ℝ) := by
      rw [hsplit]; push_cast; ring
    rw [hcast]
    -- bounds on L'
    have hp0 : 0 < p := hp.pos
    have : NeZero p := ⟨hp.ne_zero⟩
    have he : (c p).val < p := ZMod.val_lt _
    have hdm := Nat.div_add_mod (L + p - 1 - (c p).val) p
    have hml := Nat.mod_lt (L + p - 1 - (c p).val) hp0
    rw [← hL'] at hdm
    have hA : L ≤ p * L' + p := by omega
    have hB : p * L' ≤ L + p := by omega
    have hA' : (L : ℝ) ≤ p * L' + p := by exact_mod_cast hA
    have hB' : (p : ℝ) * L' ≤ L + p := by exact_mod_cast hB
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hq1 : (L : ℝ) / p ≤ L' + 1 := by
      rw [div_le_iff₀ hpR]; nlinarith
    have hq2 : (L' : ℝ) - 1 ≤ L / p := by
      rw [le_div_iff₀ hpR]; nlinarith
    have key : (L : ℝ) * ((1 - 1 / p) * P) = L * P - (L / p) * P := by ring
    rw [key]
    rw [abs_le] at h1 h2 ⊢
    have h3 : ((L' : ℝ) - L / p) * P ≤ 1 := by nlinarith
    have h4 : -1 ≤ ((L' : ℝ) - L / p) * P := by nlinarith
    rw [pow_succ]
    constructor <;> nlinarith


lemma prod_ge (S : Finset ℕ) (hS : ∀ q ∈ S, 2 ≤ q) :
    1 / ((S.card : ℝ) + 1) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hpS : p ∉ S := fun h => lt_irrefl p (hlt p h)
    have hS' : ∀ q ∈ S, 2 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ih' := ih hS'
    rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS]
    have hsub : S ⊆ Finset.Ico 2 p := by
      intro x hx; simp only [Finset.mem_Ico]; exact ⟨hS' x hx, hlt x hx⟩
    have hc := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at hc
    have hp2 : 2 ≤ p := hS p (Finset.mem_insert_self p S)
    have hcp : (S.card : ℝ) + 2 ≤ p := by
      have : S.card + 2 ≤ p := by omega
      exact_mod_cast this
    have hk : (0:ℝ) ≤ S.card := by positivity
    have hpR : (0:ℝ) < p := by linarith
    have hf : 1 - 1 / ((S.card : ℝ) + 2) ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / ((S.card : ℝ) + 2) := one_div_le_one_div_of_le (by linarith) hcp
      linarith
    have hf0 : 0 ≤ 1 - 1 / ((S.card : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    calc 1 / (((S.card + 1 : ℕ) : ℝ) + 1)
          = (1 - 1 / ((S.card : ℝ) + 2)) * (1 / ((S.card : ℝ) + 1)) := by
            push_cast; field_simp; ring
      _ ≤ (1 - 1 / (p : ℝ)) * ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
          mul_le_mul hf ih' (by positivity) (by linarith)

lemma fact_le_prod (S : Finset ℕ) (hS : ∀ q ∈ S, 2 ≤ q) :
    (S.card + 1).factorial ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hpS : p ∉ S := fun h => lt_irrefl p (hlt p h)
    have hS' : ∀ q ∈ S, 2 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ih' := ih hS'
    rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS]
    have hsub : S ⊆ Finset.Ico 2 p := by
      intro x hx; simp only [Finset.mem_Ico]; exact ⟨hS' x hx, hlt x hx⟩
    have hc := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at hc
    have hp2 : 2 ≤ p := hS p (Finset.mem_insert_self p S)
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih'

/-- the general large-`n` lemma (a quantitative form of Theorem 4.3 of the paper). -/
theorem rep_tail (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : a * b * ((n.primeFactors.card + 1) * 2 ^ n.primeFactors.card + 2) ≤ n) :
    IsRep a b n := by
  set w := n.primeFactors.card with hw
  have : NeZero b := ⟨hb.ne'⟩
  have hab1 : a * b ≤ a * b * ((w + 1) * 2 ^ w + 2) := Nat.le_mul_of_pos_right _ (by positivity)
  have hn0 : 0 < n := by have := Nat.mul_pos ha hb; omega
  set x0 := ((n : ZMod b) * (a : ZMod b)⁻¹).val with hx0
  have hx0b : x0 < b := ZMod.val_lt _
  have hax0 : ((a * x0 : ℕ) : ZMod b) = (n : ZMod b) := by
    push_cast
    rw [hx0, ZMod.natCast_zmod_val, mul_comm (n : ZMod b), ← mul_assoc,
      ZMod.coe_mul_inv_eq_one a hab, one_mul]
  have hmod : (a * x0) % b = n % b := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hax0
  have hle : a * x0 ≤ n := by
    have : a * x0 ≤ a * b := Nat.mul_le_mul_left a hx0b.le
    omega
  have hdvd : b ∣ n - a * x0 := (Nat.modEq_iff_dvd' hle).mp hmod
  set y0 := (n - a * x0) / b with hy0
  have hby0 : b * y0 = n - a * x0 := Nat.mul_div_cancel' hdvd
  set T := y0 / a + 1 with hT
  have hTa : y0 < a * T := Nat.lt_mul_div_succ y0 ha
  have hTn : n < (T + 1) * (a * b) := by
    have h1 : b * y0 < b * (a * T) := Nat.mul_lt_mul_of_pos_left hTa hb
    have h2 : a * x0 < a * b := Nat.mul_lt_mul_of_pos_left hx0b ha
    have h3 : (T + 1) * (a * b) = b * (a * T) + a * b := by ring
    omega
  -- classes
  let c : ∀ q : ℕ, ZMod q := fun q =>
    if q ∣ b then (y0 : ZMod q) * (a : ZMod q)⁻¹ else -(x0 : ZMod q) * (b : ZMod q)⁻¹
  set S := n.primeFactors
  have hS : ∀ q ∈ S, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hsv := sieve S hS c T
  have hpg := prod_ge S (fun q hq => (hS q hq).two_le)
  obtain ⟨hP0, hP1⟩ := prod_bounds S hS
  have hcnt : 0 < cnt S c T := by
    have hTR : ((w + 1) * 2 ^ w + 2 : ℝ) ≤ T := by
      have : (w + 1) * 2 ^ w + 2 ≤ T := by
        by_contra hc
        push Not at hc
        have : (T + 1) * (a * b) ≤ a * b * ((w + 1) * 2 ^ w + 2) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      exact_mod_cast this
    have hw1 : (0:ℝ) < (w : ℝ) + 1 := by positivity
    rw [← hw] at hpg hsv
    have h2w : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
    have : (T : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≥ 2 ^ w + 1 / ((w:ℝ) + 1) := by
      have h5 : (T : ℝ) * (1 / ((w : ℝ) + 1)) ≥ 2 ^ w + 1 / ((w:ℝ) + 1) := by
        rw [ge_iff_le, ← sub_nonneg]
        have : (T : ℝ) * (1 / ((w : ℝ) + 1)) - (2 ^ w + 1 / ((w:ℝ) + 1))
            = (T - (w + 1) * 2 ^ w - 1) / ((w : ℝ) + 1) := by field_simp; ring
        rw [this]
        apply div_nonneg _ hw1.le
        linarith
      have : (T : ℝ) * (1 / ((w : ℝ) + 1)) ≤ (T : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hpg (by positivity)
      linarith
    rw [abs_le] at hsv
    have : (0 : ℝ) < cnt S c T := by
      have : 0 < 1 / ((w:ℝ) + 1) := by positivity
      linarith [hsv.1]
    exact_mod_cast this
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcnt
  simp only [Finset.mem_filter, Finset.mem_range] at ht
  obtain ⟨htT, htc⟩ := ht
  have hat : a * t ≤ y0 := by
    have h' : t < y0 / a + 1 := by rw [← hT]; exact htT
    have : t ≤ y0 / a := by omega
    calc a * t ≤ a * (y0 / a) := Nat.mul_le_mul_left a this
      _ ≤ y0 := Nat.mul_div_le y0 a
  refine ⟨x0 + b * t, y0 - a * t, ?_, ?_⟩
  · by_contra hnc
    obtain ⟨r, hr, hrx, hry⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hrn : r ∣ n := by
      have : n = a * (x0 + b * t) + b * (y0 - a * t) := by
        obtain ⟨u, hu⟩ : ∃ u, y0 = a * t + u := ⟨y0 - a * t, by omega⟩
        rw [hu, Nat.add_sub_cancel_left]
        have : n = a * x0 + b * (a * t + u) := by rw [← hu]; omega
        rw [this]; ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hrx _) (dvd_mul_of_dvd_right hry _)
    have hrS : r ∈ S := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0.ne'⟩
    apply htc r hrS
    have : Fact r.Prime := ⟨hr⟩
    show (t : ZMod r) = (if r ∣ b then (y0 : ZMod r) * (a : ZMod r)⁻¹ else
      -(x0 : ZMod r) * (b : ZMod r)⁻¹)
    split_ifs with hrb
    · have hra : (a : ZMod r) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hra
        have := Nat.dvd_gcd hra hrb
        rw [hab] at this
        exact hr.one_lt.ne' (Nat.dvd_one.mp this)
      rw [eq_mul_inv_iff_mul_eq₀ hra]
      have h0 : ((y0 - a * t : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hry
      rw [Nat.cast_sub hat] at h0
      push_cast at h0
      linear_combination -h0
    · have hrb' : (b : ZMod r) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact hrb
      rw [eq_mul_inv_iff_mul_eq₀ hrb']
      have h0 : ((x0 + b * t : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrx
      push_cast at h0
      linear_combination h0
  · obtain ⟨u, hu⟩ : ∃ u, y0 = a * t + u := ⟨y0 - a * t, by omega⟩
    rw [hu, Nat.add_sub_cancel_left]
    have : n = a * x0 + b * (a * t + u) := by rw [← hu]; omega
    rw [this]; ring

lemma tail_aux (AB K : ℕ) (hK1 : 1 ≤ K) (hK : AB * ((K + 1) * 2 ^ K + 2) ≤ (K + 1).factorial)
    (m : ℕ) (hm : K ≤ m) : AB * ((m + 1) * 2 ^ m + 2) ≤ (m + 1).factorial := by
  induction m, hm using Nat.le_induction with
  | base => exact hK
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    have hm1 : 1 ≤ m := le_trans hK1 hm
    have : (m + 1 + 1) * 2 ^ (m + 1) + 2 ≤ (m + 1 + 1) * ((m + 1) * 2 ^ m + 2) := by
      rw [pow_succ]
      generalize 2 ^ m = P
      have := Nat.mul_le_mul_left ((m + 1 + 1) * P) (show 2 ≤ m + 1 by omega)
      nlinarith
    calc AB * ((m + 1 + 1) * 2 ^ (m + 1) + 2) ≤ AB * ((m + 1 + 1) * ((m + 1) * 2 ^ m + 2)) :=
          Nat.mul_le_mul_left AB this
      _ = (m + 1 + 1) * (AB * ((m + 1) * 2 ^ m + 2)) := by ring
      _ ≤ (m + 1 + 1) * (m + 1).factorial := Nat.mul_le_mul_left _ ih

lemma tail_num (AB K : ℕ) (hK1 : 1 ≤ K) (hK : AB * ((K + 1) * 2 ^ K + 2) ≤ (K + 1).factorial)
    (w n : ℕ) (hf : (w + 1).factorial ≤ n) (hn : AB * ((K + 1) * 2 ^ K + 2) ≤ n) :
    AB * ((w + 1) * 2 ^ w + 2) ≤ n := by
  rcases le_or_gt w K with hwK | hwK
  · refine le_trans (Nat.mul_le_mul_left AB ?_) hn
    have : 2 ^ w ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hwK
    have := Nat.mul_le_mul (show w + 1 ≤ K + 1 by omega) this
    omega
  · exact le_trans (tail_aux AB K hK1 hK w hwK.le) hf

theorem rep_large (a b K : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hK1 : 1 ≤ K)
    (hK : a * b * ((K + 1) * 2 ^ K + 2) ≤ (K + 1).factorial)
    (n : ℕ) (hn : a * b * ((K + 1) * 2 ^ K + 2) ≤ n) : IsRep a b n := by
  apply rep_tail a b n ha hb hab
  apply tail_num (a * b) K hK1 hK _ n _ hn
  have hn0 : 0 < n := by
    have : 0 < a * b * ((K + 1) * 2 ^ K + 2) := by positivity
    omega
  calc (n.primeFactors.card + 1).factorial ≤ ∏ p ∈ n.primeFactors, p :=
        fact_le_prod _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
    _ ≤ n := Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)

end Sieve

lemma rep_large_5 (n : ℕ) (hn : 5085450470100 ≤ n) : IsRep 1939938 5 n :=
  rep_large 1939938 5 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) n (by norm_num; omega)

lemma rep_large_23 (n : ℕ) (hn : 49710177953436 ≤ n) : IsRep 1939938 23 n :=
  rep_large 1939938 23 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) n (by norm_num; omega)


lemma prime_mem (q : ℕ) (hq : q.Prime) (L : List ℕ) (hL : ∀ r ∈ L, r.Prime) (x : ℕ)
    (hx : x ∣ L.prod ^ 8) (h : q ∣ x) : q ∈ L := by
  have h1 : q ∣ L.prod := hq.dvd_of_dvd_pow (dvd_trans h hx)
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp h1
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL r hr)).mp hqr]
  exact hr

lemma coprime_of_eq (x y n k a : ℕ) (h : n = a * x + k * y) (hc : Nat.Coprime x n) :
    Nat.Coprime x y := by
  by_contra hnc
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  apply Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpx, ?_⟩ hc
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_right hpx _) (dvd_mul_of_dvd_right hpy _)

lemma rep1 (n x : ℕ) (hc : Nat.Coprime x n) (hx : 1939938 * x ≤ n)
    (hmod : (n - 1939938 * x) % 5 = 0) : IsRep 1939938 5 n := by
  have hd : 5 * ((n - 1939938 * x) / 5) = n - 1939938 * x :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have heq : n = 1939938 * x + 5 * ((n - 1939938 * x) / 5) := by omega
  exact ⟨x, (n - 1939938 * x) / 5, coprime_of_eq _ _ n 5 1939938 heq hc, heq⟩

lemma rep5 (m x : ℕ) (hc : Nat.Coprime x m) (hx : 1939938 * x ≤ m)
    (hmod : (m - 1939938 * x) % 5 ≠ 0) : IsRep 1939938 5 (5 * m) := by
  have heq : m = 1939938 * x + 1 * (m - 1939938 * x) := by omega
  have h1 : Nat.Coprime x (m - 1939938 * x) := coprime_of_eq _ _ m 1 1939938 heq hc
  have h2 : Nat.Coprime 5 (m - 1939938 * x) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (fun h => hmod (Nat.mod_eq_zero_of_dvd h))
  refine ⟨5 * x, m - 1939938 * x, Nat.Coprime.mul_left h2 h1, ?_⟩
  omega

lemma lo_le (P lo lo2 n s : ℕ) (hP0 : 0 < P) (hP : P ∣ n) (h5 : n % 5 = s) (hlo : lo ≤ n)
    (k : ℕ) (hk : ∀ i < k, (P * ((lo + P - 1) / P + i)) % 5 ≠ s)
    (hl : P * ((lo + P - 1) / P + k) = lo2) : lo2 ≤ n := by
  obtain ⟨j, rfl⟩ := hP
  have hj : (lo + P - 1) / P ≤ j := by
    rw [Nat.div_le_iff_le_mul_add_pred hP0]
    generalize P * j = u at *
    omega
  by_contra hlt
  push Not at hlt
  rw [← hl] at hlt
  have hjk : j < (lo + P - 1) / P + k := Nat.lt_of_mul_lt_mul_left hlt
  have := hk (j - (lo + P - 1) / P) (by omega)
  rw [show (lo + P - 1) / P + (j - (lo + P - 1) / P) = j by omega] at this
  exact this h5

lemma A11 (n : ℕ) (h5 : n % 5 = 1) (hP : 109655855983506 ∣ n) (hlo : 1726863873756 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  exfalso
  have hlo2 := lo_le 109655855983506 1726863873756 109655855983506 n 1 (by norm_num) hP h5 hlo 0 (by decide) (by norm_num)
  clear hP
  omega

lemma A10 (n : ℕ) (h5 : n % 5 = 1) (hP : 863431936878 ∣ n) (hlo : 32277829416 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 1726863873756 ≤ n := lo_le 863431936878 32277829416 1726863873756 n 1 (by norm_num) hP h5 hlo 1 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 127 n
  · exact rep1 n 127 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [127] (by norm_num) 127 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A11 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A9 (n : ℕ) (h5 : n % 5 = 1) (hP : 8069457354 ∣ n) (hlo : 249570846 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 32277829416 ≤ n := lo_le 8069457354 249570846 32277829416 n 1 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 107 n
  · exact rep1 n 107 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [107] (by norm_num) 107 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A10 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A8 (n : ℕ) (h5 : n % 5 = 1) (hP : 83190282 ∣ n) (hlo : 150239166 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 249570846 ≤ n := lo_le 83190282 150239166 249570846 n 1 (by norm_num) hP h5 hlo 1 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 97 n
  · exact rep1 n 97 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [97] (by norm_num) 97 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A9 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A7 (n : ℕ) (h5 : n % 5 = 1) (hP : 1241646 ∣ n) (hlo : 148918266 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 150239166 ≤ n := lo_le 1241646 148918266 150239166 n 1 (by norm_num) hP h5 hlo 1 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 67 n
  · exact rep1 n 67 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [67] (by norm_num) 67 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A8 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A6 (n : ℕ) (h5 : n % 5 = 1) (hP : 26418 ∣ n) (hlo : 148829016 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148918266 ≤ n := lo_le 26418 148829016 148918266 n 1 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 47 n
  · exact rep1 n 47 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [47] (by norm_num) 47 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A7 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A5 (n : ℕ) (h5 : n % 5 = 1) (hP : 714 ∣ n) (hlo : 148826636 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148829016 ≤ n := lo_le 714 148826636 148829016 n 1 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 37 n
  · exact rep1 n 37 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [37] (by norm_num) 37 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A6 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A4 (n : ℕ) (h5 : n % 5 = 1) (hP : 238 ∣ n) (hlo : 148826216 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826636 ≤ n := lo_le 238 148826216 148826636 n 1 (by norm_num) hP h5 hlo 1 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 27 n
  · exact rep1 n 27 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [3] (by norm_num) 27 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A5 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A3 (n : ℕ) (h5 : n % 5 = 1) (hP : 14 ∣ n) (hlo : 148826206 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826216 ≤ n := lo_le 14 148826206 148826216 n 1 (by norm_num) hP h5 hlo 0 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 17 n
  · exact rep1 n 17 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [17] (by norm_num) 17 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A4 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A2 (n : ℕ) (h5 : n % 5 = 1) (hP : 2 ∣ n) (hlo : 148826206 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826206 ≤ n := lo_le 2 148826206 148826206 n 1 (by norm_num) hP h5 hlo 0 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 7 n
  · exact rep1 n 7 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [7] (by norm_num) 7 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A3 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A1 (n : ℕ) (h5 : n % 5 = 1) (hP : 1 ∣ n) (hlo : 148826203 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826206 ≤ n := lo_le 1 148826203 148826206 n 1 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 2 n
  · exact rep1 n 2 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [2] (by norm_num) 2 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A2 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A22 (n : ℕ) (h5 : n % 5 = 2) (hP : 145449186650418 ∣ n) (hlo : 1046397026262 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  exfalso
  have hlo2 := lo_le 145449186650418 1046397026262 581796746601672 n 2 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  clear hP
  omega

lemma A21 (n : ℕ) (h5 : n % 5 = 2) (hP : 1046397026262 ∣ n) (hlo : 38399890872 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 1046397026262 ≤ n := lo_le 1046397026262 38399890872 1046397026262 n 2 (by norm_num) hP h5 hlo 0 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 139 n
  · exact rep1 n 139 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [139] (by norm_num) 139 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A22 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A20 (n : ℕ) (h5 : n % 5 = 2) (hP : 9599972718 ∣ n) (hlo : 647189172 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 38399890872 ≤ n := lo_le 9599972718 647189172 38399890872 n 2 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 109 n
  · exact rep1 n 109 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [109] (by norm_num) 109 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A21 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A19 (n : ℕ) (h5 : n % 5 = 2) (hP : 107864862 ∣ n) (hlo : 155653092 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 647189172 ≤ n := lo_le 107864862 155653092 647189172 n 2 (by norm_num) hP h5 hlo 4 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 89 n
  · exact rep1 n 89 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [89] (by norm_num) 89 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A20 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A18 (n : ℕ) (h5 : n % 5 = 2) (hP : 1365378 ∣ n) (hlo : 148941912 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 155653092 ≤ n := lo_le 1365378 148941912 155653092 n 2 (by norm_num) hP h5 hlo 4 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 79 n
  · exact rep1 n 79 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [79] (by norm_num) 79 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A19 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A17 (n : ℕ) (h5 : n % 5 = 2) (hP : 23142 ∣ n) (hlo : 148842732 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148941912 ≤ n := lo_le 23142 148842732 148941912 n 2 (by norm_num) hP h5 hlo 4 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 59 n
  · exact rep1 n 59 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [59] (by norm_num) 59 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A18 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A16 (n : ℕ) (h5 : n % 5 = 2) (hP : 3306 ∣ n) (hlo : 148826772 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148842732 ≤ n := lo_le 3306 148826772 148842732 n 2 (by norm_num) hP h5 hlo 4 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 49 n
  · exact rep1 n 49 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [7] (by norm_num) 49 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A17 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A15 (n : ℕ) (h5 : n % 5 = 2) (hP : 114 ∣ n) (hlo : 148826232 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826772 ≤ n := lo_le 114 148826232 148826772 n 2 (by norm_num) hP h5 hlo 4 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 29 n
  · exact rep1 n 29 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [29] (by norm_num) 29 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A16 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A14 (n : ℕ) (h5 : n % 5 = 2) (hP : 6 ∣ n) (hlo : 148826212 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826232 ≤ n := lo_le 6 148826212 148826232 n 2 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 19 n
  · exact rep1 n 19 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [19] (by norm_num) 19 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A15 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A13 (n : ℕ) (h5 : n % 5 = 2) (hP : 2 ∣ n) (hlo : 148826207 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826212 ≤ n := lo_le 2 148826207 148826212 n 2 (by norm_num) hP h5 hlo 2 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 9 n
  · exact rep1 n 9 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [3] (by norm_num) 9 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A14 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A12 (n : ℕ) (h5 : n % 5 = 2) (hP : 1 ∣ n) (hlo : 148826203 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826207 ≤ n := lo_le 1 148826203 148826207 n 2 (by norm_num) hP h5 hlo 4 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 4 n
  · exact rep1 n 4 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [2] (by norm_num) 4 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A13 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A23 (n : ℕ) (h5 : n % 5 = 3) (hP : 1 ∣ n) (hlo : 148826203 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826203 ≤ n := lo_le 1 148826203 148826203 n 3 (by norm_num) hP h5 hlo 0 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 1 n
  · exact rep1 n 1 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [] (by norm_num) 1 (by norm_num) hqx
    simp at hmem

lemma A33 (n : ℕ) (h5 : n % 5 = 4) (hP : 2551555040502 ∣ n) (hlo : 24772379034 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  exfalso
  have hlo2 := lo_le 2551555040502 24772379034 5103110081004 n 4 (by norm_num) hP h5 hlo 1 (by decide) (by norm_num)
  clear hP
  omega

lemma A32 (n : ℕ) (h5 : n % 5 = 4) (hP : 24772379034 ∣ n) (hlo : 895387194 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 24772379034 ≤ n := lo_le 24772379034 895387194 24772379034 n 4 (by norm_num) hP h5 hlo 0 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 103 n
  · exact rep1 n 103 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [103] (by norm_num) 103 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A33 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A31 (n : ℕ) (h5 : n % 5 = 4) (hP : 298462398 ∣ n) (hlo : 159452514 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 895387194 ≤ n := lo_le 298462398 159452514 895387194 n 4 (by norm_num) hP h5 hlo 2 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 83 n
  · exact rep1 n 83 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [83] (by norm_num) 83 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A32 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A30 (n : ℕ) (h5 : n % 5 = 4) (hP : 4088526 ∣ n) (hlo : 149038344 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 159452514 ≤ n := lo_le 4088526 149038344 159452514 n 4 (by norm_num) hP h5 hlo 2 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 73 n
  · exact rep1 n 73 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [73] (by norm_num) 73 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A31 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A29 (n : ℕ) (h5 : n % 5 = 4) (hP : 77142 ∣ n) (hlo : 148832034 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 149038344 ≤ n := lo_le 77142 148832034 149038344 n 4 (by norm_num) hP h5 hlo 2 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 53 n
  · exact rep1 n 53 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [53] (by norm_num) 53 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A30 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A28 (n : ℕ) (h5 : n % 5 = 4) (hP : 1794 ∣ n) (hlo : 148826574 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148832034 ≤ n := lo_le 1794 148826574 148832034 n 4 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 43 n
  · exact rep1 n 43 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [43] (by norm_num) 43 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A29 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A27 (n : ℕ) (h5 : n % 5 = 4) (hP : 78 ∣ n) (hlo : 148826214 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826574 ≤ n := lo_le 78 148826214 148826574 n 4 (by norm_num) hP h5 hlo 4 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 23 n
  · exact rep1 n 23 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [23] (by norm_num) 23 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A28 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A26 (n : ℕ) (h5 : n % 5 = 4) (hP : 6 ∣ n) (hlo : 148826214 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826214 ≤ n := lo_le 6 148826214 148826214 n 4 (by norm_num) hP h5 hlo 0 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 13 n
  · exact rep1 n 13 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [13] (by norm_num) 13 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A27 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A25 (n : ℕ) (h5 : n % 5 = 4) (hP : 3 ∣ n) (hlo : 148826204 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826214 ≤ n := lo_le 3 148826204 148826214 n 4 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 8 n
  · exact rep1 n 8 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [2] (by norm_num) 8 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A26 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma A24 (n : ℕ) (h5 : n % 5 = 4) (hP : 1 ∣ n) (hlo : 148826203 ≤ n) (hhi : n < 5085450470100) :
    IsRep 1939938 5 n := by
  have hlo2 : 148826204 ≤ n := lo_le 1 148826203 148826204 n 4 (by norm_num) hP h5 hlo 1 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 3 n
  · exact rep1 n 3 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [3] (by norm_num) 3 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact A25 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma B34 (n : ℕ) (h5 : n % 5 = 0) (hP : 1 ∣ n) (hlo : 29765241 ≤ n) (hhi : n < 1017090094021) :
    IsRep 1939938 5 (5 * n) := by
  have hlo2 : 29765245 ≤ n := lo_le 1 29765241 29765245 n 0 (by norm_num) hP h5 hlo 4 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 1 n
  · exact rep5 n 1 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [] (by norm_num) 1 (by norm_num) hqx
    simp at hmem

lemma B35 (n : ℕ) (h5 : n % 5 = 1) (hP : 1 ∣ n) (hlo : 29765241 ≤ n) (hhi : n < 1017090094021) :
    IsRep 1939938 5 (5 * n) := by
  have hlo2 : 29765241 ≤ n := lo_le 1 29765241 29765241 n 1 (by norm_num) hP h5 hlo 0 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 1 n
  · exact rep5 n 1 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [] (by norm_num) 1 (by norm_num) hqx
    simp at hmem

lemma B36 (n : ℕ) (h5 : n % 5 = 2) (hP : 1 ∣ n) (hlo : 29765241 ≤ n) (hhi : n < 1017090094021) :
    IsRep 1939938 5 (5 * n) := by
  have hlo2 : 29765242 ≤ n := lo_le 1 29765241 29765242 n 2 (by norm_num) hP h5 hlo 1 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 1 n
  · exact rep5 n 1 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [] (by norm_num) 1 (by norm_num) hqx
    simp at hmem

lemma B40 (n : ℕ) (h5 : n % 5 = 3) (hP : 30 ∣ n) (hlo : 29765268 ≤ n) (hhi : n < 1017090094021) :
    IsRep 1939938 5 (5 * n) := by
  exfalso
  have h5' : 5 ∣ n := dvd_trans (by norm_num) hP
  clear hP
  omega

lemma B39 (n : ℕ) (h5 : n % 5 = 3) (hP : 6 ∣ n) (hlo : 29765248 ≤ n) (hhi : n < 1017090094021) :
    IsRep 1939938 5 (5 * n) := by
  have hlo2 : 29765268 ≤ n := lo_le 6 29765248 29765268 n 3 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 5 n
  · exact rep5 n 5 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [5] (by norm_num) 5 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact B40 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma B38 (n : ℕ) (h5 : n % 5 = 3) (hP : 2 ∣ n) (hlo : 29765243 ≤ n) (hhi : n < 1017090094021) :
    IsRep 1939938 5 (5 * n) := by
  have hlo2 : 29765248 ≤ n := lo_le 2 29765243 29765248 n 3 (by norm_num) hP h5 hlo 2 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 3 n
  · exact rep5 n 3 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [3] (by norm_num) 3 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact B39 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma B37 (n : ℕ) (h5 : n % 5 = 3) (hP : 1 ∣ n) (hlo : 29765241 ≤ n) (hhi : n < 1017090094021) :
    IsRep 1939938 5 (5 * n) := by
  have hlo2 : 29765243 ≤ n := lo_le 1 29765241 29765243 n 3 (by norm_num) hP h5 hlo 2 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 2 n
  · exact rep5 n 2 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [2] (by norm_num) 2 (by norm_num) hqx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact B38 n h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hP hqn) hlo2 hhi

lemma B41 (n : ℕ) (h5 : n % 5 = 4) (hP : 1 ∣ n) (hlo : 29765241 ≤ n) (hhi : n < 1017090094021) :
    IsRep 1939938 5 (5 * n) := by
  have hlo2 : 29765244 ≤ n := lo_le 1 29765241 29765244 n 4 (by norm_num) hP h5 hlo 3 (by decide) (by norm_num)
  by_cases hc : Nat.Coprime 1 n
  · exact rep5 n 1 hc (by clear hP; omega) (by clear hP; omega)
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := prime_mem q hq [] (by norm_num) 1 (by norm_num) hqx
    simp at hmem

lemma rep_mid (n : ℕ) (h1 : 148826203 ≤ n) (h2 : n < 5085450470100) : IsRep 1939938 5 n := by
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h
  · obtain ⟨m, rfl⟩ : 5 ∣ n := Nat.dvd_of_mod_eq_zero h
    have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hm with hm | hm | hm | hm | hm
    · exact B34 m hm (one_dvd m) (by omega) (by omega)
    · exact B35 m hm (one_dvd m) (by omega) (by omega)
    · exact B36 m hm (one_dvd m) (by omega) (by omega)
    · exact B37 m hm (one_dvd m) (by omega) (by omega)
    · exact B41 m hm (one_dvd m) (by omega) (by omega)
  · exact A1 n h (one_dvd n) h1 h2
  · exact A12 n h (one_dvd n) h1 h2
  · exact A23 n h (one_dvd n) h1 h2
  · exact A24 n h (one_dvd n) h1 h2

lemma bad_check : ∀ x < 462, (895859370 - 1939938 * x) % 23 = 0 →
    1939938 * x ≤ 895859370 → Nat.gcd x ((895859370 - 1939938 * x) / 23) ≠ 1 := by
  decide +kernel

lemma not_rep_23 : ¬ IsRep 1939938 23 895859370 := by
  rintro ⟨x, y, hxy, h⟩
  have hx : x < 462 := by
    by_contra hc; push Not at hc; linarith
  have hsub : 895859370 - 1939938 * x = 23 * y := by rw [h]; simp
  have h1 : (895859370 - 1939938 * x) % 23 = 0 := by rw [hsub]; simp
  have h2 : 1939938 * x ≤ 895859370 := by linarith
  have h3 : (895859370 - 1939938 * x) / 23 = y := by rw [hsub]; simp
  have := bad_check x hx h1 h2
  rw [h3] at this
  exact this hxy

lemma not_rep_5 : ¬ IsRep 1939938 5 148826202 := by
  rintro ⟨x, y, hxy, h⟩
  have hx : x < 77 := by
    by_contra hc; push Not at hc; linarith
  have key : ∀ x < 77, (148826202 - 1939938 * x) % 5 = 0 →
      1939938 * x ≤ 148826202 → Nat.gcd x ((148826202 - 1939938 * x) / 5) ≠ 1 := by
    decide +kernel
  have hsub : 148826202 - 1939938 * x = 5 * y := by rw [h]; simp
  have h1 : (148826202 - 1939938 * x) % 5 = 0 := by rw [hsub]; simp
  have h2 : 1939938 * x ≤ 148826202 := by linarith
  have h3 : (148826202 - 1939938 * x) / 5 = y := by rw [hsub]; simp
  have := key x hx h1 h2
  rw [h3] at this
  exact this hxy

lemma c_val : c 1939938 5 = 23 := by
  unfold c
  apply le_antisymm
  · exact Nat.sInf_le (show (5:ℕ) < 23 ∧ Nat.Coprime 23 1939938 from ⟨by norm_num, by decide +kernel⟩)
  · apply le_csInf ⟨23, (show (5:ℕ) < 23 ∧ Nat.Coprime 23 1939938 from ⟨by norm_num, by decide +kernel⟩)⟩
    rintro m ⟨hm, hcop⟩
    by_contra hlt
    push Not at hlt
    have key : ∀ k < 23, 5 < k → Nat.gcd k 1939938 ≠ 1 := by decide +kernel
    exact key m hlt hm hcop

lemma rep_all_5 : ∀ n, 148826202 < n → IsRep 1939938 5 n := by
  intro n hn
  by_cases h : n < 5085450470100
  · exact rep_mid n (by omega) h
  · exact rep_large_5 n (by omega)

lemma rep_large_23' : ∃ N, ∀ n, N < n → IsRep 1939938 23 n :=
  ⟨49710177953436, fun n hn => rep_large_23 n hn.le⟩

lemma g5_le : g 1939938 5 ≤ 148826202 := by
  unfold g
  apply csSup_le'
  intro n hn
  by_contra h
  push Not at h
  exact hn (rep_all_5 n h)

lemma g23_ge : 895859370 ≤ g 1939938 23 := by
  obtain ⟨N, hN⟩ := rep_large_23'
  unfold g
  apply le_csSup
  · refine ⟨N, ?_⟩
    intro n hn
    by_contra h
    push Not at h
    exact hn (hN n h)
  · exact not_rep_23

theorem solution : ¬ Statement := by
  intro hS
  have h := hS 1939938 5 (by norm_num) (by norm_num) (by decide +kernel)
  rw [c_val] at h
  have h5 := g5_le
  have h23 := g23_ge
  have hpos : (0 : ℚ) < (g 1939938 5 : ℚ) := by
    have : 0 < g 1939938 5 := by
      unfold g
      by_contra h0
      push Not at h0
      have : (1 : ℕ) ≤ sSup {n : ℕ | ¬ IsRep 1939938 5 n} := by
        apply le_csSup
        · refine ⟨148826202, ?_⟩
          intro n hn
          by_contra h
          push Not at h
          exact hn (rep_all_5 n h)
        · rintro ⟨x, y, hxy, h⟩
          rcases Nat.eq_zero_or_pos x with rfl | hx
          · omega
          · linarith
      omega
    exact_mod_cast this
  rw [div_le_iff₀ hpos] at h
  have : (895859370 : ℚ) ≤ 5 * 148826202 := by
    calc (895859370 : ℚ) ≤ (g 1939938 23 : ℚ) := by exact_mod_cast h23
      _ ≤ 5 * (g 1939938 5 : ℚ) := h
      _ ≤ 5 * 148826202 := by
        have : (g 1939938 5 : ℚ) ≤ 148826202 := by exact_mod_cast h5
        linarith
  norm_num at this

end Swarm
