import Mathlib
namespace Swarm

/-- Signs of four vertices of the cube forming a regular tetrahedron. -/
def sg : Fin 4 → Fin 3 → ℤ := ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- The 14 sign patterns of a vector of `ℝ³`, up to a global sign. -/
def T : Fin 14 → Fin 3 → ℤ := ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![0,1,1], ![0,1,-1],
  ![1,0,1], ![1,0,-1], ![1,1,0], ![1,-1,0], ![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- Pattern `r` is nonzero and compatible with the sign vector `sg j`. -/
def act (r : Fin 14) (j : Fin 4) : Bool :=
  decide (r ≠ 0) && (decide (∀ k, 0 ≤ sg j k * T r k) || decide (∀ k, sg j k * T r k ≤ 0))

/-- Pattern `r` is active at `j` and has nonzero coordinate `k`. -/
def cv (r : Fin 14) (j : Fin 4) (k : Fin 3) : Bool := act r j && decide (T r k ≠ 0)

set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 1000

def Cover (r : Fin 4 → Fin 14) : Prop := ∀ j k, ∃ i, cv (r i) j k = true
instance (r : Fin 4 → Fin 14) : Decidable (Cover r ) := by unfold Cover; infer_instance
def Only (r : Fin 4 → Fin 14) (j : Fin 4) (k : Fin 3) (i : Fin 4) : Prop :=
  ∀ i', i' ≠ i → cv (r i') j k = false
instance (r : Fin 4 → Fin 14) (j : Fin 4) (k : Fin 3) (i : Fin 4) : Decidable (Only r j k i) := by unfold Only; infer_instance
def Single (r : Fin 4 → Fin 14) (i : Fin 4) (l m : Fin 3) : Prop :=
  ∃ j, Only r j l i ∧ Only r j m i
instance (r : Fin 4 → Fin 14) (i : Fin 4) (l m : Fin 3) : Decidable (Single r i l m) := by unfold Single; infer_instance
def Dbl (r : Fin 4 → Fin 14) (i : Fin 4) (l : Fin 3) (q : Fin 4) (k : Fin 3) : Prop :=
  ∃ j, Only r j l i ∧ Only r j k q ∧ ∀ i', i' ≠ i → i' ≠ q → act (r i') j = false
instance (r : Fin 4 → Fin 14) (i : Fin 4) (l : Fin 3) (q : Fin 4) (k : Fin 3) : Decidable (Dbl r i l q k) := by unfold Dbl; infer_instance
def Vert (r : Fin 4 → Fin 14) (i : Fin 4) (k : Fin 3) : Prop :=
  r i ≠ 0 ∧ ∀ q, q ≠ k → T (r i) q = 0
instance (r : Fin 4 → Fin 14) (i : Fin 4) (k : Fin 3) : Decidable (Vert r i k) := by unfold Vert; infer_instance
def Zer (r : Fin 4 → Fin 14) (i : Fin 4) (k : Fin 3) : Prop := r i ≠ 0 ∧ T (r i) k = 0
instance (r : Fin 4 → Fin 14) (i : Fin 4) (k : Fin 3) : Decidable (Zer r i k) := by unfold Zer; infer_instance

def CDep (r : Fin 4 → Fin 14) : Prop := ∃ i4 k, ∀ i, i ≠ i4 → Zer r i k
instance (r : Fin 4 → Fin 14) : Decidable (CDep r ) := by unfold CDep; infer_instance
def CA (r : Fin 4 → Fin 14) : Prop :=
  ∃ i0 i1, i1 ≠ i0 ∧ ∃ i2, i2 ≠ i0 ∧ i2 ≠ i1 ∧ Vert r i0 0 ∧ Vert r i1 1 ∧ Vert r i2 2
instance (r : Fin 4 → Fin 14) : Decidable (CA r ) := by unfold CA; infer_instance
def CE (r : Fin 4 → Fin 14) : Prop := ∀ i, Single r i 0 1 ∧ Single r i 1 2
instance (r : Fin 4 → Fin 14) : Decidable (CE r ) := by unfold CE; infer_instance
def CB (r : Fin 4 → Fin 14) : Prop :=
  ∃ l m, l < m ∧ ∃ i1, Single r i1 l m ∧ ∀ i, i ≠ i1 →
    (Zer r i l ∧ Zer r i m) ∨ (Single r i l m ∧
      T (r i) l * T (r i) m = - (T (r i1) l * T (r i1) m))
instance (r : Fin 4 → Fin 14) : Decidable (CB r ) := by unfold CB; infer_instance
def CC (r : Fin 4 → Fin 14) : Prop :=
  ∃ k l m, l < m ∧ k ≠ l ∧ k ≠ m ∧ ∃ i0, Vert r i0 k ∧ ∃ i1, i1 ≠ i0 ∧ Zer r i1 k ∧ Single r i1 l m ∧
    ∃ i2, i2 ≠ i0 ∧ i2 ≠ i1 ∧ Zer r i2 k ∧ Single r i2 l m ∧
      T (r i1) l * T (r i1) m = - (T (r i2) l * T (r i2) m)
instance (r : Fin 4 → Fin 14) : Decidable (CC r ) := by unfold CC; infer_instance
def CG (r : Fin 4 → Fin 14) : Prop :=
  ∃ k l, k ≠ l ∧ ∃ i1, Zer r i1 k ∧ ∃ i2, i2 ≠ i1 ∧ Zer r i2 k ∧ ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧
    Zer r i3 l ∧ ∃ i4, i4 ≠ i1 ∧ i4 ≠ i2 ∧ i4 ≠ i3 ∧ Zer r i4 l ∧
      Dbl r i1 l i3 k ∧ Dbl r i2 l i3 k ∧ Dbl r i1 l i4 k
instance (r : Fin 4 → Fin 14) : Decidable (CG r ) := by unfold CG; infer_instance
def CF (r : Fin 4 → Fin 14) : Prop :=
  ∃ i1, Zer r i1 0 ∧ ∃ i2, i2 ≠ i1 ∧ Zer r i2 1 ∧ ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ Zer r i3 2 ∧
    Dbl r i1 1 i2 0 ∧ Dbl r i1 2 i3 0 ∧ Dbl r i2 2 i3 1
instance (r : Fin 4 → Fin 14) : Decidable (CF r ) := by unfold CF; infer_instance

/-- `mask r` has bit `3 * j + k` set iff `cv r j k`. -/
def mask : Fin 14 → ℕ := ![0, 585, 1170, 2340, 54, 3456, 325, 2600, 1539, 216, 7, 56, 448, 3584]

lemma mask_spec : ∀ (r : Fin 14) (j : Fin 4) (k : Fin 3),
    (mask r).testBit (3 * j.val + k.val) = cv r j k := by decide +kernel

lemma cover_mask (r : Fin 4 → Fin 14) (h : Cover r) :
    mask (r 0) ||| mask (r 1) ||| mask (r 2) ||| mask (r 3) = 4095 := by
  have hb : ∀ r, mask r < 2 ^ 12 := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 12
  · have h1 : (4095 : ℕ).testBit n = true := by interval_cases n <;> decide
    rw [h1]
    obtain ⟨i, hi⟩ := h ⟨n / 3, by omega⟩ ⟨n % 3, by omega⟩
    have h2 := mask_spec (r i) ⟨n / 3, by omega⟩ ⟨n % 3, by omega⟩
    rw [hi] at h2
    have h3 : 3 * (n / 3) + n % 3 = n := by omega
    simp only [h3] at h2
    simp only [Nat.testBit_or, Bool.or_eq_true]
    fin_cases i <;> simp_all
  · have h0 : ∀ m, m < 2 ^ 12 → m.testBit n = false := fun m hm =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp only [Nat.testBit_or, h0 _ (hb _), h0 4095 (by norm_num), Bool.or_false]

def Cls (r : Fin 4 → Fin 14) : Prop :=
  CDep r ∨ CA r ∨ CE r ∨ CB r ∨ CC r ∨ CG r ∨ CF r
instance (r : Fin 4 → Fin 14) : Decidable (Cls r) := by unfold Cls; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma combi0 : ∀ r0 r1 r2 r3 : Fin 14,
    mask r0 ||| mask r1 ||| mask r2 ||| mask r3 = 4095 → Cls ![r0,r1,r2,r3] := by
  decide +kernel

lemma combi (r : Fin 4 → Fin 14) (h : Cover r) : Cls r := by
  have := combi0 (r 0) (r 1) (r 2) (r 3) (cover_mask r h)
  have e : ![r 0, r 1, r 2, r 3] = r := by
    funext i; fin_cases i <;> rfl
  rwa [e] at this


/-! ### The real-algebraic core -/

lemma T_sq : ∀ (r : Fin 14) (k : Fin 3), T r k = 0 ∨ T r k * T r k = 1 := by decide +kernel

lemma patt_fin : ∀ e0 e1 e2 : SignType, ∃ r : Fin 14,
    (∀ k, ((![e0, e1, e2] k : SignType) : ℤ) = T r k) ∨
    (∀ k, ((![e0, e1, e2] k : SignType) : ℤ) = - T r k) := by decide +kernel

lemma patt (x : Fin 3 → ℝ) : ∃ r : Fin 14, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (∀ k, x k = s * (T r k : ℝ) * |x k|) ∧ ∀ k, T r k = 0 ↔ x k = 0 := by
  obtain ⟨r, hr⟩ := patt_fin (SignType.sign (x 0)) (SignType.sign (x 1)) (SignType.sign (x 2))
  have e : ∀ k, ![SignType.sign (x 0), SignType.sign (x 1), SignType.sign (x 2)] k
      = SignType.sign (x k) := by intro k; fin_cases k <;> rfl
  have hx : ∀ k, (((SignType.sign (x k) : SignType) : ℤ) : ℝ) * |x k| = x k := by
    intro k
    have := sign_mul_abs (x k)
    rcases lt_trichotomy (x k) 0 with h | h | h
    · simp [sign_neg h, abs_of_neg h]
    · simp [h]
    · simp [sign_pos h, abs_of_pos h]
  have h0 : ∀ k, ((SignType.sign (x k) : SignType) : ℤ) = 0 ↔ x k = 0 := by
    intro k
    rcases lt_trichotomy (x k) 0 with h | h | h
    · simp [sign_neg h, h.ne]
    · simp [h]
    · simp [sign_pos h, h.ne']
  rcases hr with hr | hr
  · refine ⟨r, 1, Or.inl rfl, fun k => ?_, fun k => ?_⟩
    · have := hr k; rw [e] at this; have h2 := hx k; rw [this] at h2; linarith
    · have := hr k; rw [e] at this; rw [← this]; exact h0 k
  · refine ⟨r, -1, Or.inr rfl, fun k => ?_, fun k => ?_⟩
    · have := hr k; rw [e] at this; have h2 := hx k; rw [this] at h2; push_cast at h2; linarith
    · have := hr k; rw [e] at this; rw [← h0 k, this]; simp

lemma sum4 (f : Fin 4 → ℝ) : ∀ i0 i1 i2 i3 : Fin 4, i1 ≠ i0 → i2 ≠ i0 → i2 ≠ i1 → i3 ≠ i0 →
    i3 ≠ i1 → i3 ≠ i2 → ∑ i, f i = f i0 + f i1 + f i2 + f i3 := by
  intro i0 i1 i2 i3 h1 h2 h3 h4 h5 h6
  have hu : (Finset.univ : Finset (Fin 4)) = {i0, i1, i2, i3} := by
    revert i0 i1 i2 i3; decide
  rw [hu, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [h6.symm]
  · simp [h3.symm, h5.symm]
  · simp [h1.symm, h2.symm, h4.symm]

lemma fourth : ∀ i0 i1 i2 : Fin 4, ∃ i3, i3 ≠ i0 ∧ i3 ≠ i1 ∧ i3 ≠ i2 := by decide

lemma sg_vals : ∀ j k, sg j k = 1 ∨ sg j k = -1 := by decide

/-- coefficients of the linear relation -/
def cf : Fin 4 → ℝ := ![2, 2, 2, -1]

lemma cf_abs (i : Fin 4) : |cf i| = if i = 3 then 1 else 2 := by
  fin_cases i <;> simp [cf]

lemma cf_ge (i : Fin 4) : 1 ≤ |cf i| := by rw [cf_abs]; split_ifs <;> norm_num
lemma cf_le (i : Fin 4) : |cf i| ≤ 2 := by rw [cf_abs]; split_ifs <;> norm_num
lemma cf_ne (i : Fin 4) : cf i ≠ 0 := by
  intro h; have := cf_ge i; rw [h] at this; norm_num at this

lemma harm {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (h : P + Q = 3 * P * Q) : 1 / P + 1 / Q = 3 := by
  field_simp; linarith

lemma harm4 {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (h : P + Q = 1) : 4 ≤ 1 / P + 1 / Q := by
  have : 1 / P + 1 / Q = 1 / (P * Q) := by field_simp; linarith
  rw [this, le_div_iff₀ (mul_pos hP hQ)]
  nlinarith [sq_nonneg (P - Q)]

/-- There are no four points `g i` of the octahedron, tied by the relation
`g 3 = 2 (g 0 + g 1 + g 2)`, whose symmetric hull contains the centres of all facets. -/
theorem core (g : Fin 4 → Fin 3 → ℝ) (a : Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ i, ∑ k, |g i k| ≤ 1) (h2 : ∀ j, ∑ i, |a j i| ≤ 1)
    (h3 : ∀ j k, ∑ i, a j i * g i k = (sg j k : ℝ) / 3)
    (hc : ∀ k, ∑ i, cf i * g i k = 0) : False := by
  have sgsq : ∀ j k, (sg j k : ℝ) * sg j k = 1 := by
    intro j k; rcases sg_vals j k with h | h <;> rw [h] <;> norm_num
  have sgabs : ∀ j k, |(sg j k : ℝ)| = 1 := by
    intro j k; rcases sg_vals j k with h | h <;> rw [h] <;> norm_num
  have tn : ∀ j i k, a j i * sg j k * g i k ≤ |a j i| * |g i k| := by
    intro j i k
    calc a j i * sg j k * g i k ≤ |a j i * sg j k * g i k| := le_abs_self _
      _ = _ := by rw [abs_mul, abs_mul, sgabs, mul_one]
  have tot : ∀ j, ∑ i, ∑ k, a j i * sg j k * g i k = 1 := by
    intro j
    rw [Finset.sum_comm]
    have : ∀ k, ∑ i, a j i * sg j k * g i k = 1 / 3 := by
      intro k
      calc ∑ i, a j i * sg j k * g i k = sg j k * ∑ i, a j i * g i k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 1 / 3 := by rw [h3]; linear_combination (1/3) * sgsq j k
    simp [this]
  have key : ∀ j, (∑ i, |a j i| * (1 - ∑ k, |g i k|)) +
      (∑ i, ∑ k, (|a j i| * |g i k| - a j i * sg j k * g i k)) + (1 - ∑ i, |a j i|) = 0 := by
    intro j
    have := tot j
    simp only [Finset.sum_sub_distrib, mul_sub, mul_one, Finset.mul_sum] at this ⊢
    linarith
  have p1 : ∀ j i, 0 ≤ |a j i| * (1 - ∑ k, |g i k|) := fun j i =>
    mul_nonneg (abs_nonneg _) (by linarith [h1 i])
  have p2 : ∀ j i, 0 ≤ ∑ k, (|a j i| * |g i k| - a j i * sg j k * g i k) := fun j i =>
    Finset.sum_nonneg (fun k _ => by linarith [tn j i k])
  have f1 : ∀ j, ∑ i, |a j i| = 1 := by
    intro j
    have A := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p1 j i)
    have B := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p2 j i)
    linarith [key j, h2 j]
  have f3 : ∀ j i, |a j i| * (1 - ∑ k, |g i k|) = 0 := by
    intro j i
    have A := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p1 j i)
    have B := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p2 j i)
    have C : ∑ i, |a j i| * (1 - ∑ k, |g i k|) = 0 := by linarith [key j, h2 j]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p1 j i)).1 C i (Finset.mem_univ _)
  have f2 : ∀ j i k, a j i * sg j k * g i k = |a j i| * |g i k| := by
    intro j i k
    have A := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p1 j i)
    have B := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p2 j i)
    have C : ∑ i, ∑ k, (|a j i| * |g i k| - a j i * sg j k * g i k) = 0 := by
      linarith [key j, h2 j]
    have E := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p2 j i)).1 C i (Finset.mem_univ _)
    have F := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => by linarith [tn j i k])).1 E k (Finset.mem_univ _)
    linarith
  have f4 : ∀ j k, ∑ i, |a j i| * |g i k| = 1 / 3 := by
    intro j k
    calc ∑ i, |a j i| * |g i k| = sg j k * ∑ i, a j i * g i k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [← f2]; ring)
      _ = 1 / 3 := by rw [h3]; linear_combination (1/3) * sgsq j k
  have hr : ∀ i, ∃ r : Fin 14, (r = 0 → ∑ k, |g i k| ≠ 1) ∧ (r ≠ 0 → ∑ k, |g i k| = 1 ∧
      (∀ k, T r k = 0 ↔ g i k = 0) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ k, g i k = s * (T r k : ℝ) * |g i k|) := by
    intro i
    by_cases hu : ∑ k, |g i k| = 1
    · obtain ⟨r, s, hs, hs1, hs2⟩ := patt (g i)
      refine ⟨r, fun h0 => ?_, fun _ => ⟨hu, hs2, s, hs, hs1⟩⟩
      exfalso
      have : ∀ k, g i k = 0 := fun k => (hs2 k).1 (by rw [h0]; revert k; decide)
      simp [this] at hu
    · exact ⟨0, fun _ => hu, fun h => absurd rfl h⟩
  choose r r0 r1 using hr
  have act_of : ∀ j i, a j i ≠ 0 → act (r i) j = true := by
    intro j i ha
    have hu : ∑ k, |g i k| = 1 := by
      rcases mul_eq_zero.1 (f3 j i) with h | h
      · exact absurd (abs_eq_zero.1 h) ha
      · linarith
    have hne : r i ≠ 0 := fun h => r0 i h hu
    obtain ⟨-, hz, s, hs, hsk⟩ := r1 i hne
    have hq : ∀ k, 0 ≤ (a j i * s) * ((sg j k : ℝ) * T (r i) k) := by
      intro k
      by_cases hg : g i k = 0
      · have := (hz k).2 hg; simp [this]
      · have hp : 0 < |g i k| := abs_pos.2 hg
        have e1 : (a j i * s) * ((sg j k : ℝ) * T (r i) k) * |g i k| = |a j i| * |g i k| := by
          rw [← f2 j i k]; conv_rhs => rw [hsk k]
          ring
        have := mul_right_cancel₀ hp.ne' e1
        rw [this]; exact abs_nonneg _
    have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
    unfold act
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (mul_ne_zero ha hs0) with h | h
    · right; intro k
      have := nonpos_of_mul_nonneg_right (hq k) h
      exact_mod_cast this
    · left; intro k
      have := nonneg_of_mul_nonneg_right (hq k) h
      exact_mod_cast this
  have act_ne : ∀ j i, act (r i) j = true → r i ≠ 0 := by
    intro j i h; unfold act at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  have zero_of : ∀ j i k, cv (r i) j k = false → |a j i| * |g i k| = 0 := by
    intro j i k h
    by_cases ha : a j i = 0
    · simp [ha]
    · have h5 := act_of j i ha
      unfold cv at h
      rw [h5] at h
      simp only [Bool.true_and, decide_eq_false_iff_not, not_not] at h
      rw [((r1 i (act_ne j i h5)).2.1 k).1 h]; simp
  have hcover : Cover r := by
    intro j k
    by_contra hcon
    push_neg at hcon
    have : ∑ i, |a j i| * |g i k| = 0 := Finset.sum_eq_zero (fun i _ =>
      zero_of j i k (by simpa using hcon i))
    rw [f4] at this; norm_num at this
  have only_eq : ∀ j k i, Only r j k i → |a j i| * |g i k| = 1 / 3 := by
    intro j k i h
    rw [← f4 j k]; symm
    exact Finset.sum_eq_single i (fun i' _ hi' => zero_of j i' k (h i' hi'))
      (fun h => absurd (Finset.mem_univ _) h)
  have ne_of : ∀ j i k, |a j i| * |g i k| = 1 / 3 → a j i ≠ 0 ∧ 0 < |g i k| := by
    intro j i k h
    constructor
    · intro h0; rw [h0] at h; norm_num at h
    · rcases (abs_nonneg (g i k)).eq_or_lt with h0 | h0
      · rw [← h0] at h; norm_num at h
      · exact h0
  have single_eq : ∀ i l m, Single r i l m → |g i l| = |g i m| ∧ 0 < |g i l| ∧ r i ≠ 0 := by
    rintro i l m ⟨j, hl, hm⟩
    have el := only_eq j l i hl
    have em := only_eq j m i hm
    obtain ⟨ha, hp⟩ := ne_of j i l el
    exact ⟨mul_left_cancel₀ (abs_ne_zero.2 ha) (el.trans em.symm), hp,
      act_ne j i (act_of j i ha)⟩
  have single_sgn : ∀ i l m, Single r i l m →
      g i m = ((T (r i) l * T (r i) m : ℤ) : ℝ) * g i l ∧
      ((T (r i) l * T (r i) m : ℤ) : ℝ) * ((T (r i) l * T (r i) m : ℤ) : ℝ) = 1 := by
    intro i l m h
    obtain ⟨e, hp, hne⟩ := single_eq i l m h
    obtain ⟨-, hz, s, hs, hsk⟩ := r1 i hne
    have hTl : ((T (r i) l : ℤ) : ℝ) * (T (r i) l : ℤ) = 1 := by
      rcases T_sq (r i) l with h | h
      · exact absurd ((hz l).1 h) (abs_pos.1 hp)
      · exact_mod_cast h
    have hTm : ((T (r i) m : ℤ) : ℝ) * (T (r i) m : ℤ) = 1 := by
      rcases T_sq (r i) m with h | h
      · exact absurd ((hz m).1 h) (abs_pos.1 (e ▸ hp))
      · exact_mod_cast h
    push_cast
    constructor
    · have hl := hsk l
      have hm := hsk m
      rw [← e] at hm
      calc g i m = s * (T (r i) m : ℝ) * |g i l| := hm
        _ = ((T (r i) l : ℝ) * T (r i) m) * (s * (T (r i) l : ℝ) * |g i l|) := by
            linear_combination (-(s * (T (r i) m : ℝ) * |g i l|)) * hTl
        _ = _ := by rw [← hl]
    · linear_combination (T (r i) m : ℝ) * (T (r i) m : ℝ) * hTl + hTm
  have dbl_eq : ∀ i l q k, q ≠ i → Dbl r i l q k →
      0 < |g i l| ∧ 0 < |g q k| ∧ 1 / |g i l| + 1 / |g q k| = 3 := by
    rintro i l q k hq ⟨j, hl, hk, ho⟩
    have el := only_eq j l i hl
    have ek := only_eq j k q hk
    have s2 : ∑ i', |a j i'| = |a j i| + |a j q| :=
      Finset.sum_eq_add i q hq.symm (fun i' _ hi' => by
        by_contra h0
        have := act_of j i' (abs_ne_zero.1 h0)
        rw [ho i' hi'.1 hi'.2] at this; exact absurd this (by simp))
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
    rw [f1] at s2
    have pl := (ne_of j i l el).2
    have pk := (ne_of j q k ek).2
    refine ⟨pl, pk, ?_⟩
    have e1 : 1 / |g i l| = 3 * |a j i| := by field_simp; linarith
    have e2 : 1 / |g q k| = 3 * |a j q| := by field_simp; linarith
    rw [e1, e2]; linarith
  have zer : ∀ i k, Zer r i k → g i k = 0 := fun i k h => ((r1 i h.1).2.1 k).1 h.2
  have one : ∀ i, r i ≠ 0 → |g i 0| + |g i 1| + |g i 2| = 1 := by
    intro i h; have := (r1 i h).1; rwa [Fin.sum_univ_three] at this
  have vert : ∀ i k, Vert r i k → |g i k| = 1 ∧ ∀ q, q ≠ k → g i q = 0 := by
    intro i k h
    have hz : ∀ q, q ≠ k → g i q = 0 := fun q hq => ((r1 i h.1).2.1 q).1 (h.2 q hq)
    refine ⟨?_, hz⟩
    have := (r1 i h.1).1
    rwa [Finset.sum_eq_single k (fun q _ hq => by rw [hz q hq]; simp)
      (fun h => absurd (Finset.mem_univ _) h)] at this
  have h1' : ∀ i, |g i 0| + |g i 1| + |g i 2| ≤ 1 := by
    intro i; have := h1 i; rwa [Fin.sum_univ_three] at this
  -- two-term relations
  have two : ∀ i i' k, cf i * g i k + cf i' * g i' k = 0 → |cf i| * |g i k| = |cf i'| * |g i' k| := by
    intro i i' k h
    rw [← abs_mul, ← abs_mul, eq_neg_of_add_eq_zero_left h, abs_neg]
  rcases combi r hcover with h | h | h | h | h | h | h
  · -- dependent
    obtain ⟨i4, k, h⟩ := h
    have hz : ∀ i, i ≠ i4 → g i k = 0 := fun i hi => zer i k (h i hi)
    have e := hc k
    rw [Finset.sum_eq_single i4 (fun i _ hi => by rw [hz i hi, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at e
    have h4 : g i4 k = 0 := (mul_eq_zero.1 e).resolve_left (cf_ne i4)
    have hall : ∀ i, g i k = 0 := fun i => by
      by_cases hi : i = i4
      · rw [hi]; exact h4
      · exact hz i hi
    have := f4 0 k
    simp [hall] at this
  · -- three vertices of the octahedron
    obtain ⟨i0, i1, n1, i2, n2, n3, v0, v1, v2⟩ := h
    obtain ⟨i3, m0, m1, m2⟩ := fourth i0 i1 i2
    have w0 := vert _ _ v0
    have w1 := vert _ _ v1
    have w2 := vert _ _ v2
    have e : ∀ k, cf i0 * g i0 k + cf i1 * g i1 k + cf i2 * g i2 k + cf i3 * g i3 k = 0 := by
      intro k; rw [← hc k]; exact (sum4 (fun i => cf i * g i k) i0 i1 i2 i3 n1 n2 n3 m0 m1 m2).symm
    have e0 := two i0 i3 0 (by
      have := e 0; rw [w1.2 0 (by decide), w2.2 0 (by decide)] at this; linarith)
    have e1 := two i1 i3 1 (by
      have := e 1; rw [w0.2 1 (by decide), w2.2 1 (by decide)] at this; linarith)
    have e2 := two i2 i3 2 (by
      have := e 2; rw [w0.2 2 (by decide), w1.2 2 (by decide)] at this; linarith)
    rw [w0.1] at e0; rw [w1.1] at e1; rw [w2.1] at e2
    nlinarith [cf_ge i0, cf_ge i1, cf_ge i2, cf_le i3, h1' i3, abs_nonneg (cf i3)]
  · -- all four points are facet centres
    have q : ∀ i, |g i 0| = 1 / 3 := by
      intro i
      obtain ⟨a1, -, a3⟩ := single_eq _ _ _ (h i).1
      obtain ⟨b1, -, -⟩ := single_eq _ _ _ (h i).2
      linarith [one i a3]
    have e := hc 0
    rw [Fin.sum_univ_four] at e
    simp only [cf, Matrix.cons_val] at e
    rcases eq_or_eq_neg_of_abs_eq (q 0) with h0 | h0 <;>
    rcases eq_or_eq_neg_of_abs_eq (q 1) with h1 | h1 <;>
    rcases eq_or_eq_neg_of_abs_eq (q 2) with h2 | h2 <;>
    rcases eq_or_eq_neg_of_abs_eq (q 3) with h3 | h3 <;>
    rw [h0, h1, h2, h3] at e <;> norm_num at e
  · -- one point off a plane
    obtain ⟨l, m, -, i1, hs1, ho⟩ := h
    obtain ⟨u1, u2⟩ := single_sgn i1 l m hs1
    set ε : ℝ := ((T (r i1) l * T (r i1) m : ℤ) : ℝ) with hε
    have e : ∑ i, cf i * (g i l + ε * g i m) = 0 := by
      have e1 := hc l
      have e2 := hc m
      calc ∑ i, cf i * (g i l + ε * g i m)
          = ∑ i, cf i * g i l + ε * ∑ i, cf i * g i m := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 0 := by rw [e1, e2]; ring
    rw [Finset.sum_eq_single i1 (fun i _ hi => by
      rcases ho i hi with ⟨z1, z2⟩ | ⟨s1, s2⟩
      · rw [zer _ _ z1, zer _ _ z2]; ring
      · have v := (single_sgn i l m s1).1
        rw [s2] at v; push_cast at v hε
        rw [v, hε]
        push_cast at u2
        have u3 : ((T (r i1) l : ℝ) * T (r i1) m) * ((T (r i1) l : ℝ) * T (r i1) m) = 1 := by
          rw [hε] at u2; exact u2
        linear_combination (-(cf i * g i l)) * u3)
      (fun h => absurd (Finset.mem_univ _) h)] at e
    have e3 := (mul_eq_zero.1 e).resolve_left (cf_ne i1)
    have e4 : g i1 l = 0 := by rw [u1] at e3; linear_combination e3 / 2 - g i1 l / 2 * u2
    exact absurd e4 (abs_pos.1 (single_eq _ _ _ hs1).2.1)
  · -- vertex and two edge midpoints
    obtain ⟨k, l, m, hlm, hkl, hkm, i0, v0, i1, n1, z1, s1, i2, n2, n3, z2, s2, hT⟩ := h
    obtain ⟨i3, m0, m1, m2⟩ := fourth i0 i1 i2
    have w0 := vert _ _ v0
    have klm : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f k + f l + f m := by
      intro f
      fin_cases k <;> fin_cases l <;> fin_cases m <;> simp at hlm hkl hkm ⊢ <;> ring
    have half : ∀ i, Zer r i k → Single r i l m → |g i l| = 1 / 2 := by
      intro i hz hs
      obtain ⟨a1, -, a3⟩ := single_eq _ _ _ hs
      have := one i a3
      rw [klm (fun q => |g i q|)] at this
      simp only [zer _ _ hz, abs_zero] at this
      linarith
    have e : ∀ k, cf i0 * g i0 k + cf i1 * g i1 k + cf i2 * g i2 k + cf i3 * g i3 k = 0 := by
      intro k; rw [← hc k]; exact (sum4 (fun i => cf i * g i k) i0 i1 i2 i3 n1 n2 n3 m0 m1 m2).symm
    have ek := two i0 i3 k (by
      have := e k; rw [zer _ _ z1, zer _ _ z2] at this; linarith)
    rw [w0.1, mul_one] at ek
    have el := e l
    have em := e m
    rw [w0.2 l hkl.symm] at el
    rw [w0.2 m hkm.symm] at em
    obtain ⟨u1, u1'⟩ := single_sgn _ _ _ s1
    obtain ⟨u2, -⟩ := single_sgn _ _ _ s2
    rw [hT] at u1 u1'
    push_cast at u1 u1' u2
    set δ : ℝ := (T (r i2) l : ℝ) * T (r i2) m with hδ
    have hδ1 : δ = 1 ∨ δ = -1 := by
      have : (δ - 1) * (δ + 1) = 0 := by linear_combination u1'
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rw [u1, u2] at em
    have H := h1' i3
    rw [klm (fun q => |g i3 q|)] at H
    simp only at H
    have hb1 : |cf i1| ≤ |cf i3| * (|g i3 l| + |g i3 m|) := by
      have t : cf i1 * g i1 l * 2 = - (cf i3 * g i3 l) + δ * (cf i3 * g i3 m) := by
        rcases hδ1 with h | h <;> rw [h] at em ⊢ <;> linarith
      have t2 : |cf i1 * g i1 l * 2| ≤ |cf i3| * |g i3 l| + |cf i3| * |g i3 m| := by
        rw [t]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_mul]
        rcases hδ1 with h | h <;> rw [h] <;> simp
      rw [abs_mul, abs_mul, half i1 z1 s1] at t2
      norm_num at t2; linarith
    have hb2 : |cf i2| ≤ |cf i3| * (|g i3 l| + |g i3 m|) := by
      have t : cf i2 * g i2 l * 2 = - (cf i3 * g i3 l) - δ * (cf i3 * g i3 m) := by
        rcases hδ1 with h | h <;> rw [h] at em ⊢ <;> linarith
      have t2 : |cf i2 * g i2 l * 2| ≤ |cf i3| * |g i3 l| + |cf i3| * |g i3 m| := by
        rw [t]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_mul]
        rcases hδ1 with h | h <;> rw [h] <;> simp
      rw [abs_mul, abs_mul, half i2 z2 s2] at t2
      norm_num at t2; linarith
    have hmax : (2 : ℝ) ≤ |cf i3| * (|g i3 l| + |g i3 m|) := by
      by_cases h : i1 = 3
      · have : i2 ≠ 3 := fun h' => n3 (h'.trans h.symm)
        have c := cf_abs i2; rw [if_neg this] at c; linarith
      · have c := cf_abs i1; rw [if_neg h] at c; linarith
    nlinarith [cf_ge i0, cf_le i3, abs_nonneg (cf i3)]
  · -- 4-cycle of edge points
    obtain ⟨k, l, hkl, i1, z1, i2, n2, z2, i3, n31, n32, z3, i4, n41, n42, n43, z4, d1, d2, d3⟩ := h
    have q1 := dbl_eq _ _ _ _ n31 d1
    have q2 := dbl_eq _ _ _ _ n32 d2
    have q3 := dbl_eq _ _ _ _ n41 d3
    have E1 : |g i1 l| = |g i2 l| := by
      have : 1 / |g i1 l| = 1 / |g i2 l| := by linarith [q1.2.2, q2.2.2]
      exact (one_div_eq_one_div_iff q1.1.ne' q2.1.ne').1 this
    have E2 : |g i3 k| = |g i4 k| := by
      have : 1 / |g i3 k| = 1 / |g i4 k| := by linarith [q1.2.2, q3.2.2]
      exact (one_div_eq_one_div_iff q1.2.1.ne' q3.2.1.ne').1 this
    have e : ∀ k, cf i1 * g i1 k + cf i2 * g i2 k + cf i3 * g i3 k + cf i4 * g i4 k = 0 := by
      intro k; rw [← hc k]
      exact (sum4 (fun i => cf i * g i k) i1 i2 i3 i4 n2 n31 n32 n41 n42 n43).symm
    have A1 := two i1 i2 l (by
      have := e l; rw [zer _ _ z3, zer _ _ z4] at this; linarith)
    have A2 := two i3 i4 k (by
      have := e k; rw [zer _ _ z1, zer _ _ z2] at this; linarith)
    rw [E1] at A1; rw [E2] at A2
    have B1 := mul_right_cancel₀ q2.1.ne' A1
    have B2 := mul_right_cancel₀ q3.2.1.ne' A2
    have hd : ∀ i1 i2 i3 i4 : Fin 4, i2 ≠ i1 → i3 ≠ i1 → i3 ≠ i2 → i4 ≠ i1 → i4 ≠ i2 → i4 ≠ i3 →
      (i1 = 3 ∧ i2 ≠ 3) ∨ (i1 ≠ 3 ∧ i2 = 3) ∨ (i3 = 3 ∧ i4 ≠ 3) ∨ (i3 ≠ 3 ∧ i4 = 3) := by decide
    rw [cf_abs, cf_abs] at B1 B2
    rcases hd i1 i2 i3 i4 n2 n31 n32 n41 n42 n43 with h | h | h | h
    · rw [if_pos h.1, if_neg h.2] at B1; norm_num at B1
    · rw [if_neg h.1, if_pos h.2] at B1; norm_num at B1
    · rw [if_pos h.1, if_neg h.2] at B2; norm_num at B2
    · rw [if_neg h.1, if_pos h.2] at B2; norm_num at B2
  · -- triangle of edge points
    obtain ⟨i1, z1, i2, n2, z2, i3, n31, n32, z3, d1, d2, d3⟩ := h
    obtain ⟨a1, a2, a3⟩ := dbl_eq _ _ _ _ n2 d1
    obtain ⟨b1, b2, b3⟩ := dbl_eq _ _ _ _ n31 d2
    obtain ⟨c1, c2, c3⟩ := dbl_eq _ _ _ _ n32 d3
    have o1 := one i1 z1.1
    have o2 := one i2 z2.1
    have o3 := one i3 z3.1
    rw [zer _ _ z1, abs_zero] at o1
    rw [zer _ _ z2, abs_zero] at o2
    rw [zer _ _ z3, abs_zero] at o3
    have t1 := harm4 a1 b1 (by linarith)
    have t2 := harm4 a2 c1 (by linarith)
    have t3 := harm4 b2 c2 (by linarith)
    linarith

end Swarm
