/-! ### Part B: evaluation, reciprocity, divisibility -/

lemma hasSum_one_sub {φ : PowerSeries ℝ} {t s : ℝ}
    (h : HasSum (fun k => PowerSeries.coeff k φ * t ^ k) s) :
    HasSum (fun k => PowerSeries.coeff k ((1 - PowerSeries.X) * φ) * t ^ k) ((1 - t) * s) := by
  have h2 : HasSum (fun k => PowerSeries.coeff k (PowerSeries.X * φ) * t ^ k) (t * s) := by
    rw [← hasSum_nat_add_iff' 1]
    have := h.mul_left t
    simp only [PowerSeries.coeff_succ_X_mul, sum_range_one, PowerSeries.coeff_zero_X_mul, zero_mul,
      sub_zero]
    refine this.congr_fun ?_
    intro k; ring
  have := h.sub h2
  convert! this using 1
  · ext k; simp only [sub_mul, one_mul, map_sub]
  · ring

lemma eval_A {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {t s : ℝ}
    (h : HasSum (fun k => (val n e k : ℝ) * t ^ k) s) :
    (1 - t) ^ (n + 1) * s = 2 * (A n e).eval t := by
  have h1 : ∀ m : ℕ, HasSum (fun k => PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℝ) ^ m *
      PowerSeries.mk (fun k => (val n e k : ℝ))) * t ^ k) ((1 - t) ^ m * s) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have := hasSum_one_sub ih
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact this
  have h2 := h1 (n + 1)
  rw [gf n hn e] at h2
  have h3 : HasSum (fun k => PowerSeries.coeff k ((2 * A n e : Polynomial ℝ) : PowerSeries ℝ) * t ^ k)
      ((2 * A n e).eval t) := by
    rw [Polynomial.eval_eq_sum_range]
    simp only [Polynomial.coeff_coe]
    refine hasSum_sum_of_ne_finset_zero ?_
    intro k hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]
  rw [h2.unique h3]
  simp

/-- The sign of the reversal. -/
def rs (n : ℕ) : ℤˣ := Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))

lemma rs_mul (n : ℕ) : rs n * rs n = 1 := Int.units_mul_self _

lemma des_rev {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) : des (w * Fin.revPerm) + des w = m := by
  rw [des_eq, des_eq]
  have h1 : (univ.filter fun i : Fin m => (w * Fin.revPerm : Equiv.Perm (Fin (m + 1))) i.succ < (w * Fin.revPerm : Equiv.Perm (Fin (m + 1))) i.castSucc).card
      = (univ.filter fun i : Fin m => ¬ w i.succ < w i.castSucc).card := by
    refine card_bij (fun i _ => i.rev) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      have := hi.2
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc] at this
      exact this.not_gt
    · intro i _ j _ h
      exact Fin.rev_injective h
    · intro i hi
      rw [mem_filter] at hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
      refine lt_of_le_of_ne (not_lt.1 hi.2) ?_
      intro h
      exact absurd (w.injective h) (Fin.castSucc_lt_succ).ne
  rw [h1, add_comm, card_filter_add_card_filter_not]
  simp

lemma sum_rev {M : Type*} [AddCommMonoid M] (n : ℕ) (e : ℤˣ) (F : Equiv.Perm (Fin n) → M) :
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = e), F w =
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = e * rs n),
      F (w * Fin.revPerm) := by
  have hr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext i; simp
  symm
  refine sum_bij (fun w _ => w * Fin.revPerm) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [Equiv.Perm.sign_mul, hw.2]
    change e * rs n * rs n = e
    rw [mul_assoc, rs_mul, mul_one]
  · intro w _ v _ h; exact mul_right_cancel h
  · intro w hw
    rw [mem_filter] at hw
    refine ⟨w * Fin.revPerm, ?_, by rw [mul_assoc, hr, mul_one]⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [Equiv.Perm.sign_mul, hw.2]; rfl
  · intro w _; rfl

lemma eval_rev {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {t : ℝ} (ht : t ≠ 0) :
    (A n e).eval t = t ^ (n + 1) * (A n (e * rs n)).eval t⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold A
  rw [sum_rev, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  have h := des_rev w
  have e1 : m + 1 + 1 = (des (w * Fin.revPerm) + 1) + (des w + 1) := by omega
  rw [e1, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

lemma coeff_rev {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {k : ℕ} (hk : k ≤ n + 1) :
    (A n e).coeff k = (A n (e * rs n)).coeff (n + 1 - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold A
  rw [sum_rev, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun w _ => ?_
  have h := des_rev w
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  congr 1
  rw [eq_iff_iff]
  omega

lemma coeff_big {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {k : ℕ} (hk : n + 1 < k) :
    (A n e).coeff k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold A
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun w _ => ?_
  have h := des_rev w
  rw [Polynomial.coeff_X_pow, ite_eq_right]
  omega

/-- First index with a nonzero value. -/
def st (e : ℤˣ) : ℕ := if e = 1 then 1 else 2

lemma st_cases (e : ℤˣ) : (e = 1 ∧ st e = 1) ∨ (e = -1 ∧ st e = 2) := by
  rcases Int.units_eq_one_or e with h | h <;> subst h
  · left; decide
  · right; decide

lemma coeff_small {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {k : ℕ} (hk : k < st e) :
    (A n e).coeff k = 0 := by
  have h1 : (PowerSeries.X : PowerSeries ℝ) ^ (st e) ∣ ((2 * A n e : Polynomial ℝ) : PowerSeries ℝ) := by
    rw [← gf n hn e]
    refine Dvd.dvd.mul_left ?_ _
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    have h0 : n ≠ 0 := by omega
    have h0' : (n + 1) / 2 ≠ 0 := by omega
    rw [PowerSeries.coeff_mk]
    rcases st_cases e with ⟨he, hs⟩ | ⟨he, hs⟩
    · have : i = 0 := by omega
      subst this; simp [val, h0, h0']
    · rw [hs] at hi
      interval_cases i
      · simp [val, h0, h0']
      · simp [val, he]
  rw [PowerSeries.X_pow_dvd_iff] at h1
  have := h1 k hk
  rw [Polynomial.coeff_coe, show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
    Polynomial.coeff_C_mul] at this
  linarith

lemma natDegree_A {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) :
    (A n e).natDegree ≤ n + 1 - st (e * rs n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases h : k ≤ n + 1
  · rw [coeff_rev hn e h]
    refine coeff_small hn _ ?_
    rcases st_cases (e * rs n) with h | h <;> omega
  · exact coeff_big hn e (by omega)

lemma X_pow_dvd_A {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) : (Polynomial.X : Polynomial ℝ) ^ st e ∣ A n e := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  exact coeff_small hn e hd

/-! ### Part C: counting roots -/

lemma real_of_card {P : Polynomial ℝ} (hP : P ≠ 0) (hc : P.natDegree ≤ P.roots.card + 1)
    {z : ℂ} (hz : Polynomial.aeval z P = 0) : z.im = 0 := by
  obtain ⟨Q, hQ⟩ := Polynomial.prod_multiset_X_sub_C_dvd P
  set R := (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod with hR
  have hRd : R.natDegree = P.roots.card := Polynomial.natDegree_multiset_prod_X_sub_C_eq_card _
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hP (by rw [hQ, mul_zero])
  have hR0 : R ≠ 0 := by intro h; exact hP (by rw [hQ, h, zero_mul])
  have hd : Q.natDegree ≤ 1 := by
    have : P.natDegree = R.natDegree + Q.natDegree := by
      conv_lhs => rw [hQ]
      exact Polynomial.natDegree_mul hR0 hQ0
    omega
  rw [hQ, map_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · rw [hR, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at hz
    obtain ⟨a, _, ha⟩ := hz
    simp only [Function.comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at ha
    have : z = (a : ℂ) := sub_eq_zero.1 ha
    rw [this]; exact Complex.ofReal_im a
  · rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd] at hz hQ0
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hz
    have him := congrArg Complex.im hz
    have hre := congrArg Complex.re hz
    simp at him hre
    rcases him with h | h
    · exfalso; apply hQ0
      rw [h] at hre ⊢
      have : Q.coeff 0 = 0 := by simpa using hre
      rw [this]; simp
    · exact h

lemma exists_roots (P : Polynomial ℝ) (q : ℕ → ℝ) (s : ℕ) : ∀ h, s ≤ h →
    (∀ j, s ≤ j → j < h → q j < q (j + 1)) →
    (∀ j, s ≤ j → j ≤ h → 0 < (-1 : ℝ) ^ j * P.eval (-q j)) →
    ∃ F : Finset ℝ, F.card = h - s ∧ ∀ r ∈ F, P.eval r = 0 ∧ -q h < r ∧ r < -q s := by
  intro h hsh
  induction h, hsh using Nat.le_induction with
  | base => intro _ _; exact ⟨∅, by simp, by simp⟩
  | succ h hsh ih =>
    intro hq hs
    obtain ⟨F, hF, hr⟩ := ih (fun j h1 h2 => hq j h1 (by omega)) (fun j h1 h2 => hs j h1 (by omega))
    have hlt := hq h hsh (by omega)
    have s1 := hs h hsh (by omega)
    have s2 := hs (h + 1) (by omega) le_rfl
    have hsle : q s ≤ q h := by
      have : ∀ m, s ≤ m → m ≤ h → q s ≤ q m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ m hm ihm => intro h'; exact (ihm (by omega)).trans (hq m hm (by omega)).le
      exact this h hsh le_rfl
    have hcont : ContinuousOn (fun x => (-1 : ℝ) ^ h * P.eval x) (Set.Icc (-q (h + 1)) (-q h)) :=
      (continuous_const.mul P.continuous).continuousOn
    have hz : (0 : ℝ) ∈ Set.Ioo ((-1 : ℝ) ^ h * P.eval (-q (h + 1))) ((-1 : ℝ) ^ h * P.eval (-q h)) := by
      refine ⟨?_, s1⟩
      rw [pow_succ] at s2; linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by linarith) hcont hz
    have hx0' : P.eval x = 0 := by
      rcases mul_eq_zero.1 hx0 with h' | h'
      · exact absurd h' (pow_ne_zero _ (by norm_num))
      · exact h'
    have hnot : x ∉ F := by
      intro hmem; have := (hr x hmem).2.1; linarith [hx.2]
    refine ⟨insert x F, by rw [card_insert_of_notMem hnot, hF]; omega, ?_⟩
    intro r hrm
    rcases mem_insert.1 hrm with rfl | hrm
    · exact ⟨hx0', hx.1, by linarith [hx.2]⟩
    · obtain ⟨a, b, c⟩ := hr r hrm
      exact ⟨a, by linarith, c⟩

lemma real_of_signs {n : ℕ} (hn : 3 ≤ n) (q : ℕ → ℝ)
    (hq0 : ∀ j, 1 ≤ j → j ≤ (n + 1) / 2 → 0 < q j ∧ q j < 1)
    (hq : ∀ j, 1 ≤ j → j < (n + 1) / 2 → q j < q (j + 1))
    (hs : ∀ e : ℤˣ, ∀ j, st e ≤ j → j ≤ (n + 1) / 2 → 0 < (-1 : ℝ) ^ j * (A n e).eval (-q j))
    (e : ℤˣ) {z : ℂ} (hz : Polynomial.aeval z (A n e) = 0) : z.im = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hst : ∀ e, 1 ≤ st e ∧ st e ≤ 2 := by
    intro e; rcases st_cases e with h | h <;> omega
  have hP : ∀ e, A n e ≠ 0 := by
    intro e h0
    have := hs e ((n + 1) / 2) (by have := hst e; omega) le_rfl
    rw [h0] at this; simp at this
  have hR : ∀ e, ∃ F : Finset ℝ, F.card = (n + 1) / 2 - st e ∧
      ∀ r ∈ F, (A n e).eval r = 0 ∧ -1 < r ∧ r < 0 := by
    intro e
    have h1 := hst e
    obtain ⟨F, hF, hr⟩ := exists_roots (A n e) q (st e) ((n + 1) / 2) (by omega)
      (fun j a b => hq j (by omega) b) (hs e)
    refine ⟨F, hF, fun r hrm => ?_⟩
    obtain ⟨a, b, c⟩ := hr r hrm
    have := hq0 ((n + 1) / 2) (by omega) le_rfl
    have := hq0 (st e) (by omega) (by omega)
    exact ⟨a, by linarith, by linarith⟩
  obtain ⟨F1, c1, r1⟩ := hR e
  obtain ⟨F2, c2, r2⟩ := hR (e * rs n)
  refine real_of_card (hP e) ?_ hz
  set F3 := F2.image (fun x => x⁻¹) with hF3
  have c3 : F3.card = (n + 1) / 2 - st (e * rs n) := by
    rw [hF3, card_image_of_injective _ inv_injective, c2]
  have r3 : ∀ r ∈ F3, (A n e).eval r = 0 ∧ r < -1 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
    obtain ⟨a, b, c⟩ := r2 x hx
    constructor
    · rw [eval_rev hn1 e (inv_ne_zero c.ne), inv_inv, a, mul_zero]
    · rw [inv_lt_of_neg c (by norm_num)]; norm_num; exact b
  have hdis : Disjoint F1 F3 := by
    rw [Finset.disjoint_left]; intro x h1 h3
    linarith [(r1 x h1).2.1, (r3 x h3).2]
  set F := F1 ∪ F3 with hF
  have hFr : ∀ r ∈ F, (A n e).eval r = 0 ∧ r < 0 := by
    intro r hr
    rcases mem_union.1 hr with h | h
    · exact ⟨(r1 r h).1, (r1 r h).2.2⟩
    · exact ⟨(r3 r h).1, by linarith [(r3 r h).2]⟩
  have hle : Multiset.replicate (st e) (0 : ℝ) + F.val ≤ (A n e).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_add, Multiset.count_replicate]
    by_cases ha : 0 = a
    · subst ha
      have : Multiset.count (0 : ℝ) F.val = 0 :=
        Multiset.count_eq_zero_of_notMem (fun h => by have := (hFr 0 h).2; linarith)
      rw [this, ite_eq_left rfl, Polynomial.count_roots, add_zero,
        Polynomial.le_rootMultiplicity_iff (hP e)]
      simpa using X_pow_dvd_A hn1 e
    · rw [ite_eq_right ha, zero_add]
      by_cases hm : a ∈ F
      · rw [Multiset.count_eq_one_of_mem F.nodup hm, Multiset.one_le_count_iff_mem,
          Polynomial.mem_roots (hP e)]
        exact (hFr a hm).1
      · rw [Multiset.count_eq_zero_of_notMem hm]; exact Nat.zero_le _
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_add, Multiset.card_replicate, Finset.card_val, hF, card_union_of_disjoint hdis,
    c1, c3] at hcard
  have hd := natDegree_A hn1 e
  have h1 := hst e
  have h2 := hst (e * rs n)
  omega

