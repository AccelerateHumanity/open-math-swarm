import Mathlib
namespace Swarm
open Polynomial

lemma csum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := map_sum (lcoeff ℤ n) f s

/-- The interval polynomial `1 + X + ... + X^(n-1)`. -/
noncomputable def J (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, X ^ i

lemma J_zero : J 0 = 0 := by simp [J]
lemma J_succ (n : ℕ) : J (n+1) = 1 + X * J n := by
  simp [J, Finset.sum_range_succ', pow_succ', Finset.mul_sum, add_comm]
lemma J_succ' (n : ℕ) : J (n+1) = J n + X ^ n := by
  simp [J, Finset.sum_range_succ]
lemma J_geom (n : ℕ) : (1 - X) * J n = 1 - X ^ n := by
  induction n with
  | zero => simp [J]
  | succ n ih => rw [J_succ', mul_add, ih]; ring
lemma J_coeff (n i : ℕ) : (J n).coeff i = if i < n then 1 else 0 := by
  simp [J, coeff_X_pow]
lemma J_two : J 2 = 1 + X := by simp [J, Finset.sum_range_succ]

lemma J_double (n : ℕ) : (1 + X) * expand ℤ 2 (J n) = J (2*n) := by
  induction n with
  | zero => simp [J]
  | succ n ih =>
    rw [J_succ', map_add, mul_add, ih, show 2*(n+1) = 2*n+1+1 by ring, J_succ', J_succ']
    simp only [map_pow, expand_X]; ring

/-- Symmetric unimodal polynomials with centre `D/2`: nonnegative combinations of
centred intervals. -/
noncomputable def SU (D : ℕ) : AddSubmonoid ℤ[X] :=
  AddSubmonoid.closure {f | ∃ s n, 2*s+n = D+1 ∧ f = X^s * J n}

lemma SU_gen {D s n : ℕ} (h : 2*s+n = D+1) : X^s * J n ∈ SU D :=
  AddSubmonoid.subset_closure ⟨s, n, h, rfl⟩

lemma SU_shift {D : ℕ} (t : ℕ) {f : ℤ[X]} (hf : f ∈ SU D) : X^t * f ∈ SU (D + 2*t) := by
  induction hf using AddSubmonoid.closure_induction with
  | mem f h =>
    obtain ⟨s, n, h, rfl⟩ := h
    rw [← mul_assoc, ← pow_add]; exact SU_gen (by omega)
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact add_mem hf hg

lemma JJ (a : ℕ) : ∀ b D, a + b = D + 2 → J a * J b ∈ SU D := by
  induction a with
  | zero => intro b D _; simp [J_zero]
  | succ a ih =>
    intro b D h
    rcases b with _ | b
    · simp [J_zero]
    have e : J (a+1) * J (b+1) = X^0 * J (a+b+1) + X * (J a * J b) := by
      have h1 : (1 - X : ℤ[X]) ≠ 0 := by
        intro h; have := congrArg (fun p : ℤ[X] => p.coeff 0) h; simp at this
      apply mul_left_cancel₀ h1
      apply mul_left_cancel₀ h1
      have e1 := J_geom (a+1); have e2 := J_geom (b+1); have e3 := J_geom (a+b+1)
      have e4 := J_geom a; have e5 := J_geom b
      calc _ = ((1-X) * J (a+1)) * ((1-X) * J (b+1)) := by ring
        _ = (1-X) * ((1-X) * J (a+b+1)) + X * (((1-X)*J a) * ((1-X) * J b)) := by
            rw [e1, e2, e3, e4, e5]; ring
        _ = _ := by ring
    rw [e]
    refine add_mem (SU_gen (by omega)) ?_
    rcases Nat.lt_or_ge D 2 with hD | hD
    · have : a = 0 ∨ b = 0 := by omega
      rcases this with rfl | rfl <;> simp [J_zero]
    · have := SU_shift 1 (ih b (D-2) (by omega))
      rw [pow_one, show D - 2 + 2*1 = D by omega] at this
      exact this

lemma SU_mul {D D' : ℕ} {f g : ℤ[X]} (hf : f ∈ SU D) (hg : g ∈ SU D') : f * g ∈ SU (D+D') := by
  induction hf using AddSubmonoid.closure_induction with
  | zero => simp
  | add f f' _ _ hf hf' => rw [add_mul]; exact add_mem hf hf'
  | mem f h =>
    obtain ⟨s, n, h, rfl⟩ := h
    induction hg using AddSubmonoid.closure_induction with
    | zero => simp
    | add f f' _ _ hf hf' => rw [mul_add]; exact add_mem hf hf'
    | mem f h' =>
      obtain ⟨t, k, h', rfl⟩ := h'
      rw [show X^s * J n * (X^t * J k) = X^(s+t) * (J n * J k) by ring]
      rcases Nat.lt_or_ge (n+k) 2 with hh | hh
      · have : n = 0 ∨ k = 0 := by omega
        rcases this with rfl | rfl <;> simp [J_zero]
      · have := SU_shift (s+t) (JJ n k (n+k-2) (by omega))
        rwa [show n+k-2+2*(s+t) = D + D' by omega] at this

lemma SU_J (n : ℕ) : J (n+1) ∈ SU n := by
  have := SU_gen (D := n) (s := 0) (n := n+1) (by omega); simpa using this
lemma SU_1X : (1 + X : ℤ[X]) ∈ SU 1 := by rw [← J_two]; exact SU_J 1
lemma SU_one : (1 : ℤ[X]) ∈ SU 0 := by have := SU_J 0; simpa [J] using this

lemma SU_pow {D : ℕ} {f : ℤ[X]} (hf : f ∈ SU D) (n : ℕ) : f^n ∈ SU (n*D) := by
  induction n with
  | zero => simpa using SU_one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact SU_mul ih hf

lemma SU_expand {D : ℕ} {f : ℤ[X]} (hf : f ∈ SU D) :
    (1 + X) * expand ℤ 2 f ∈ SU (2*D+1) := by
  induction hf using AddSubmonoid.closure_induction with
  | zero => simp
  | add f f' _ _ hf hf' => rw [map_add, mul_add]; exact add_mem hf hf'
  | mem f h =>
    obtain ⟨s, n, h, rfl⟩ := h
    have : (1 + X) * expand ℤ 2 (X^s * J n) = X^(2*s) * J (2*n) := by
      rw [← J_double, map_mul, map_pow, expand_X]; ring
    rw [this]; exact SU_gen (by omega)

lemma SU_coeff {D : ℕ} {f : ℤ[X]} (hf : f ∈ SU D) (k : ℕ) (hk : 2*(k+1) ≤ D+1) :
    f.coeff k ≤ f.coeff (k+1) := by
  induction hf using AddSubmonoid.closure_induction with
  | zero => simp
  | add f f' _ _ hf hf' => simp only [coeff_add]; exact add_le_add hf hf'
  | mem f h =>
    obtain ⟨s, n, h, rfl⟩ := h
    simp only [coeff_X_pow_mul', J_coeff]
    split_ifs <;> first | omega | simp

/-- Nonnegative coefficients. -/
def NN (f : ℤ[X]) : Prop := ∀ i, 0 ≤ f.coeff i

/-- Nonnegative coefficients up to degree `n`. -/
def NT (n : ℕ) (f : ℤ[X]) : Prop := ∀ i ≤ n, 0 ≤ f.coeff i

lemma NT.add {n f g} (hf : NT n f) (hg : NT n g) : NT n (f+g) := fun i hi => by
  rw [coeff_add]; exact add_nonneg (hf i hi) (hg i hi)
lemma NT.mul {n f g} (hf : NT n f) (hg : NT n g) : NT n (f*g) := fun i hi => by
  rw [coeff_mul]
  refine Finset.sum_nonneg fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact mul_nonneg (hf _ (by omega)) (hg _ (by omega))
lemma NN.nt {f} (hf : NN f) (n) : NT n f := fun i _ => hf i
lemma NN.add {f g} (hf : NN f) (hg : NN g) : NN (f+g) := fun i => (hf.nt i).add (hg.nt i) i le_rfl
lemma NN.mul {f g} (hf : NN f) (hg : NN g) : NN (f*g) := fun i => (hf.nt i).mul (hg.nt i) i le_rfl
lemma NN.zero : NN 0 := fun i => by simp
lemma NN.one : NN 1 := fun i => by rw [coeff_one]; split_ifs <;> simp
lemma NN.X : NN X := fun i => by rw [coeff_X]; split_ifs <;> simp
lemma NN.pow {f} (hf : NN f) (n : ℕ) : NN (f^n) := by
  induction n with
  | zero => simpa using NN.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf
lemma NN.sum {ι} (s : Finset ι) (f : ι → ℤ[X]) (h : ∀ i ∈ s, NN (f i)) : NN (∑ i ∈ s, f i) :=
  fun k => by rw [csum]; exact Finset.sum_nonneg fun i hi => h i hi k
lemma NN.prod {ι} (s : Finset ι) (f : ι → ℤ[X]) (h : ∀ i ∈ s, NN (f i)) : NN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using NN.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))
lemma NN.expand {f} (hf : NN f) : NN (expand ℤ 2 f) := fun i => by
  rw [coeff_expand (by norm_num)]; split_ifs
  · exact hf _
  · exact le_rfl
lemma NN.J (n) : NN (J n) := fun i => by rw [J_coeff]; split_ifs <;> simp
lemma NN.nat (n : ℕ) : NN (n : ℤ[X]) := fun i => by
  rw [coeff_natCast_ite]; split_ifs <;> simp

/-- The number `2^(v+1)`, `v` the exponent of 2 in `l`. -/
def L (l : ℕ) : ℕ := if h : l % 2 = 1 ∨ l = 0 then 2 else 2 * L (l/2)
termination_by l
decreasing_by omega

lemma L_odd (r : ℕ) : L (2*r+1) = 2 := by rw [L]; simp
lemma L_even (r : ℕ) (h : 0 < r) : L (2*r) = 2 * L r := by
  rw [L, dite_eq_right (by omega)]; simp
lemma L_ge (l : ℕ) : 2 ≤ L l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rw [L]; split_ifs with h
    · exact le_rfl
    · have := ih (l/2) (by omega); omega

/-- The recursively computed numerator. -/
noncomputable def N : ℕ → ℤ[X]
  | 0 => 1
  | (m+1) => expand ℤ 2 (J (L (m+1))) * N m + (1+X)^(2*(m+1)) * expand ℤ 2 (N ((m+1)/2))
decreasing_by all_goals omega

lemma N_zero : N 0 = 1 := by rw [N]
lemma N_succ (m : ℕ) : N (m+1) =
    expand ℤ 2 (J (L (m+1))) * N m + (1+X)^(2*(m+1)) * expand ℤ 2 (N ((m+1)/2)) := by rw [N]

lemma NN1X : NN (1+X) := NN.one.add NN.X
lemma NN1X2 : NN (1+X^2) := NN.one.add (NN.X.pow 2)

lemma N_nn (m : ℕ) : NN (N m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [N_zero]; exact NN.one
    · rw [N_succ]
      exact ((NN.J _).expand.mul (ih m (by omega))).add ((NN1X.pow _).mul (ih _ (by omega)).expand)

/-- Half of the degree of `N m`. -/
def cc : ℕ → ℕ
  | 0 => 0
  | (m+1) => (m+1) + 2 * cc ((m+1)/2)
decreasing_by omega

lemma cc_eq (m : ℕ) : cc m = m + 2 * cc (m/2) := by
  rcases m with _ | m
  · simp [cc]
  · rw [cc]

lemma cc_succ (m : ℕ) : cc (m+1) = cc m + (L (m+1) - 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rw [L_odd, cc_eq (2*r+1), cc_eq (2*r), show (2*r+1)/2 = r by omega, show 2*r/2 = r by omega]
      omega
    · rw [show 2*r+1+1 = 2*(r+1) by ring, L_even _ (by omega), cc_eq (2*(r+1)), cc_eq (2*r+1),
        show (2*r+1)/2 = r by omega, show 2*(r+1)/2 = r+1 by omega, ih r (by omega)]
      have := L_ge (r+1); omega

/-- Symmetric about `D/2`. -/
def Sy (D : ℕ) (f : ℤ[X]) : Prop := f.natDegree ≤ D ∧ reflect D f = f

lemma Sy.add {D f g} (hf : Sy D f) (hg : Sy D g) : Sy D (f+g) :=
  ⟨natDegree_add_le_of_degree_le hf.1 hg.1, by rw [reflect_add, hf.2, hg.2]⟩
lemma Sy.mul {D D' f g} (hf : Sy D f) (hg : Sy D' g) : Sy (D+D') (f*g) :=
  ⟨natDegree_mul_le_of_le hf.1 hg.1, by rw [reflect_mul f g hf.1 hg.1, hf.2, hg.2]⟩
lemma Sy.coeff {D f} (hf : Sy D f) (i : ℕ) (hi : i ≤ D) : f.coeff (D-i) = f.coeff i := by
  conv_rhs => rw [← hf.2]
  rw [coeff_reflect, revAt_le hi]
lemma Sy.of {D : ℕ} {f : ℤ[X]} (h : f.natDegree ≤ D) (h2 : ∀ i ≤ D, f.coeff (D-i) = f.coeff i) :
    Sy D f := ⟨h, by
  ext i; rw [coeff_reflect]
  rcases le_or_gt i D with hi | hi
  · rw [revAt_le hi, h2 i hi]
  · rw [revAt_eq_self_of_lt hi]⟩
lemma Sy.expand {D f} (hf : Sy D f) : Sy (2*D) (expand ℤ 2 f) := by
  refine Sy.of (by rw [natDegree_expand]; have := hf.1; omega) fun i hi => ?_
  rw [coeff_expand (by norm_num), coeff_expand (by norm_num)]
  by_cases h : 2 ∣ i
  · obtain ⟨j, rfl⟩ := h
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show (2*D-2*j)/2 = D - j by omega,
      show 2*j/2 = j by omega, hf.coeff j (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right h]
lemma Sy.J (n : ℕ) : Sy n (J (n+1)) := by
  refine Sy.of ?_ fun i hi => ?_
  · rw [natDegree_le_iff_coeff_eq_zero]; intro i hi; rw [J_coeff, ite_eq_right (by omega)]
  · rw [J_coeff, J_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]
lemma Sy.pow1 (n : ℕ) : Sy n ((1+X)^n) := by
  induction n with
  | zero => have := Sy.J 0; simpa [Swarm.J] using this
  | succ n ih => rw [pow_succ]; exact ih.mul (by rw [← J_two]; exact Sy.J 1)

lemma N_sy (m : ℕ) : Sy (2 * cc m) (N m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [N_zero]; simpa [cc] using Sy.pow1 0
    · rw [N_succ]
      refine Sy.add ?_ ?_
      · have h1 : Sy (L (m+1) - 1) (Swarm.J (L (m+1))) := by
          have := Sy.J (L (m+1) - 1)
          rwa [show L (m+1) - 1 + 1 = L (m+1) by have := L_ge (m+1); omega] at this
        have := h1.expand.mul (ih m (by omega))
        rwa [show 2 * (L (m+1) - 1) + 2 * cc m = 2 * cc (m+1) by rw [cc_succ]; ring] at this
      · have := (Sy.pow1 (2*(m+1))).mul (ih ((m+1)/2) (by omega)).expand
        rwa [show 2*(m+1) + 2*(2 * cc ((m+1)/2)) = 2 * cc (m+1) by rw [cc_eq (m+1)]; ring] at this

/-- increasing up to the centre -/
def Mono (c : ℕ) (f : ℤ[X]) : Prop := ∀ k < c, f.coeff k ≤ f.coeff (k+1)

/-- jumps of the coefficients -/
def del (f : ℤ[X]) (s : ℕ) : ℤ := f.coeff s - (if s = 0 then 0 else f.coeff (s-1))

lemma del_sum (f : ℤ[X]) (n : ℕ) : ∑ s ∈ Finset.range (n+1), del f s = f.coeff n := by
  induction n with
  | zero => simp [del]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [del]

lemma decomp {c : ℕ} {f : ℤ[X]} (h : Sy (2*c) f) :
    f = ∑ s ∈ Finset.range (c+1), C (del f s) * (X^s * J (2*c+1-2*s)) := by
  ext i
  simp only [csum, coeff_C_mul, coeff_X_pow_mul', J_coeff]
  rcases Nat.lt_or_ge (2*c) i with hi | hi
  · rw [natDegree_le_iff_coeff_eq_zero.1 h.1 i hi, eq_comm]
    refine Finset.sum_eq_zero fun s hs => ?_
    have := Finset.mem_range.1 hs
    split_ifs <;> first | omega | simp
  have key : ∀ j ≤ c, (j = i ∨ j = 2*c - i) → f.coeff j =
      ∑ s ∈ Finset.range (c+1), del f s * (if s ≤ i then if i - s < 2*c+1-2*s then 1 else 0 else 0) := by
    intro j hj hji
    rw [← del_sum f j]
    have hsub : Finset.range (j+1) ⊆ Finset.range (c+1) := Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have := Finset.mem_range.1 hs
      rw [ite_eq_left (by omega), ite_eq_left (by omega), mul_one]
    · intro s hs hs'
      have := Finset.mem_range.1 hs
      simp only [Finset.mem_range] at hs'
      split_ifs <;> first | omega | simp
  rcases le_or_gt i c with hc | hc
  · exact key i hc (Or.inl rfl)
  · rw [← key (2*c-i) (by omega) (Or.inr rfl), h.coeff i hi]

lemma del_nn {c f} (hf : NN f) (h : Mono c f) (s) (hs : s ≤ c) : 0 ≤ del f s := by
  unfold del; split_ifs with h0
  · subst h0; simpa using hf 0
  · have := h (s-1) (by omega); rw [show s-1+1 = s by omega] at this; omega

lemma toSU {c f} (h : Sy (2*c) f) (hf : NN f) (hm : Mono c f) : f ∈ SU (2*c) := by
  rw [decomp h]
  refine sum_mem fun s hs => ?_
  have hs := Finset.mem_range.1 hs
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (del_nn hf hm s (by omega))
  rw [hn, show (C ((n:ℕ):ℤ) : ℤ[X]) = (n : ℤ[X]) by simp, ← nsmul_eq_mul]
  exact nsmul_mem (SU_gen (by omega)) n

/-- The term with exactly `2(m-a)` ones. -/
noncomputable def Tau (a m : ℕ) : ℤ[X] :=
  (1+X)^(2*a) * (expand ℤ 2 (N (a/2)) * ∏ l ∈ Finset.Ioc a m, expand ℤ 2 (J (L l)))

lemma N_eq (m : ℕ) : N m = ∑ a ∈ Finset.range (m+1), Tau a m := by
  induction m with
  | zero => simp [Tau, N_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, N_succ, ih, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      have := Finset.mem_range.1 ha
      unfold Tau; rw [Finset.prod_Ioc_succ_top (by omega)]; ring
    · simp [Tau]

lemma Tau_nn (a m) : NN (Tau a m) :=
  (NN1X.pow _).mul ((N_nn _).expand.mul (NN.prod _ _ fun _ _ => (NN.J _).expand))

lemma prodSU (a m : ℕ) (h : a ≤ m) :
    ∃ D, D + 2 * cc a = 2 * cc m + (m - a) ∧
      (1+X)^(m-a) * ∏ l ∈ Finset.Ioc a m, expand ℤ 2 (J (L l)) ∈ SU D := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨0, by simp, by simpa using SU_one⟩
  | succ m hm ih =>
    obtain ⟨D, hD, h⟩ := ih
    have hL := L_ge (m+1)
    refine ⟨D + (2 * L (m+1) - 1), by rw [cc_succ]; omega, ?_⟩
    rw [Finset.prod_Ioc_succ_top (by omega), show m+1-a = m-a+1 by omega]
    have h2 : (1+X) * expand ℤ 2 (J (L (m+1))) ∈ SU (2 * L (m+1) - 1) := by
      rw [J_double]
      have := SU_J (2 * L (m+1) - 1)
      rwa [show 2 * L (m+1) - 1 + 1 = 2 * L (m+1) by omega] at this
    have := SU_mul h h2
    convert this using 1; ring

lemma Tau_good (a m : ℕ) (h : a ≤ m) (h3 : m + 1 ≤ 3 * a) (hN : Mono (cc (a/2)) (N (a/2))) :
    Tau a m ∈ SU (2 * cc m) := by
  obtain ⟨D, hD, h1⟩ := prodSU a m h
  have h2 := SU_expand (toSU (N_sy _) (N_nn _) hN)
  have h4 := SU_mul (SU_mul (SU_pow SU_1X (3*a-m-1)) h2) h1
  have h5 := cc_eq a
  rw [show (3*a-m-1)*1 + (2*(2*cc (a/2))+1) + D = 2 * cc m by omega] at h4
  convert h4 using 1
  unfold Tau
  rw [show 2*a = (3*a-m-1) + 1 + (m-a) by omega, pow_add, pow_add]; ring

/-- the comparison step -/
lemma dom_step (m : ℕ) : NN ((1+X^2) * expand ℤ 2 (N ((m+1)/2))
    - expand ℤ 2 (N (m/2)) * expand ℤ 2 (J (L (m+1)))) := by
  have e : (1+X^2 : ℤ[X]) = expand ℤ 2 (1+X) := by simp
  rw [e, ← map_mul, ← map_mul, ← map_sub]
  apply NN.expand
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rw [L_odd, J_two, show (2*r+1)/2 = r by omega, show 2*r/2 = r by omega]
    convert NN.zero using 1; ring
  · rw [show 2*r+1+1 = 2*(r+1) by ring, L_even _ (by omega), show (2*r+1)/2 = r by omega,
      show 2*(r+1)/2 = r+1 by omega, N_succ, ← J_double]
    convert NN1X.mul ((NN1X.pow (2*(r+1))).mul (N_nn ((r+1)/2)).expand) using 1; ring

lemma dom (a m : ℕ) (h : a ≤ m) : NN ((1+X^2)^(m-a) * expand ℤ 2 (N (m/2))
    - expand ℤ 2 (N (a/2)) * ∏ l ∈ Finset.Ioc a m, expand ℤ 2 (J (L l))) := by
  induction m, h using Nat.le_induction with
  | base => simpa using NN.zero
  | succ m hm ih =>
    rw [Finset.prod_Ioc_succ_top (by omega), show m+1-a = m-a+1 by omega]
    convert ((NN1X2.pow (m-a)).mul (dom_step m)).add (ih.mul (NN.J (L (m+1))).expand) using 1
    ring

lemma tele (m n : ℕ) (h : n ≤ m+1) :
    2 * X * ∑ a ∈ Finset.range n, (1+X)^(2*a) * (1+X^2)^(m-a) + (1+X^2)^(m+1)
      = ((1+X)^(2*n) * (1+X^2)^(m+1-n) : ℤ[X]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih (by omega),
      show m+1-n = m-n+1 by omega, show m+1-(n+1) = m-n by omega]
    ring

/-- sums of terms are dominated -/
lemma sum_dom (m n : ℕ) (h : n ≤ m+1) :
    NN ((1+X)^(2*n) * (1+X^2)^(m+1-n) * expand ℤ 2 (N (m/2))
      - 2 * X * ∑ a ∈ Finset.range n, Tau a m) := by
  rw [← tele m n h]
  have h1 : NN (∑ a ∈ Finset.range n, (1+X)^(2*a) * ((1+X^2)^(m-a) * expand ℤ 2 (N (m/2))
    - expand ℤ 2 (N (a/2)) * ∏ l ∈ Finset.Ioc a m, expand ℤ 2 (J (L l)))) :=
    NN.sum _ _ fun a ha => (NN1X.pow _).mul (dom a m (by have := Finset.mem_range.1 ha; omega))
  have h2 : NN (2 * X) := by
    have := (NN.nat 2).mul NN.X; simpa using this
  convert (h2.mul h1).add ((NN1X2.pow (m+1)).mul (N_nn (m/2)).expand) using 1
  simp only [Tau, mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_mul, Finset.mul_sum]
  have : ∀ a, 2 * X * ((1+X)^(2*a) * ((1+X^2)^(m-a) * expand ℤ 2 (N (m/2)))) =
    2 * X * ((1+X)^(2*a) * (1+X^2)^(m-a)) * expand ℤ 2 (N (m/2)) := fun a => by ring
  simp only [this]; ring


/-! ### List arithmetic for finite checks -/

/-- polynomial with given coefficient list -/
noncomputable def toP : List ℕ → ℤ[X]
  | [] => 0
  | a :: l => C (a:ℤ) + X * toP l

lemma toP_coeff (l : List ℕ) (i : ℕ) : (toP l).coeff i = (l.getD i 0 : ℕ) := by
  induction l generalizing i with
  | nil => simp [toP]
  | cons a l ih =>
    rcases i with _ | i
    · simp [toP]
    · simp only [toP, coeff_add, coeff_X_mul, ih, coeff_C_succ]; simp

/-- sum -/
def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a+b) :: addL l l'

lemma toP_addL (l l' : List ℕ) : toP (addL l l') = toP l + toP l' := by
  induction l generalizing l' with
  | nil => simp [addL, toP]
  | cons a l ih =>
    rcases l' with _ | ⟨b, l'⟩
    · simp [addL, toP]
    · simp only [addL, toP, ih, Nat.cast_add, C_add]; ring

/-- shift by `k` -/
def shL : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k+1, l => 0 :: shL k l

lemma toP_shL (k : ℕ) (l : List ℕ) : toP (shL k l) = X^k * toP l := by
  induction k with
  | zero => simp [shL]
  | succ k ih => simp only [shL, toP, ih]; simp; ring

/-- multiply by `(1+X^k)^n` -/
def pwL (k : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | n+1, l => pwL k n (addL l (shL k l))

lemma toP_pwL (k n : ℕ) (l : List ℕ) : toP (pwL k n l) = (1+X^k)^n * toP l := by
  induction n generalizing l with
  | zero => simp [pwL]
  | succ n ih => rw [pwL, ih, toP_addL, toP_shL]; ring

/-- substitute `X^2` -/
def exL : List ℕ → List ℕ
  | [] => []
  | a :: l => a :: 0 :: exL l

lemma toP_exL (l : List ℕ) : toP (exL l) = expand ℤ 2 (toP l) := by
  induction l with
  | nil => simp [exL, toP]
  | cons a l ih => simp only [exL, toP, ih, map_add, map_mul, expand_C, expand_X]; simp; ring

lemma toP_rep (n : ℕ) : toP (List.replicate n 1) = J n := by
  induction n with
  | zero => simp [toP, J]
  | succ n ih => rw [List.replicate_succ, toP, ih, J_succ]; simp

/-! ### The kernel inequalities -/

/-- Differences of binomial coefficients. -/
noncomputable def bb (m : ℕ) : ℤ[X] := (1 - X) * (1+X)^(2*m)
/-- The kernel of the bad terms. -/
noncomputable def GG (m : ℕ) : ℤ[X] := (1+X)^(2*(m/3+1)) * (1+X^2)^(m+1-(m/3+1))
/-- Even interval. -/
noncomputable def E (n : ℕ) : ℤ[X] := expand ℤ 2 (J n)

lemma E_coeff (n i : ℕ) : (E n).coeff i = if 2 ∣ i ∧ i/2 < n then 1 else 0 := by
  rw [E, coeff_expand (by norm_num), J_coeff]; split_ifs <;> first | rfl | (exfalso; tauto)
lemma E_nn (n) : NN (E n) := (NN.J n).expand
lemma E_geom (n) : (1-X) * ((1+X) * E n) = 1 - X^(2*n) := by rw [E, J_double, J_geom]
lemma GG_nn (m) : NN (GG m) := (NN1X.pow _).mul (NN1X2.pow _)

lemma bb_zero (m : ℕ) : (bb m).coeff 0 = 1 := by simp [bb, coeff_zero_eq_eval_zero]
lemma bb_succ (m p : ℕ) : (bb m).coeff (p+1) = ((2*m).choose (p+1) : ℤ) - (2*m).choose p := by
  rw [bb, sub_mul, one_mul, coeff_sub, coeff_X_mul, coeff_one_add_X_pow, coeff_one_add_X_pow]

lemma coeff_mul_E_le {W : ℤ[X]} (hW : NN W) (n p : ℕ) : (W * E n).coeff p ≤ W.eval 1 := by
  rw [coeff_mul, eval_eq_sum_range' (n := max (p+1) (W.natDegree+1)) (by omega)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.sum_le_sum (g := fun i => W.coeff i * 1^i) fun i _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (le_max_left _ _))
      fun i _ _ => by simpa using hW i)
  rw [one_pow]
  refine mul_le_mul_of_nonneg_left ?_ (hW i)
  rw [E_coeff]; split_ifs <;> simp

lemma bb_top (k p : ℕ) (hk : 1 ≤ k) (hp : k + 1 ≤ p) (hp2 : p ≤ k + 3) :
    (4:ℤ)^(k+3) ≤ (k+3) * (k+4) * (bb (k+3)).coeff p := by
  have h0 : (4:ℤ)^(k+3) ≤ (k+3) * ((2*(k+3)).choose (k+3) : ℤ) := by
    have := (Nat.four_pow_lt_mul_centralBinom (k+3) (by omega)).le
    rw [Nat.centralBinom] at this; exact_mod_cast this
  have r1 := Nat.choose_succ_right_eq (2*(k+3)) (k+2)
  have r2 := Nat.choose_succ_right_eq (2*(k+3)) (k+1)
  have r3 := Nat.choose_succ_right_eq (2*(k+3)) k
  rw [show 2*(k+3) - (k+2) = k+4 by omega] at r1
  rw [show 2*(k+3) - (k+1) = k+5 by omega] at r2
  rw [show 2*(k+3) - k = k+6 by omega] at r3
  try simp only [add_assoc] at r1 r2 r3
  norm_num at r1 r2 r3
  have key : ((2*(k+3)).choose (k+3) : ℤ) ≤ (k+4) * (bb (k+3)).coeff p := by
    have : p = k+1 ∨ p = k+1+1 ∨ p = k+2+1 := by omega
    zify at r1 r2 r3
    rcases this with rfl | rfl | rfl <;> rw [bb_succ] <;> push_cast <;> (try simp only [add_assoc]) <;> norm_num <;>
    generalize ((2*(k+3)).choose (k+3) : ℤ) = c0 at * <;>
    generalize ((2*(k+3)).choose (k+2) : ℤ) = c1 at * <;>
    generalize ((2*(k+3)).choose (k+1) : ℤ) = c2 at * <;>
    generalize ((2*(k+3)).choose k : ℤ) = c3 at * <;>
    have hc : 0 ≤ c0 := by
        by_contra hneg
        have h5 : (0:ℤ) < 4^(k+3) := by positivity
        have h6 : ((k:ℤ)+3) * c0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        omega
    · refine le_of_mul_le_mul_left ?_ (show (0:ℤ) < (k+5)*(k+6) by positivity)
      have e : ((k:ℤ)+5)*(k+6)*((k+4)*(c2-c3)) = 5*(k+2)*(k+3)*c0 := by
        linear_combination (-5*(k+2):ℤ) * r1 - 5*(k+4)*r2 + (k+4)*(k+5)*r3
      rw [e]; refine mul_le_mul_of_nonneg_right ?_ hc; nlinarith
    · refine le_of_mul_le_mul_left ?_ (show (0:ℤ) < (k+5) by positivity)
      have e : ((k:ℤ)+5)*((k+4)*(c1-c2)) = 3*(k+3)*c0 := by
        linear_combination (-3:ℤ) * r1 + (k+4)*r2
      rw [e]; refine mul_le_mul_of_nonneg_right ?_ hc; linarith
    · have e : ((k:ℤ)+4)*(c0-c1) = c0 := by linear_combination r1
      rw [e]
  calc (4:ℤ)^(k+3) ≤ _ := h0
    _ ≤ (k+3) * ((k+4) * (bb (k+3)).coeff p) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

lemma GG_eval (m : ℕ) : (GG m).eval 1 = 2^(m+1+(m/3+1)) := by
  simp only [GG, eval_mul, eval_pow, eval_add, eval_one, eval_X, one_pow]
  norm_num
  rw [← pow_add]; congr 1; omega

lemma pow_aux1 (t : ℕ) (h : 13 ≤ t) : 5*(4*t+1)*(4*t+2) ≤ 2*2^t := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; nlinarith
lemma pow_aux2 (t : ℕ) (h : 10 ≤ t) : (2*t+2)*(4*t+3) ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; nlinarith
/-- crude: `m(m+1) ≤ 2^(m-m/3-2)` -/
lemma pow_aux3 (m : ℕ) (h : 17 ≤ m) : m*(m+1) ≤ 2^(m-m/3-2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 20 with h2 | h2
    · interval_cases m <;> norm_num
    · have := ih (m-3) (by omega) (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, m = j+3 := ⟨m-3, by omega⟩
      rw [show j+3-(j+3)/3-2 = (j-j/3-2)+2 by omega, pow_add]
      simp only [Nat.add_sub_cancel] at this
      nlinarith

/-- finite check for the base of the kernel inequality -/
def chkA (m : ℕ) : Bool :=
  let S := pwL 1 (2*(m/3+1)) (pwL 2 (m+1-(m/3+1)) (exL (List.replicate 9 1)))
  let A := pwL 1 (2*m) [1]
  (List.range (m+1)).all fun p => S.getD p 0 + (0 :: A).getD p 0 ≤ A.getD p 0

lemma chkA_ok (m : ℕ) (hm : m ≤ 16) (h : chkA m = true) (M : ℕ) : NT m (bb m - GG m * E M) := by
  have h1 : NT m (bb m - GG m * E 9) := by
    intro p hp
    simp only [chkA, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have h2 := h p (by omega)
    have e1 : GG m * E 9 = toP (pwL 1 (2*(m/3+1)) (pwL 2 (m+1-(m/3+1)) (exL (List.replicate 9 1)))) := by
      rw [toP_pwL, toP_pwL, toP_exL, toP_rep, GG, E, pow_one]; ring
    have e2 : ((1+X)^(2*m) : ℤ[X]) = toP (pwL 1 (2*m) [1]) := by
      rw [toP_pwL, pow_one]; simp [toP]
    have e3 : bb m = toP (pwL 1 (2*m) [1]) - toP (0 :: pwL 1 (2*m) [1]) := by
      rw [bb, e2, toP]; simp; ring
    rw [e1, e3, coeff_sub, coeff_sub, toP_coeff, toP_coeff, toP_coeff]
    zify at h2; linarith
  have h3 : NT m (E 9 - E M) := by
    intro p hp
    rw [coeff_sub, E_coeff, E_coeff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  convert h1.add (((GG_nn m).nt m).mul h3) using 1; ring

lemma kerA (m : ℕ) (hm : 14 ≤ m) (M : ℕ) : NT m (bb m - GG m * E M) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 17 with h2 | h2
    · have : m = 14 ∨ m = 15 ∨ m = 16 := by omega
      rcases this with rfl | rfl | rfl <;> exact chkA_ok _ (by norm_num) (by decide +kernel) M
    · obtain ⟨j, rfl⟩ : ∃ j, m = j+3 := ⟨m-3, by omega⟩
      intro p hp
      rcases le_or_gt p j with h | h
      · have h3 := ih j (by omega) (by omega)
        have h4 : NN ((1+X)^2 * (4*X+4*X^2+4*X^3) : ℤ[X]) := by
          have e : NN (4 : ℤ[X]) := by simpa using NN.nat 4
          exact (NN1X.pow 2).mul (((e.mul NN.X).add (e.mul (NN.X.pow 2))).add (e.mul (NN.X.pow 3)))
        have h5 := (((NN1X.pow 6).nt j).mul h3).add ((h4.mul ((GG_nn j).mul (E_nn M))).nt j)
        have := h5 p h
        convert this using 2
        have e1 : GG (j+3) = (1+X)^2 * (1+X^2)^2 * GG j := by
          unfold GG
          rw [show 2*((j+3)/3+1) = 2*(j/3+1) + 2 by omega,
            show j+3+1-((j+3)/3+1) = (j+1-(j/3+1)) + 2 by omega]; ring
        have e2 : bb (j+3) = (1+X)^6 * bb j := by unfold bb; ring
        rw [e1, e2]; ring
      · have h6 := coeff_mul_E_le (GG_nn (j+3)) M p
        rw [GG_eval] at h6
        have h7 := bb_top j p (by omega) (by omega) (by omega)
        have h8 := pow_aux3 (j+3) h2
        rw [coeff_sub]
        have h9 : (4:ℤ)^(j+3) = 2^(j+3-(j+3)/3-2) * 2^(j+3+1+((j+3)/3+1)) := by
          rw [← pow_add, show (4:ℤ) = 2^2 by norm_num, ← pow_mul]; congr 1; omega
        have h10 : ((j:ℤ)+3)*(j+4) ≤ 2^(j+3-(j+3)/3-2) := by
          have : (j+3)*(j+4) ≤ 2^(j+3-(j+3)/3-2) := h8
          exact_mod_cast this
        have h11 : ((j:ℤ)+3)*(j+4) * 2^(j+3+1+((j+3)/3+1)) ≤ (j+3)*(j+4) * (bb (j+3)).coeff p := by
          refine le_trans ?_ h7; rw [h9]
          exact mul_le_mul_of_nonneg_right h10 (by positivity)
        have := le_of_mul_le_mul_left h11 (by positivity)
        linarith

lemma choose_mono_half (n a b : ℕ) (h : a ≤ b) (hb : 2*b ≤ n+1) : n.choose a ≤ n.choose b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    refine (ih (by omega)).trans ?_
    rcases Nat.lt_or_ge b (n/2) with h | h
    · exact Nat.choose_le_succ_of_lt_half_left h
    · exact (Nat.choose_symm_of_eq_add (by omega)).le

lemma bb_id (m p : ℕ) (hp : p ≤ m) :
    (2*m+1) * (bb m).coeff p = (2*m+1-2*p) * ((2*m+1).choose p : ℤ) := by
  rcases p with _ | p
  · rw [bb_zero]; simp
  · have r := Nat.choose_succ_right_eq (2*m) p
    have r' : ((2*m).choose (p+1) : ℤ) * (p+1) = (2*m).choose p * (2*m-p) := by
      zify [show p ≤ 2*m by omega] at r; exact r
    rw [bb_succ, Nat.choose_succ_succ]; push_cast
    linear_combination 2 * r'

lemma bb_ge (m p : ℕ) (hp : p ≤ m) : ((2*m+1).choose p : ℤ) ≤ (2*m+1) * (bb m).coeff p := by
  rw [bb_id m p hp]
  have : (0:ℤ) ≤ (2*m+1).choose p := by positivity
  have h2 : (p:ℤ) ≤ m := by exact_mod_cast hp
  nlinarith

lemma bb_nn (m p : ℕ) (hp : p ≤ m) : 0 ≤ (bb m).coeff p := by
  have h := bb_ge m p hp
  have : (0:ℤ) ≤ (2*m+1).choose p := by positivity
  by_contra h2
  have : (2*(m:ℤ)+1) * (bb m).coeff p < 0 := mul_neg_of_pos_of_neg (by positivity) (by omega)
  linarith

lemma kerB (m M p : ℕ) (hp : p ≤ m) :
    ((1+X)^(2*m+2) * E M).coeff p ≤ (m+1)*(2*m+1) * (bb m).coeff p := by
  have e : ((1+X)^(2*m+2) * E M : ℤ[X]) = (1+X)^(2*m+1) * J (2*M) := by
    rw [← J_double, E]; ring
  rw [e, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ i ∈ Finset.range (p+1), ((1+X)^(2*m+1) : ℤ[X]).coeff i * (J (2*M)).coeff (p-i)
      ≤ ((2*m+1).choose p : ℤ) := by
    intro i hi
    have := Finset.mem_range.1 hi
    have h3 : ((2*m+1).choose i : ℤ) ≤ (2*m+1).choose p := by
      exact_mod_cast choose_mono_half _ i p (by omega) (by omega)
    rw [coeff_one_add_X_pow, J_coeff]
    split_ifs
    · simpa using h3
    · simp
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have h2 := bb_ge m p hp
  have h4 : (0:ℤ) ≤ (2*m+1).choose p := by positivity
  have h5 : ((p+1 : ℕ):ℤ) ≤ m+1 := by push_cast; have : (p:ℤ) ≤ m := by exact_mod_cast hp
                                      linarith
  calc _ ≤ ((m:ℤ)+1) * (2*m+1).choose p := mul_le_mul_of_nonneg_right h5 h4
    _ ≤ (m+1) * ((2*m+1) * (bb m).coeff p) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- the total kernel -/
noncomputable def HH (m : ℕ) : ℤ[X] := 2^(m/2) * GG m + (1+X)^(2*m+2)

lemma pow_nn (n : ℕ) : NN (2^n) := by
  have : NN (2:ℤ[X]) := by simpa using NN.nat 2
  exact this.pow n
lemma HH_nn (m) : NN (HH m) := ((pow_nn _).mul (GG_nn m)).add (NN1X.pow _)

lemma coeff_two_pow_mul (n : ℕ) (f : ℤ[X]) (k : ℕ) : (2^n * f).coeff k = 2^n * f.coeff k := by
  rw [show (2^n : ℤ[X]) = C (2^n) by simp, coeff_C_mul]

lemma HH_low (m M p : ℕ) (hm : 52 ≤ m) (hp : p ≤ m) :
    (HH m * E M).coeff p ≤ 2 * 2^(m/2) * (bb m).coeff p := by
  have h1 := kerA m (by omega) M p hp
  have h2 := kerB m M p hp
  have h3 := bb_nn m p hp
  have h4 : ((m:ℤ)+1)*(2*m+1) ≤ 2^(m/2) := by
    have := pow_aux2 (m/2) (by omega)
    have h5 : (m+1)*(2*m+1) ≤ (2*(m/2)+2)*(4*(m/2)+3) := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast h5.trans this
  rw [coeff_sub] at h1
  rw [HH, add_mul, coeff_add, mul_assoc, coeff_two_pow_mul]
  have h5 : (2:ℤ)^(m/2) * (GG m * E M).coeff p ≤ 2^(m/2) * (bb m).coeff p :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 := mul_le_mul_of_nonneg_right h4 h3
  linarith

lemma HH_tot (m : ℕ) (hm : 52 ≤ m) (p : ℕ) (hp : m ≤ p + 1) (hp2 : p ≤ m) :
    (1 + 2^(m/2/2)) * (HH m).eval 1 ≤ 2 * 2^(m/2) * (bb m).coeff p := by
  have e : (HH m).eval 1 = 2^(m/2) * 2^(m+1+(m/3+1)) + 2^(2*m+2) := by
    rw [HH, eval_add, eval_mul, GG_eval]
    simp only [eval_pow, eval_add, eval_one, eval_X, eval_ofNat]; norm_num
  obtain ⟨k, rfl⟩ : ∃ k, m = k+3 := ⟨m-3, by omega⟩
  have hb := bb_top k p (by omega) (by omega) (by omega)
  set m := k+3 with hmdef
  have hmz : (m:ℤ) = k+3 := by rw [hmdef]; push_cast; ring
  have h1 : (2:ℤ)^(m/2) * 2^(m+1+(m/3+1)) * 8 ≤ 4^m := by
    rw [← pow_add, show (8:ℤ) = 2^3 by norm_num, ← pow_add, show (4:ℤ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2:ℤ)^(2*m+2) = 4 * 4^m := by rw [pow_add, pow_mul]; norm_num; ring
  have h3 : (8:ℤ) ≤ 2^(m/2/2) := by
    rw [show (8:ℤ) = 2^3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : 5*((m:ℤ)*(m+1)) ≤ 2 * 2^(m/2 - m/2/2) := by
    have h5 := pow_aux1 (m/2-m/2/2) (by omega)
    have h6 : m*(m+1) ≤ (4*(m/2-m/2/2)+1)*(4*(m/2-m/2/2)+2) := Nat.mul_le_mul (by omega) (by omega)
    have h7 : 5*(m*(m+1)) ≤ 2*2^(m/2 - m/2/2) := by
      refine le_trans ?_ h5; rw [mul_assoc]; exact Nat.mul_le_mul_left _ h6
    exact_mod_cast h7
  have h8 : (2:ℤ)^(m/2) = 2^(m/2/2) * 2^(m/2-m/2/2) := by rw [← pow_add]; congr 1; omega
  rw [e, h2]
  set q : ℤ := 2^(m/2/2)
  set r : ℤ := 2^(m/2-m/2/2)
  set F : ℤ := 4^m with hF
  have hFpos : 0 < F := by rw [hF]; positivity
  have hq : 0 < q := by positivity
  have h9 : 8 * (2^(m/2) * 2^(m+1+(m/3+1)) + 4 * F) ≤ 33 * F := by linarith
  have h10 : 64 * ((1+q) * (2^(m/2) * 2^(m+1+(m/3+1)) + 4 * F)) ≤ 297 * (q * F) := by
    have a1 : 0 ≤ 1 + q := by linarith
    have a2 := mul_le_mul_of_nonneg_left h9 a1
    have a3 : 8*(1+q) * F ≤ 9 * q * F := mul_le_mul_of_nonneg_right (by linarith) hFpos.le
    nlinarith
  have hmm : (0:ℤ) < m*(m+1) := by rw [hmz]; positivity
  refine le_of_mul_le_mul_left ?_ (show (0:ℤ) < 64*(m*(m+1)) by linarith)
  have hb' : F ≤ m*(m+1) * (bb m).coeff p := by
    rw [hmz]; convert hb using 1; ring
  calc 64*((m:ℤ)*(m+1)) * ((1+q) * (2^(m/2) * 2^(m+1+(m/3+1)) + 4 * F))
      = (m*(m+1)) * (64 * ((1+q) * (2^(m/2) * 2^(m+1+(m/3+1)) + 4 * F))) := by ring
    _ ≤ (m*(m+1)) * (297 * (q*F)) := mul_le_mul_of_nonneg_left h10 hmm.le
    _ ≤ 64 * (5*(m*(m+1))) * (q*F) := by
        have : 0 ≤ (m*(m+1):ℤ) * (q*F) := by positivity
        nlinarith
    _ ≤ 64 * (2 * r) * (q * F) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 128 * (q*r) * F := by ring
    _ ≤ 128 * (q*r) * (m*(m+1) * (bb m).coeff p) := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by rw [h8]; ring

/-- increments of the binomial-times-interval terms -/
lemma U_inc (m n p : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : p + 1 ≤ m + n) :
    0 ≤ (bb m * E n).coeff p ∧ (p ≤ m → (bb m).coeff p ≤ (bb m * E n).coeff p) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
  have e1 : bb (j+1) * E n = (1+X)^(2*j+1) - (1+X)^(2*j+1) * X^(2*n) := by
    have := E_geom n
    calc _ = (1+X)^(2*j+1) * ((1-X)*((1+X) * E n)) := by unfold bb; ring
      _ = _ := by rw [this]; ring
  have e2 : bb (j+1) = (1+X)^(2*j+1) - (1+X)^(2*j+1) * X^2 := by unfold bb; ring
  rw [e1, e2]
  simp only [coeff_sub, coeff_mul_X_pow', coeff_one_add_X_pow]
  have mono : ∀ a b, a ≤ b → 2*b ≤ 2*j+1+1 → ((2*j+1).choose a : ℤ) ≤ (2*j+1).choose b :=
    fun a b h h' => by exact_mod_cast choose_mono_half _ a b h h'
  have pos : ∀ a, (0:ℤ) ≤ (2*j+1).choose a := fun a => by positivity
  constructor
  · by_cases h : 2*n ≤ p
    · rw [ite_eq_left h]
      rcases le_or_gt p (j+1) with h1 | h1
      · have := mono (p-2*n) p (by omega) (by omega); linarith
      · have hs : (2*j+1).choose p = (2*j+1).choose (2*j+1-p) := (Nat.choose_symm (by omega)).symm
        rw [hs]; have := mono (p-2*n) (2*j+1-p) (by omega) (by omega); linarith
    · rw [ite_eq_right h]; have := pos p; linarith
  · intro h1
    by_cases h : 2*n ≤ p
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      have := mono (p-2*n) (p-2) (by omega) (by omega); linarith
    · rw [ite_eq_right h]
      have := pos (p-2)
      split_ifs <;> linarith

/-- The main inductive step. -/
lemma main_step (m : ℕ) (hm : 52 ≤ m)
    (hgood : ∀ a < m, Mono (cc a) (N a))
    (hs : ∀ s < cc (m/2), (N (m/2)).coeff s ≤
      2^(m/2/2) * ((N (m/2)).coeff (s+1) - (N (m/2)).coeff s))
    (k : ℕ) (hk : k < cc m) :
    (N m).coeff k ≤ 2^(m/2) * ((N m).coeff (k+1) - (N m).coeff k) := by
  set c := cc (m/2) with hc
  set F := N (m/2) with hF
  have hcm : cc m = m + 2*c := cc_eq m
  have hFm : Mono c F := hgood _ (by omega)
  set R : ℤ := 2^(m/2) with hR
  have hRpos : 0 < R := by positivity
  -- the split
  set Bad := ∑ a ∈ Finset.range (m/3+1), Tau a m with hBad
  set Good := ∑ a ∈ Finset.Ico (m/3+1) m, Tau a m with hGood
  set U := (1+X)^(2*m) * expand ℤ 2 F with hU
  have hsplit : N m = Bad + Good + U := by
    rw [N_eq, Finset.sum_range_succ, hBad, hGood, Finset.sum_range_add_sum_Ico _ (by omega)]
    congr 1; simp [Tau, hU, hF]
  have hBnn : NN Bad := NN.sum _ _ fun _ _ => Tau_nn _ _
  have hGm : Good.coeff k ≤ Good.coeff (k+1) := by
    refine SU_coeff (D := 2 * cc m) (sum_mem fun a ha => ?_) k (by omega)
    have := Finset.mem_Ico.1 ha
    exact Tau_good a m (by omega) (by omega) (hgood _ (by omega))
  -- domination
  have hdom : 2 * (R * Bad.coeff k + (N m).coeff k) ≤ (HH m * expand ℤ 2 F).coeff (k+1) := by
    have h1 := sum_dom m (m/3+1) (by omega)
    have h2 := sum_dom m (m+1) le_rfl
    rw [← N_eq, Nat.sub_self, pow_zero, mul_one] at h2
    have h3 := (((pow_nn (m/2)).mul h1).add h2) (k+1)
    have e : 2^(m/2) * ((1+X)^(2*(m/3+1)) * (1+X^2)^(m+1-(m/3+1)) * expand ℤ 2 (N (m/2))
        - 2 * X * ∑ a ∈ Finset.range (m/3+1), Tau a m) + ((1+X)^(2*(m+1)) * expand ℤ 2 (N (m/2))
        - 2 * X * N m) = HH m * expand ℤ 2 F - X * (2^1 * (2^(m/2) * Bad + N m)) := by
      rw [HH, GG]; ring
    rw [e, coeff_sub, coeff_X_mul, coeff_two_pow_mul, coeff_add, coeff_two_pow_mul] at h3
    rw [pow_one] at h3; linarith
  -- decomposition of F
  have hdec : expand ℤ 2 F = ∑ s ∈ Finset.range (c+1), C (del F s) * (X^(2*s) * E (2*c+1-2*s)) := by
    have h0 : F = _ := decomp (N_sy (m/2))
    conv_lhs => rw [h0]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_mul, expand_C, map_pow, expand_X, ← pow_mul, E]
  have hsumc : ∀ W : ℤ[X], (W * expand ℤ 2 F).coeff (k+1) = ∑ s ∈ Finset.range (c+1),
      del F s * (if 2*s ≤ k+1 then (W * E (2*c+1-2*s)).coeff (k+1-2*s) else 0) := by
    intro W
    rw [hdec, Finset.mul_sum, csum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show W * (C (del F s) * (X^(2*s) * E (2*c+1-2*s))) =
      C (del F s) * (X^(2*s) * (W * E (2*c+1-2*s))) by ring, coeff_C_mul, coeff_X_pow_mul']
  have hdel : ∀ s ≤ c, 0 ≤ del F s := fun s h => del_nn (N_nn _) hFm s h
  have hyn : ∀ s ≤ c, 2*s ≤ k+1 → 0 ≤ (bb m * E (2*c+1-2*s)).coeff (k+1-2*s) := fun s h h' =>
    (U_inc m _ _ (by omega) (by omega) (by omega)).1
  -- the terms of small index difference
  have hlow : ∀ s ≤ c, k+1 ≤ m + 2*s →
      del F s * (if 2*s ≤ k+1 then (HH m * E (2*c+1-2*s)).coeff (k+1-2*s) else 0) ≤
      2 * R * (del F s * (if 2*s ≤ k+1 then (bb m * E (2*c+1-2*s)).coeff (k+1-2*s) else 0)) := by
    intro s h h'
    split_ifs with h2
    · have h3 := HH_low m (2*c+1-2*s) (k+1-2*s) hm (by omega)
      have h4 := (U_inc m (2*c+1-2*s) (k+1-2*s) (by omega) (by omega) (by omega)).2 (by omega)
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*R by positivity)
      have h6 := mul_le_mul_of_nonneg_left (h3.trans h5) (hdel s h)
      linarith
    · simp
  have hmain : (HH m * expand ℤ 2 F).coeff (k+1) ≤ 2 * R * (bb m * expand ℤ 2 F).coeff (k+1) := by
    rw [hsumc, hsumc, Finset.mul_sum]
    rcases le_or_gt (k+1) m with h | h
    · exact Finset.sum_le_sum fun s hs => hlow s (by have := Finset.mem_range.1 hs; omega) (by omega)
    · obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, t + 1 ≤ c ∧ k+1 ≤ m + 2*(t+1) ∧ m + 2*(t+1) ≤ k+2 :=
        ⟨(k+1-m+1)/2-1, by omega, by omega, by omega⟩
      rw [← Finset.sum_range_add_sum_Ico _ (show t+2 ≤ c+1 by omega),
        ← Finset.sum_range_add_sum_Ico _ (show t+2 ≤ c+1 by omega)]
      refine add_le_add ?_ (Finset.sum_le_sum fun s hs => by
        have := Finset.mem_Ico.1 hs; exact hlow s (by omega) (by omega))
      rw [show t+2 = t+1+1 by ring, Finset.sum_range_succ _ (t+1), Finset.sum_range_succ _ (t+1)]
      have htot : ∀ s ≤ c, del F s * (if 2*s ≤ k+1 then (HH m * E (2*c+1-2*s)).coeff (k+1-2*s) else 0)
          ≤ del F s * (HH m).eval 1 := by
        intro s h
        refine mul_le_mul_of_nonneg_left ?_ (hdel s h)
        have h0 := coeff_mul_E_le (HH_nn m) (2*c+1-2*s) (k+1-2*s)
        split_ifs
        · exact h0
        · exact (((HH_nn m).mul (E_nn _)) _).trans h0
      have hK : 0 ≤ (HH m).eval 1 :=
        (((HH_nn m).mul (E_nn 0)) 0).trans (coeff_mul_E_le (HH_nn m) 0 0)
      have q1 : ∑ s ∈ Finset.range (t+1), del F s * (if 2*s ≤ k+1 then
          (HH m * E (2*c+1-2*s)).coeff (k+1-2*s) else 0) ≤ F.coeff t * (HH m).eval 1 := by
        rw [← del_sum F t, Finset.sum_mul]
        exact Finset.sum_le_sum fun s hs => htot s (by have := Finset.mem_range.1 hs; omega)
      have q2 := htot (t+1) ht1
      have q3 : F.coeff t ≤ 2^(m/2/2) * del F (t+1) := by
        have := hs t (by omega); simpa [del] using this
      have q4 := HH_tot m hm (k+1-2*(t+1)) (by omega) (by omega)
      have q5 := (U_inc m (2*c+1-2*(t+1)) (k+1-2*(t+1)) (by omega) (by omega) (by omega)).2 (by omega)
      have q6 : 0 ≤ ∑ s ∈ Finset.range (t+1), 2 * R * (del F s * (if 2*s ≤ k+1 then
          (bb m * E (2*c+1-2*s)).coeff (k+1-2*s) else 0)) := by
        refine Finset.sum_nonneg fun s hs => ?_
        have := Finset.mem_range.1 hs
        rw [ite_eq_left (by omega)]
        exact mul_nonneg (by positivity) (mul_nonneg (hdel s (by omega)) (hyn s (by omega) (by omega)))
      have q7 := mul_le_mul_of_nonneg_right q3 hK
      have q8 := mul_le_mul_of_nonneg_left
        (q4.trans (mul_le_mul_of_nonneg_left q5 (show 0 ≤ 2*R by positivity))) (hdel (t+1) ht1)
      rw [ite_eq_left (show 2*(t+1) ≤ k+1 by omega)] at q2 ⊢
      rw [ite_eq_left (show 2*(t+1) ≤ k+1 by omega)]
      nlinarith
  have hUd : (bb m * expand ℤ 2 F).coeff (k+1) = U.coeff (k+1) - U.coeff k := by
    rw [show bb m * expand ℤ 2 F = U - X * U by rw [bb, hU]; ring, coeff_sub, coeff_X_mul]
  rw [hUd] at hmain
  have f1 : (N m).coeff (k+1) = Bad.coeff (k+1) + Good.coeff (k+1) + U.coeff (k+1) := by
    rw [hsplit, coeff_add, coeff_add]
  have f2 : (N m).coeff k = Bad.coeff k + Good.coeff k + U.coeff k := by
    rw [hsplit, coeff_add, coeff_add]
  have f3 := hBnn (k+1)
  have f4 : R * (U.coeff (k+1) - U.coeff k - Bad.coeff k) ≤
      R * ((N m).coeff (k+1) - (N m).coeff k) :=
    mul_le_mul_of_nonneg_left (by rw [f1, f2]; linarith) hRpos.le
  linarith


/-! ### The finite base -/

/-- multiply by `expand (X ↦ X^k)` of `J (L l)`; `f` is fuel -/
def mulA : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, p => p
  | f+1, k, l, p => if l % 2 = 1 then pwL k 1 p else pwL k 1 (mulA f (2*k) (l/2) p)

lemma toP_mulA (f k l : ℕ) (p : List ℕ) (h : l ≤ f) (hl : 0 < l) (hk : 0 < k) :
    toP (mulA f k l p) = expand ℤ k (J (L l)) * toP p := by
  induction f generalizing k l with
  | zero => omega
  | succ f ih =>
    rw [mulA]
    split_ifs with h1
    · obtain ⟨r, rfl⟩ : ∃ r, l = 2*r+1 := ⟨l/2, by omega⟩
      rw [toP_pwL, L_odd, J_two]; simp
    · obtain ⟨r, rfl⟩ : ∃ r, l = 2*r := ⟨l/2, by omega⟩
      rw [toP_pwL, show 2*r/2 = r by omega, ih (2*k) r (by omega) (by omega) (by omega),
        L_even r (by omega), ← J_double, map_mul, expand_expand, mul_comm k 2]
      simp; ring

/-- `[N m, N (m-1), ..., N 0]` as coefficient lists -/
def tab : ℕ → List (List ℕ)
  | 0 => [[1]]
  | m+1 => let t := tab m
    addL (mulA (m+1) 2 (m+1) (t.headD [])) (pwL 1 (2*(m+1)) (exL (t.getD (m - (m+1)/2) []))) :: t

lemma tab_ok (m : ℕ) : ∀ i ≤ m, toP ((tab m).getD i []) = N (m-i) := by
  induction m with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            simp [tab, toP, N_zero]
  | succ m ih =>
    intro i hi
    rcases i with _ | i
    · have h0 := ih 0 (by omega)
      have h1 := ih (m - (m+1)/2) (by omega)
      rw [show m - (m - (m+1)/2) = (m+1)/2 by omega] at h1
      have h2 : (tab m).headD [] = (tab m).getD 0 [] := by cases tab m <;> simp
      simp only [tab, List.getD_cons_zero, Nat.sub_zero]
      rw [toP_addL, toP_mulA _ _ _ _ le_rfl (by omega) (by norm_num), toP_pwL, toP_exL, h1, h2, h0,
        N_succ, pow_one, Nat.sub_zero]
    · have := ih i (by omega)
      simp only [tab, List.getD_cons_succ]
      rw [this]; congr 1; omega

/-- the first `n` steps satisfy `a (R+e) ≤ R b`: slope `1/R` for `e = 1`, monotone for `e = 0` -/
def incr (e R : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, a :: b :: l => decide (a * (R+e) ≤ R * b) && incr e R n (b :: l)
  | _+1, _ => false

lemma incr_ok (e R n : ℕ) (l : List ℕ) (h : incr e R n l = true) :
    ∀ k < n, l.getD k 0 * (R+e) ≤ R * l.getD (k+1) 0 := by
  induction n generalizing l with
  | zero => intro k hk; omega
  | succ n ih =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [incr] at h
    · simp [incr] at h
    · simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
      intro k hk
      rcases k with _ | k
      · simpa using h.1
      · have := ih _ h.2 k (by omega); simpa using this

/-- `cc` with fuel, for evaluation -/
def ccF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => if m = 0 then 0 else m + 2 * ccF f (m/2)

lemma ccF_eq (f m : ℕ) (h : m < f) : ccF f m = cc m := by
  induction f generalizing m with
  | zero => omega
  | succ f ih =>
    rw [ccF]; split_ifs with h0
    · subst h0; simp [cc]
    · rw [ih _ (by omega), cc_eq m]

/-- all checks: entry `i` of the table is `N (m-i)` -/
def chkAll (m : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, l :: t => (if 22 ≤ m - i then incr 1 (2^((m-i)/2)) (ccF (m-i+1) (m-i)) l else incr 0 1 (ccF (m-i+1) (m-i)) l) && chkAll m (i+1) t

lemma chkAll_ok (m i : ℕ) (t : List (List ℕ)) (h : chkAll m i t = true) :
    ∀ j < t.length, (if 22 ≤ m - (i+j) then
      incr 1 (2^((m-(i+j))/2)) (ccF (m-(i+j)+1) (m-(i+j))) (t.getD j [])
      else incr 0 1 (ccF (m-(i+j)+1) (m-(i+j))) (t.getD j [])) = true := by
  induction t generalizing i with
  | nil => intro j hj; simp at hj
  | cons l t ih =>
    simp only [chkAll, Bool.and_eq_true] at h
    intro j hj
    rcases j with _ | j
    · simpa using h.1
    · have := ih (i+1) h.2 j (by simpa using hj)
      rw [show i+1+j = i+(j+1) by ring] at this; simpa using this

lemma tab_len (m : ℕ) : (tab m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tab, ih]

lemma base_chk : chkAll 51 0 (tab 51) = true := by decide +kernel

lemma slope_mono {m : ℕ} {R : ℤ} (hR : 0 < R)
    (h : ∀ k < cc m, (N m).coeff k ≤ R * ((N m).coeff (k+1) - (N m).coeff k)) :
    Mono (cc m) (N m) := by
  intro k hk
  have h1 := h k hk
  have h2 := N_nn m k
  by_contra h3
  have : R * ((N m).coeff (k+1) - (N m).coeff k) < 0 := mul_neg_of_pos_of_neg hR (by omega)
  omega

lemma base (m : ℕ) (hm : m ≤ 51) : Mono (cc m) (N m) ∧
    (22 ≤ m → ∀ k < cc m, (N m).coeff k ≤ 2^(m/2) * ((N m).coeff (k+1) - (N m).coeff k)) := by
  have h1 := chkAll_ok 51 0 _ base_chk (51-m) (by rw [tab_len]; omega)
  rw [show 51 - (0 + (51-m)) = m by omega, ccF_eq _ _ (by omega)] at h1
  have h3 := tab_ok 51 (51-m) (by omega)
  rw [show 51-(51-m) = m by omega] at h3
  by_cases h : 22 ≤ m
  · rw [ite_eq_left h] at h1
    have key : ∀ k < cc m, (N m).coeff k ≤ 2^(m/2) * ((N m).coeff (k+1) - (N m).coeff k) := by
      intro k hk
      have h2 := incr_ok _ _ _ _ h1 k hk
      rw [← h3, toP_coeff, toP_coeff]
      zify at h2; push_cast at h2; linarith
    exact ⟨slope_mono (by positivity) key, fun _ => key⟩
  · rw [ite_eq_right h] at h1
    refine ⟨fun k hk => ?_, fun h' => absurd h' h⟩
    have h2 := incr_ok _ _ _ _ h1 k hk
    rw [← h3, toP_coeff, toP_coeff]
    zify at h2; push_cast at h2; linarith

lemma N_main (m : ℕ) : Mono (cc m) (N m) ∧
    (22 ≤ m → ∀ k < cc m, (N m).coeff k ≤ 2^(m/2) * ((N m).coeff (k+1) - (N m).coeff k)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases le_or_gt m 51 with h | h
    · exact base m h
    · have := main_step m (by omega) (fun a ha => (ih a ha).1) ((ih (m/2) (by omega)).2 (by omega))
      exact ⟨slope_mono (by positivity) this, fun _ => this⟩

end Swarm
