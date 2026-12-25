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

end Swarm
