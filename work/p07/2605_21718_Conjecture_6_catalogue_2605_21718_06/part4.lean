
/-! ### From binary partitions to the recursion -/

lemma mem_B {n : ℕ} {la : n.Partition} : la ∈ B n ↔ ∀ i ∈ la.parts, ∃ k : ℕ, i = 2 ^ k := by
  simp [B]
lemma mem_allowed {n i : ℕ} : i ∈ allowed n ↔ (1 ≤ i ∧ i ≤ n) ∧ ∃ k : ℕ, i = 2 ^ k := by
  simp [allowed]

/-- weighted sum over binary partitions -/
noncomputable def Z (n : ℕ) (w : ℕ → ℚ) : ℚ := ∑ la ∈ B n, (la.parts.map w).prod

/-- add a part 1 -/
def addOne {n : ℕ} (la : n.Partition) : (n+1).Partition where
  parts := 1 ::ₘ la.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | h
    · exact one_pos
    · exact la.parts_pos h
  parts_sum := by rw [Multiset.sum_cons, la.parts_sum, add_comm]

/-- double all parts -/
def dbl {n : ℕ} (la : n.Partition) : (2*n).Partition where
  parts := la.parts.map (fun i => 2*i)
  parts_pos := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    have := la.parts_pos hj; omega
  parts_sum := by rw [Multiset.sum_map_mul_left, Multiset.map_id', la.parts_sum]

lemma part_ext {n : ℕ} {a b : n.Partition} (h : a.parts = b.parts) : a = b := by
  cases a; cases b; simp_all

lemma Z_ones (n : ℕ) (w : ℕ → ℚ) :
    ∑ la ∈ (B (n+1)).filter (fun la => 1 ∈ la.parts), (la.parts.map w).prod = w 1 * Z n w := by
  rw [Z, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun la _ => addOne la) ?_ ?_ ?_ ?_
  · intro la h
    rw [Finset.mem_filter, mem_B]
    refine ⟨fun i hi => ?_, by simp [addOne]⟩
    rcases Multiset.mem_cons.1 hi with rfl | h'
    · exact ⟨0, rfl⟩
    · exact mem_B.1 h i h'
  · intro a _ b _ h
    have := congrArg Nat.Partition.parts h
    exact part_ext (by simpa [addOne] using this)
  · intro mu h
    rw [Finset.mem_filter, mem_B] at h
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h.2
    refine ⟨⟨t, fun {i} hi => mu.parts_pos (by rw [ht]; exact Multiset.mem_cons_of_mem hi), ?_⟩, ?_, ?_⟩
    · have := mu.parts_sum; rw [ht, Multiset.sum_cons] at this; omega
    · rw [mem_B]; exact fun i hi => h.1 i (by rw [ht]; exact Multiset.mem_cons_of_mem hi)
    · exact part_ext ht.symm
  · intro la _; simp [addOne]

lemma even_of_bin {n : ℕ} {mu : n.Partition} (h : mu ∈ B n) (h1 : 1 ∉ mu.parts) :
    ∀ i ∈ mu.parts, 2 * (i/2) = i ∧ ∃ k : ℕ, i/2 = 2^k := by
  intro i hi
  obtain ⟨k, rfl⟩ := mem_B.1 h i hi
  rcases k with _ | k
  · exact absurd hi h1
  · rw [pow_succ]; exact ⟨by omega, k, by omega⟩

lemma Z_noones (n : ℕ) (w : ℕ → ℚ) :
    ∑ la ∈ (B (2*n)).filter (fun la => 1 ∉ la.parts), (la.parts.map w).prod
      = Z n (fun i => w (2*i)) := by
  rw [Z]
  symm
  refine Finset.sum_bij (fun la _ => dbl la) ?_ ?_ ?_ ?_
  · intro la h
    rw [Finset.mem_filter, mem_B]
    refine ⟨fun i hi => ?_, fun hi => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
      obtain ⟨k, rfl⟩ := mem_B.1 h j hj
      exact ⟨k+1, by rw [pow_succ]; ring⟩
    · obtain ⟨j, hj, h2⟩ := Multiset.mem_map.1 hi
      omega
  · intro a _ b _ h
    have := congrArg Nat.Partition.parts h
    exact part_ext (Multiset.map_injective (fun x y h => by simpa using h) this)
  · intro mu h
    rw [Finset.mem_filter] at h
    have h2 := even_of_bin h.1 h.2
    have h3 : (mu.parts.map (fun i => i/2)).map (fun i => 2*i) = mu.parts := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id mu.parts]
      exact Multiset.map_congr rfl fun i hi => (h2 i hi).1
    refine ⟨⟨mu.parts.map (fun i => i/2), ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
      have := mu.parts_pos hj; have := (h2 j hj).1; omega
    · have h4 := mu.parts_sum
      rw [← h3, Multiset.sum_map_mul_left, Multiset.map_id'] at h4; omega
    · rw [mem_B]; intro i hi
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
      exact (h2 j hj).2
    · exact part_ext h3
  · intro la _; simp [dbl, Multiset.map_map, Function.comp_def]

lemma Z_odd (n : ℕ) (w : ℕ → ℚ) : Z (2*n+1) w = w 1 * Z (2*n) w := by
  rw [← Z_ones, Z, ← Finset.sum_filter_add_sum_filter_not (B (2*n+1)) (fun la => 1 ∈ la.parts)]
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun mu h => ?_
  rw [Finset.mem_filter] at h
  have h2 := even_of_bin h.1 h.2
  have h3 : 2 ∣ mu.parts.sum := Multiset.dvd_sum fun i hi => ⟨i/2, (h2 i hi).1.symm⟩
  rw [mu.parts_sum] at h3; omega

lemma Z_even (n : ℕ) (w : ℕ → ℚ) :
    Z (2*(n+1)) w = w 1 * Z (2*n+1) w + Z (n+1) (fun i => w (2*i)) := by
  rw [← Z_ones, ← Z_noones, Z, ← Finset.sum_filter_add_sum_filter_not (B (2*(n+1))) (fun la => 1 ∈ la.parts)]
  rfl

lemma Z_zero (w : ℕ → ℚ) : Z 0 w = 1 := by
  have : B 0 = {default} := by
    ext la; rw [mem_B, Finset.mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    rintro rfl i hi
    have h0 := (default : Nat.Partition 0).parts_sum
    have h1 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) i hi
    have h2 := (default : Nat.Partition 0).parts_pos hi
    omega
  rw [Z, this, Finset.sum_singleton]
  have h : (default : Nat.Partition 0).parts = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun i hi => ?_
    have h0 := (default : Nat.Partition 0).parts_sum
    have h1 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) i hi
    have h2 := (default : Nat.Partition 0).parts_pos hi
    omega
  rw [h]; simp

/-- the denominator, evaluated -/
noncomputable def dn (n : ℕ) (x : ℚ) : ℚ := ∏ i ∈ allowed n, (1 + x^i)^(n/i)

lemma allowed_rec (n e : ℕ) (he : e < 2) (h : 0 < 2*n+e) :
    allowed (2*n+e) = insert 1 ((allowed n).image (fun i => 2*i)) := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_image, mem_allowed]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    rcases k with _ | k
    · left; rfl
    · right; rw [pow_succ] at h2 ⊢
      exact ⟨2^k, ⟨⟨Nat.one_le_two_pow, by omega⟩, k, rfl⟩, by ring⟩
  · rintro (rfl | ⟨j, ⟨⟨h1, h2⟩, k, rfl⟩, rfl⟩)
    · exact ⟨⟨le_rfl, by omega⟩, 0, rfl⟩
    · exact ⟨⟨by omega, by omega⟩, k+1, by rw [pow_succ]; ring⟩

lemma dn_rec (n e : ℕ) (he : e < 2) (x : ℚ) : dn (2*n+e) x = (1+x)^(2*n+e) * dn n (x^2) := by
  rcases Nat.eq_zero_or_pos (2*n+e) with h | h
  · obtain rfl : n = 0 := by omega
    obtain rfl : e = 0 := by omega
    simp [dn, allowed]
  rw [dn, allowed_rec n e he h, Finset.prod_insert, Finset.prod_image, dn]
  · rw [pow_one, Nat.div_one]; congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← pow_mul, ← Nat.div_div_eq_div_mul, show (2*n+e)/2 = n by omega]
  · intro a _ b _ h; simpa using h
  · simp only [Finset.mem_image, not_exists, not_and]; intro i _; omega

lemma dn_succ (m : ℕ) : ∀ y : ℤ, dn (m+1) y = dn m y * ((J (L (m+1))).eval y : ℤ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · have h1 := dn_rec r 1 (by norm_num) y
      have h2 := dn_rec r 0 (by norm_num) y
      rw [add_zero] at h2
      rw [h1, h2, L_odd, J_two]; simp; ring
    · have h1 := dn_rec (r+1) 0 (by norm_num) y
      have h2 := dn_rec r 1 (by norm_num) y
      rw [add_zero] at h1
      have h3 := ih r (by omega) (y^2)
      push_cast at h3
      rw [show 2*r+1+1 = 2*(r+1) by ring, h1, h2, L_even _ (by omega), ← J_double, h3,
        eval_mul, expand_eval]
      simp; ring

lemma dnZ (n : ℕ) : ∀ x : ℤ, 0 < x →
    dn n x * Z n (fun i => (1 + (x:ℚ)^i)⁻¹) = ((N (n/2)).eval x : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    have hxq : (0:ℚ) < x := by exact_mod_cast hx
    have h1x : (1 + (x:ℚ)) ≠ 0 := by positivity
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · simp [Z_zero, N_zero, dn, allowed]
      · have a1 := ih (2*m+1) (by omega) x hx
        have a2 := ih (m+1) (by omega) (x^2) (by positivity)
        have h1 := dn_rec (m+1) 0 (by norm_num) x
        have h2 := dn_rec m 1 (by norm_num) x
        have h3 := dn_succ m (x^2)
        rw [add_zero] at h1
        rw [show (2*m+1)/2 = m by omega] at a1
        push_cast at a2 h3
        have e : (fun i => (1 + (x:ℚ)^(2*i))⁻¹) = fun i => (1 + ((x:ℚ)^2)^i)⁻¹ := by
          funext i; rw [pow_mul]
        rw [Z_even, e, show 2*(m+1)/2 = m+1 by omega, N_succ, mul_add]
        have b1 : dn (2*(m+1)) x * ((1 + (x:ℚ)^1)⁻¹ * Z (2*m+1) (fun i => (1 + (x:ℚ)^i)⁻¹))
            = ((J (L (m+1))).eval (x^2) : ℤ) * ((N m).eval x : ℤ) := by
          rw [← a1, h1, h2, h3, pow_one]; field_simp; ring
        have b2 : dn (2*(m+1)) x * Z (m+1) (fun i => (1 + ((x:ℚ)^2)^i)⁻¹)
            = (1+(x:ℚ))^(2*(m+1)) * ((N ((m+1)/2)).eval (x^2) : ℤ) := by
          rw [← a2, h1]; ring
        rw [b1, b2]
        simp only [eval_add, eval_mul, expand_eval, eval_pow, eval_one, eval_X]
        push_cast; ring
    · have a1 := ih (2*m) (by omega) x hx
      have h1 := dn_rec m 1 (by norm_num) x
      have h2 := dn_rec m 0 (by norm_num) x
      rw [add_zero] at h2
      rw [show (2*m+1)/2 = m by omega, Z_odd]
      rw [show 2*m/2 = m by omega] at a1
      rw [← a1, h1, h2, pow_one]; field_simp

lemma count_le {n : ℕ} (la : n.Partition) (i : ℕ) (hi : 0 < i) : la.parts.count i ≤ n / i := by
  rw [Nat.le_div_iff_mul_le hi]
  have h : Multiset.replicate (la.parts.count i) i ≤ la.parts := Multiset.le_count_iff_replicate_le.1 le_rfl
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 h
  have h2 := la.parts_sum
  have h3 := congrArg Multiset.sum ht
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h3
  omega

lemma hB_eval {n : ℕ} {la : n.Partition} (h : la ∈ B n) (x : ℤ) (hx : 0 < x) :
    (((hB n la).eval x : ℤ) : ℚ) = dn n x * (la.parts.map (fun i => (1 + (x:ℚ)^i)⁻¹)).prod := by
  have hxq : (0:ℚ) < x := by exact_mod_cast hx
  have hsub : la.parts.toFinset ⊆ allowed n := by
    intro i hi
    rw [Multiset.mem_toFinset] at hi
    have h1 := la.parts_pos hi
    have h2 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) i hi
    rw [la.parts_sum] at h2
    exact mem_allowed.2 ⟨⟨h1, h2⟩, mem_B.1 h i hi⟩
  rw [Finset.prod_multiset_map_count, Finset.prod_subset hsub, hB, dn, ← Finset.prod_mul_distrib,
    eval_prod]
  · push_cast
    refine Finset.prod_congr rfl fun i hi => ?_
    have h3 := count_le la i (mem_allowed.1 hi).1.1
    have h4 : (1 + (x:ℚ)^i) ≠ 0 := by positivity
    simp only [eval_pow, eval_add, eval_one, eval_X]
    push_cast
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ h4), ← pow_add]
    congr 1; omega
  · intro i _ hi
    rw [Multiset.mem_toFinset] at hi
    rw [Multiset.count_eq_zero_of_notMem hi, pow_zero]

lemma sum_hB (n : ℕ) : ∑ la ∈ B n, hB n la = N (n/2) := by
  refine eq_of_infinite_eval_eq _ _ ?_
  refine Set.Infinite.mono (s := Set.Ioi (0:ℤ)) (fun x hx => ?_) (Set.Ioi_infinite 0)
  have hx : 0 < x := hx
  have h := dnZ n x hx
  rw [Set.mem_setOf_eq, eval_finset_sum]
  have : ((∑ la ∈ B n, (hB n la).eval x : ℤ) : ℚ) = ((N (n/2)).eval x : ℤ) := by
    rw [← h, Z, Finset.mul_sum]; push_cast
    exact Finset.sum_congr rfl fun la hla => hB_eval hla x hx
  exact_mod_cast this

/-! ### The greatest common divisor is 1 -/

lemma exists_factor {n : ℕ} {q : ℤ[X]} (hq : Prime q) (la : n.Partition) (h : q ∣ hB n la) :
    ∃ i ∈ allowed n, q ∣ 1 + X^i ∧ la.parts.count i ≠ n / i := by
  rw [hB, hq.dvd_finset_prod_iff] at h
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, hi, hq.dvd_of_dvd_pow h, fun h2 => ?_⟩
  rw [h2, Nat.sub_self, pow_zero] at h
  exact hq.not_unit (isUnit_of_dvd_one h)

lemma dvd_two {q : ℤ[X]} {a b : ℕ} (hab : a < b) (h1 : q ∣ 1 + X^(2^a)) (h2 : q ∣ 1 + X^(2^b)) :
    q ∣ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d+1) := ⟨b-a-1, by omega⟩
  have h3 : (1 + X^(2^a) : ℤ[X]) ∣ X^(2^(a+(d+1))) - 1 := by
    have h4 : (X^(2^a))^2 - 1 ∣ ((X^(2^a))^2)^(2^d) - (1:ℤ[X])^(2^d) := sub_dvd_pow_sub_pow _ _ _
    have e : (((X:ℤ[X])^(2^a))^2)^(2^d) = X^(2^(a+(d+1))) := by
      rw [← pow_mul, ← pow_mul]; congr 1; rw [pow_add, pow_succ]; ring
    rw [one_pow, e] at h4
    exact Dvd.dvd.trans ⟨X^(2^a) - 1, by ring⟩ h4
  have h5 := dvd_sub h2 (h1.trans h3)
  convert h5 using 1; ring

lemma ones_mem (n : ℕ) : ∃ la ∈ B n, la.parts.count 1 = n := by
  refine ⟨⟨Multiset.replicate n 1, ?_, by simp⟩, ?_, by simp⟩
  · intro i hi; rw [Multiset.eq_of_mem_replicate hi]; exact one_pos
  · rw [mem_B]; intro i hi; exact ⟨0, Multiset.eq_of_mem_replicate hi⟩

lemma full_mem (n i : ℕ) (hi : ∃ k : ℕ, i = 2^k) (h1 : i ≠ 1) :
    ∃ la ∈ B n, la.parts.count i = n / i := by
  have hpos : 0 < i := by obtain ⟨k, rfl⟩ := hi; positivity
  refine ⟨⟨Multiset.replicate (n/i) i + Multiset.replicate (n%i) 1, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    rcases Multiset.mem_add.1 hj with h | h <;> rw [Multiset.eq_of_mem_replicate h]
    · exact hpos
    · exact one_pos
  · rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul,
      mul_one, Nat.div_add_mod']
  · rw [mem_B]; intro j hj
    rcases Multiset.mem_add.1 hj with h | h <;> rw [Multiset.eq_of_mem_replicate h]
    · exact hi
    · exact ⟨0, rfl⟩
  · simp only [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate]
    rw [ite_eq_right (by tauto)]; rfl

lemma common_unit (n : ℕ) (d : ℤ[X]) (hd : ∀ la ∈ B n, d ∣ hB n la) : IsUnit d := by
  by_contra hu
  have h0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨la, hla, _⟩ := ones_mem n
    have := zero_dvd_iff.1 (hd la hla)
    rw [hB, Finset.prod_eq_zero_iff] at this
    obtain ⟨i, hi, h⟩ := this
    have h2 := congrArg (eval 1) (pow_eq_zero_iff_of_pos (by
      by_contra h3; obtain h4 : n / i - la.parts.count i = 0 := by omega
      rw [h4, pow_zero] at h; exact one_ne_zero h) |>.1 h)
    simp at h2
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
  have hqp : Prime q := hq.prime
  obtain ⟨l1, m1, c1⟩ := ones_mem n
  obtain ⟨i, hi, d1, e1⟩ := exists_factor hqp l1 (hqd.trans (hd l1 m1))
  have hi1 : i ≠ 1 := by rintro rfl; rw [c1, Nat.div_one] at e1; exact e1 rfl
  obtain ⟨a, ha⟩ := (mem_allowed.1 hi).2
  obtain ⟨l2, m2, c2⟩ := full_mem n i ⟨a, ha⟩ hi1
  obtain ⟨j, hj, d2, e2⟩ := exists_factor hqp l2 (hqd.trans (hd l2 m2))
  have hij : j ≠ i := by rintro rfl; exact e2 c2
  obtain ⟨b, hb⟩ := (mem_allowed.1 hj).2
  subst ha; subst hb
  have hab : a ≠ b := by rintro rfl; exact hij rfl
  have h2 : q ∣ 2 := by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact dvd_two h d1 d2
    · exact dvd_two h d2 d1
  have hdeg : q.natDegree = 0 := by
    have := natDegree_le_of_dvd h2 (by norm_num)
    have h3 : (2:ℤ[X]).natDegree = 0 := natDegree_ofNat 2
    omega
  rw [eq_C_of_natDegree_eq_zero hdeg] at d1
  have h4 := C_dvd_iff_dvd_coeff _ _ |>.1 d1 0
  have h5 : (1 + X^(2^a) : ℤ[X]).coeff 0 = 1 := by
    rw [coeff_add, coeff_one_zero, coeff_X_pow, ite_eq_right (by positivity : (2^a) ≠ 0).symm]; rfl
  rw [h5] at h4
  apply hq.not_isUnit
  rw [eq_C_of_natDegree_eq_zero hdeg]
  exact (isUnit_of_dvd_one h4).map C

lemma GB_one (n : ℕ) : GB n = 1 := by
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid ℤ[X]
  have h1 : IsUnit ((B n).gcd (hB n)) := common_unit n _ fun la h => Finset.gcd_dvd h
  have h2 : normalize ((B n).gcd (hB n)) = (B n).gcd (hB n) := Finset.normalize_gcd
  show (B n).gcd (hB n) = 1
  rw [← h2, normalize_eq_one]; exact h1

lemma numB_eq (n : ℕ) : numB n = N (n/2) := by
  rw [numB, GB_one, divByMonic_one, sum_hB]

lemma N_unimodal (m : ℕ) : Unimodal (N m) := by
  have h := (N_main m).1
  have up : ∀ i j, i ≤ j → j ≤ cc m → (N m).coeff i ≤ (N m).coeff j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (h j (by omega))
  refine ⟨cc m, up, fun i j hi hij => ?_⟩
  rcases Nat.lt_or_ge (2 * cc m) j with hj | hj
  · rw [natDegree_le_iff_coeff_eq_zero.1 (N_sy m).1 j hj]; exact N_nn m i
  · rw [← (N_sy m).coeff i (by omega), ← (N_sy m).coeff j hj]
    exact up _ _ (by omega) (by omega)

theorem solution : Statement := fun n _ => by rw [numB_eq]; exact N_unimodal _

end Swarm
