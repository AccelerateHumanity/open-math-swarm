
/-! ### The invariant subspaces span everything -/

section Span

variable {K : Type} [Fintype K] [DecidableEq K] {N m : ℕ}

/-- Projection to the vectors of content `L`. -/
noncomputable def comp (w : Fin N → K) (L : K × Fin m → ℕ) (x : E N m) : E N m :=
  WithLp.toLp 2 fun j => if cnt w j = L then x j else 0

lemma comp_apply (w : Fin N → K) (L : K × Fin m → ℕ) (x : E N m) (j) :
    comp w L x j = if cnt w j = L then x j else 0 := rfl

lemma T_diag (w : Fin N → K) (t : K × Fin m → ℂ) (x : E N m) (j) :
    T w (fun k => Matrix.diagonal fun i => t (k, i)) x j = (∏ c, t c ^ cnt w j c) * x j := by
  rw [T_apply, Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply_eq]
    rw [prod_cnt w j t]
  · intro j' _ hj'
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hj'
    rw [Finset.prod_eq_zero (Finset.mem_univ a), zero_mul]
    exact Matrix.diagonal_apply_ne _ (Ne.symm ha)
  · simp

lemma comp_mem (w : Fin N → K) (W : Submodule ℂ (E N m)) (hW : ∀ g, ∀ x ∈ W, T w g x ∈ W)
    (L : K × Fin m → ℕ) {x} (hx : x ∈ W) : comp w L x ∈ W := by
  rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]
  intro u hu
  let p : MvPolynomial (K × Fin m) ℂ :=
    ∑ j, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (cnt w j)) (x j * star (u j))
  have hp : p = 0 := by
    refine MvPolynomial.funext fun t => ?_
    have h1 := (Submodule.mem_orthogonal' _ _).1 hu _ (hW (fun k => Matrix.diagonal fun i => t (k, i)) x hx)
    rw [map_zero, ← h1, PiLp.inner_apply]
    simp only [p, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T_diag, RCLike.inner_apply, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, RCLike.star_def]
    ring
  have h2 := congrArg (fun p => p.coeff (Finsupp.equivFunOnFinite.symm L)) hp
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    EmbeddingLike.apply_eq_iff_eq] at h2
  rw [PiLp.inner_apply, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comp_apply, RCLike.inner_apply]
  split_ifs <;> simp

/-- Height of a content. -/
def ht (L : K × Fin m → ℕ) : ℕ := ∑ c, L c * (c.2 : ℕ)

lemma ht_cnt (w : Fin N → K) (j : Fin N → Fin m) : ht (cnt w j) = ∑ a, (j a : ℕ) := by
  have := prod_cnt (M := Multiplicative ℕ) w j (fun c => Multiplicative.ofAdd (c.2 : ℕ))
  have h2 := congrArg Multiplicative.toAdd this
  simp only [toAdd_prod, toAdd_ofAdd, toAdd_pow, smul_eq_mul] at h2
  exact h2.symm

lemma T_ut (w : Fin N → K) (L : K × Fin m → ℕ) {x : E N m} (hx : ∀ j, cnt w j ≠ L → x j = 0)
    {R} (hR : UT R) (j) (hj : ht L ≤ ht (cnt w j)) : T w R x j = chi L R * x j := by
  rw [T_apply, Finset.sum_eq_single j]
  · by_cases h : cnt w j = L
    · congr 1
      rw [chi, ← h]
      exact prod_cnt w j (fun c => R c.1 c.2 c.2)
    · rw [hx j h]; simp
  · intro i _ hij
    by_cases h : cnt w i = L
    · suffices ∃ a, i a < j a by
        obtain ⟨a, ha⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (hR _ _ _ ha), zero_mul]
      by_contra hcon
      push Not at hcon
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hij
      rw [← h, ht_cnt, ht_cnt] at hj
      have : ∑ a, (j a : ℕ) < ∑ a, (i a : ℕ) :=
        Finset.sum_lt_sum (fun a _ => hcon a) ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hcon a)
          fun e => ha (Fin.ext e.symm)⟩
      omega
    · rw [hx i h, mul_zero]
  · simp

lemma span_top (w : Fin N → K) (W : Submodule ℂ (E N m)) (hW : ∀ L, II w L ≤ W)
    (hinv : ∀ g, ∀ x ∈ W, T w g x ∈ W) : W = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0, hne0⟩ := hcon
  have hinv' : ∀ g, ∀ x ∈ Wᗮ, T w g x ∈ Wᗮ := fun g x hx => perp_inv w W hinv g hx
  have hpure : ∀ y ∈ Wᗮ, ∀ j, y j ≠ 0 → ∃ z ∈ Wᗮ, z ≠ 0 ∧
      (∀ i, cnt w i ≠ cnt w j → z i = 0) := fun y hy j hj =>
    ⟨comp w (cnt w j) y, comp_mem w _ hinv' _ hy, fun h => hj (by
      have := congrArg (fun v : E N m => v j) h
      simpa [comp_apply] using this), fun i hi => by rw [comp_apply, ite_eq_right hi]⟩
  have hex : ∃ n, ∃ L : K × Fin m → ℕ, ht L = n ∧ ∃ z ∈ Wᗮ, z ≠ 0 ∧ ∀ i, cnt w i ≠ L → z i = 0 := by
    have : ∃ j, x0 j ≠ 0 := by
      by_contra h; push Not at h; exact hne0 (by ext j; simpa using h j)
    obtain ⟨j, hj⟩ := this
    exact ⟨_, _, rfl, hpure x0 hx0 j hj⟩
  classical
  obtain ⟨L, hL, z, hz, hzne, hzs⟩ := Nat.find_spec hex
  have hHW : z ∈ HW w L := by
    intro R hR
    by_contra hy
    have hyne : T w R z - chi L R • z ≠ 0 := sub_ne_zero.2 hy
    have hymem : T w R z - chi L R • z ∈ Wᗮ :=
      Submodule.sub_mem _ (hinv' _ _ hz) (Submodule.smul_mem _ _ hz)
    have : ∃ j, (T w R z - chi L R • z) j ≠ 0 := by
      by_contra h; push Not at h; exact hyne (by ext j; simpa using h j)
    obtain ⟨j, hj⟩ := this
    have h1 := Nat.find_min' hex ⟨_, rfl, hpure _ hymem j hj⟩
    rw [← hL] at h1
    apply hj
    rw [PiLp.sub_apply, T_ut w L hzs hR j h1]
    simp
  have h1 : z ∈ W := hW L (Submodule.subset_span ⟨fun _ => 1, z, hHW, (T_one w z).symm⟩)
  exact hzne (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hz z h1))

lemma II_ne_bot (w : Fin N → K) (L : K × Fin m → ℕ) (h : II w L ≠ ⊥) : ∃ j, cnt w j = L := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [II, Submodule.span_eq_bot]
  rintro _ ⟨g, b, hb, rfl⟩
  have : b = 0 := by ext j; exact HW_supp w L hb j (hcon j)
  rw [this, map_zero]

lemma prod_fib {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M] (f : Fin N → α) (t : α → M) :
    ∏ a, t (f a) = ∏ c, t c ^ (univ.filter fun a => f a = c).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

lemma II_dim (w : Fin N → K) (L : K × Fin m → ℕ) :
    Module.finrank ℂ (II w L) ≤ (N + 1) ^ (Fintype.card (K × Fin m × Fin m)) *
      (univ.filter fun j : Fin N → Fin m => cnt w j = L).card := by
  classical
  let c3 : (Fin N → Fin m) → (Fin N → Fin m) → K × Fin m × Fin m → Fin (N + 1) := fun i j c =>
    ⟨(univ.filter fun a => (w a, i a, j a) = c).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  let v : (K × Fin m × Fin m → Fin (N + 1)) × (Fin N → Fin m) → E N m := fun p =>
    WithLp.toLp 2 fun i => if c3 i p.2 = p.1 then 1 else 0
  let S : Finset (E N m) :=
    ((univ : Finset (K × Fin m × Fin m → Fin (N + 1))) ×ˢ
      (univ.filter fun j : Fin N → Fin m => cnt w j = L)).image v
  have hle : II w L ≤ Submodule.span ℂ (S : Set (E N m)) := by
    rw [II, Submodule.span_le]
    rintro _ ⟨g, b, hb, rfl⟩
    have : T w g b = ∑ j, ∑ μ : K × Fin m × Fin m → Fin (N + 1),
        (b j * ∏ c, g c.1 c.2.1 c.2.2 ^ (μ c : ℕ)) • v (μ, j) := by
      ext i
      rw [T_apply, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (c3 i j)]
      · simp only [PiLp.smul_apply, v, ite_true, smul_eq_mul, mul_one]
        rw [mul_comm, prod_fib (fun a => (w a, i a, j a)) (fun c => g c.1 c.2.1 c.2.2)]
      · intro μ _ hμ
        simp [v, Ne.symm hμ]
      · simp
    rw [this]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun μ _ => ?_
    by_cases h : cnt w j = L
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem v (by simp [h]))
    · rw [HW_supp w L hb j h]; simp
  refine (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card S).trans ?_)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  simp

end Span

/-! ### A multinomial estimate -/

lemma multi_exp {C : Type} [Fintype C] [DecidableEq C] {N : ℕ} (f : C → ℝ)
    (hf : ∀ c, 0 ≤ f c) (L : C → ℕ) :
    ((univ.filter fun z : Fin N → C => (fun c => (univ.filter fun a => z a = c).card) = L).card : ℝ) *
      ∏ c, f c ^ L c ≤ (∑ c, f c) ^ N := by
  have e : (∑ c, f c) ^ N = ∑ z : Fin N → C, ∏ a, f (z a) := by
    have := Finset.prod_univ_sum (ι := Fin N) (κ := fun _ => C) (fun _ => univ) (fun _ c => f c)
    rw [Fintype.piFinset_univ] at this
    rw [← this]; simp
  rw [e, ← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg
    (s := univ.filter fun z : Fin N → C => (fun c => (univ.filter fun a => z a = c).card) = L)
    (f := fun z => ∏ a, f (z a))
    fun _ => Finset.prod_nonneg fun _ _ => hf _)
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [prod_fib z f]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← (Finset.mem_filter.1 hz).2]

lemma multinom {C : Type} [Fintype C] [DecidableEq C] {N : ℕ} (hN : 0 < N) (p : C → ℝ)
    (hp : ∀ c, 0 ≤ p c) (L : C → ℕ) (hL : ∑ c, L c = N) :
    ((univ.filter fun z : Fin N → C => (fun c => (univ.filter fun a => z a = c).card) = L).card : ℝ) *
      ∏ c, p c ^ L c ≤ (∑ c, √(p c * (L c / N))) ^ (2 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set q : C → ℝ := fun c => (L c : ℝ) / N with hq
  have hq0 : ∀ c, 0 ≤ q c := fun c => by positivity
  set S := ∑ c, √(p c * q c) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have h1 : ((univ.filter fun z : Fin N → C => (fun c => (univ.filter fun a => z a = c).card) = L).card : ℝ) *
      ∏ c, √(p c * q c) ^ L c ≤ S ^ N :=
    multi_exp (fun c => √(p c * q c)) (fun _ => Real.sqrt_nonneg _) L
  have h2 : ∏ c, √(p c / q c) ^ L c ≤ S ^ N := by
    have := Real.geom_mean_le_arith_mean_weighted univ q (fun c => √(p c / q c)) (fun c _ => hq0 c)
      (by rw [hq, ← Finset.sum_div]; rw [← Nat.cast_sum, hL]; exact div_self hN'.ne')
      (fun _ _ => Real.sqrt_nonneg _)
    have e2 : ∑ c, q c * √(p c / q c) = S := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases (hq0 c).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [← Real.sqrt_sq h.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq h.le]
        congr 1; field_simp
    rw [e2] at this
    have h3 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) this N
    refine le_trans (le_of_eq ?_) h3
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Real.sqrt_nonneg _), ← Real.rpow_natCast]
    congr 1
    rw [hq]; field_simp
  have h3 : ∏ c, p c ^ L c = (∏ c, √(p c * q c) ^ L c) * ∏ c, √(p c / q c) ^ L c := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← mul_pow]
    rcases Nat.eq_zero_or_pos (L c) with h | h
    · simp [h]
    · have hqc : 0 < q c := by
        have : (0 : ℝ) < L c := by exact_mod_cast h
        rw [hq]; positivity
      rw [← Real.sqrt_mul (mul_nonneg (hp c) hqc.le)]
      congr 1
      rw [show p c * q c * (p c / q c) = p c ^ 2 by field_simp, Real.sqrt_sq (hp c)]
  rw [h3, ← mul_assoc, two_mul, pow_add]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
