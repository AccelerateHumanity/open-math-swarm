
lemma qr (M : Matrix (Fin n) (Fin n) ℂ) : ∃ U b : Matrix (Fin n) (Fin n) ℂ,
    U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ (∀ i j, j < i → b i j = 0) ∧ M = U * b ∧
    ∀ j, ((‖b j j‖ ^ 2 : ℝ)) ≤ ((Mᴴ * M) j j).re := by
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (fun i => M i j)
  let B := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ)
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n)) f
  let U : Matrix (Fin n) (Fin n) ℂ := fun i j => B j i
  let b : Matrix (Fin n) (Fin n) ℂ := fun i j => B.repr (f j) i
  have hU : Uᴴ * U = 1 := by
    ext i j
    have := orthonormal_iff_ite.mp B.orthonormal i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← this, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply]
    simp [U, mul_comm]
  have hM : M = U * b := by
    ext i j
    have h1 := B.sum_repr (f j)
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) h1
    simp only [f] at h2
    rw [Matrix.mul_apply]
    rw [← h2]
    simp [U, b, f, mul_comm]
  refine ⟨U, b, ?_, ?_, hM, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']; exact hU
  · intro i j hij
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' _ f hij
  · intro j
    have : Mᴴ * M = bᴴ * b := by
      rw [hM, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
    rw [this, Matrix.mul_apply, Complex.re_sum]
    have h3 : ∀ i, (bᴴ j i * b i j).re = ‖b i j‖ ^ 2 := by
      intro i
      rw [Matrix.conjTranspose_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
    simp only [h3]
    exact Finset.single_le_sum (f := fun i => ‖b i j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)

lemma compact_unitary : IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have h1 : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
      (fun _ : Fin n => Metric.closedBall (0:ℂ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset h1 ?_ ?_
  · have : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {U | U * star U = 1} := by
      ext U; exact Matrix.mem_unitaryGroup_iff
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  · intro U hU i _ j _
    simpa using entry_norm_bound_of_unitary hU i j

/-- pairing of two translated vectors. -/
def pair {κ₀ : Type} (τ₀ : Fin N → κ₀) (τ : Fin N → κ) (t₀ t : (Fin N → Fin n) → ℂ)
    (V₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  star (tens (fun i => V₀ (τ₀ i)) *ᵥ t₀) ⬝ᵥ (tens (fun i => V (τ i)) *ᵥ t)

lemma pair_inv {κ₀ : Type} (τ₀ : Fin N → κ₀) (τ : Fin N → κ) (t₀ t : (Fin N → Fin n) → ℂ)
    (V₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ)
    (g h : Matrix (Fin n) (Fin n) ℂ) (hgh : hᴴ * g = 1) :
    pair τ₀ τ t₀ t (fun k => h * V₀ k) (fun k => g * V k) = pair τ₀ τ t₀ t V₀ V := by
  unfold pair
  have h1 : tens (fun i => h * V₀ (τ₀ i)) = tens (fun _ : Fin N => h) * tens (fun i => V₀ (τ₀ i)) := by
    rw [tens_mul]
  have h2 : tens (fun i => g * V (τ i)) = tens (fun _ : Fin N => g) * tens (fun i => V (τ i)) := by
    rw [tens_mul]
  rw [h1, h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_tens, Matrix.mulVec_mulVec,
    tens_mul, hgh, tens_one, Matrix.one_mulVec]

lemma pair_up {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] {τ₀ : Fin N → κ₀} {τ : Fin N → κ}
    {l₀ : κ₀ → Fin n → ℕ} {l : κ → Fin n → ℕ}
    {t₀ t : (Fin N → Fin n) → ℂ} (h₀ : t₀ ∈ HW τ₀ l₀) (h : t ∈ HW τ l)
    (V₀ b₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (V b : κ → Matrix (Fin n) (Fin n) ℂ)
    (hb₀ : ∀ k i j, j < i → b₀ k i j = 0) (hb : ∀ k i j, j < i → b k i j = 0) :
    ‖pair τ₀ τ t₀ t (fun k => V₀ k * b₀ k) (fun k => V k * b k)‖ =
      (∏ k, ∏ j, ‖b₀ k j j‖ ^ l₀ k j) * (∏ k, ∏ j, ‖b k j j‖ ^ l k j) * ‖pair τ₀ τ t₀ t V₀ V‖ := by
  unfold pair
  rw [← tens_mul (fun i => V₀ (τ₀ i)) (fun i => b₀ (τ₀ i)), ← tens_mul (fun i => V (τ i)) (fun i => b (τ i)),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₀ b₀ hb₀, h b hb, Matrix.mulVec_smul,
    Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp [norm_prod, norm_pow, mul_assoc]

lemma prod_le_exp {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ι → ℕ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i ∈ s, x i ^ m i ≤ Real.exp (∑ i ∈ s, (m i : ℝ) * (x i - 1)) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hx i) _) fun i _ => ?_
  rw [Real.exp_nat_mul]
  refine pow_le_pow_left₀ (hx i) ?_ _
  linarith [Real.add_one_le_exp (x i - 1)]

/-- the Hermitian matrix `∑ U_k diag(l_k) U_k^*`. -/
noncomputable def Hs (V : κ → Matrix (Fin n) (Fin n) ℂ) (l : κ → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ k, V k * diagonal (fun j => ((l k j : ℝ) : ℂ)) * (V k)ᴴ

lemma Hs_trace (V : κ → Matrix (Fin n) (Fin n) ℂ) (l : κ → Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℂ) :
    (G * Hs V l).trace = ∑ k, ∑ j, ((l k j : ℝ) : ℂ) * ((V k)ᴴ * G * V k) j j := by
  rw [Hs, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]

lemma moment_ineq {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] {τ₀ : Fin N → κ₀} {τ : Fin N → κ}
    {l₀ : κ₀ → Fin n → ℕ} {l : κ → Fin n → ℕ}
    {t₀ t : (Fin N → Fin n) → ℂ} (h₀ : t₀ ∈ HW τ₀ l₀) (h : t ∈ HW τ l)
    (V₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ)
    (hpos : 0 < ‖pair τ₀ τ t₀ t V₀ V‖)
    (hmax : ∀ W₀ W, (∀ k, W₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      (∀ k, W k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      ‖pair τ₀ τ t₀ t W₀ W‖ ≤ ‖pair τ₀ τ t₀ t V₀ V‖)
    (g h' : Matrix (Fin n) (Fin n) ℂ) (hgh : h'ᴴ * g = 1) :
    0 ≤ ∑ k, ∑ j, (l₀ k j : ℝ) * ((((V₀ k)ᴴ * (h'ᴴ * h') * V₀ k) j j).re - 1) +
      ∑ k, ∑ j, (l k j : ℝ) * ((((V k)ᴴ * (gᴴ * g) * V k) j j).re - 1) := by
  choose W₀ b₀ a1 a2 a3 a4 using fun k => qr (h' * V₀ k)
  choose W b c1 c2 c3 c4 using fun k => qr (g * V k)
  have e1 := pair_inv τ₀ τ t₀ t V₀ V g h' hgh
  rw [funext a3, funext c3] at e1
  have e2 := pair_up h₀ h W₀ b₀ W b a2 c2
  rw [e1] at e2
  have e3 := hmax W₀ W a1 c1
  set X := ∏ k, ∏ j, ‖b₀ k j j‖ ^ l₀ k j with hX
  set Y := ∏ k, ∏ j, ‖b k j j‖ ^ l k j with hY
  have hXY : 0 ≤ X * Y := by positivity
  have e4 : 1 ≤ X * Y := by
    by_contra hlt
    push Not at hlt
    have : X * Y * ‖pair τ₀ τ t₀ t W₀ W‖ < ‖pair τ₀ τ t₀ t V₀ V‖ := by
      calc _ ≤ X * Y * ‖pair τ₀ τ t₀ t V₀ V‖ := by gcongr
        _ < 1 * ‖pair τ₀ τ t₀ t V₀ V‖ := by gcongr
        _ = _ := one_mul _
    exact absurd e2 this.ne'
  have e5 : 1 ≤ (∏ k, ∏ j, (‖b₀ k j j‖ ^ 2) ^ l₀ k j) * ∏ k, ∏ j, (‖b k j j‖ ^ 2) ^ l k j := by
    have : (∏ k, ∏ j, (‖b₀ k j j‖ ^ 2) ^ l₀ k j) * ∏ k, ∏ j, (‖b k j j‖ ^ 2) ^ l k j = (X * Y) ^ 2 := by
      simp only [hX, hY, mul_pow, ← Finset.prod_pow, ← pow_mul, mul_comm 2]
    rw [this]
    exact one_le_pow₀ e4
  have e6 := e5.trans (mul_le_mul
    ((Finset.prod_le_prod₀ (fun k _ => Finset.prod_nonneg fun j _ => by positivity)
      fun k _ => prod_le_exp univ (fun j => ‖b₀ k j j‖ ^ 2) (l₀ k) fun _ => by positivity))
    ((Finset.prod_le_prod₀ (fun k _ => Finset.prod_nonneg fun j _ => by positivity)
      fun k _ => prod_le_exp univ (fun j => ‖b k j j‖ ^ 2) (l k) fun _ => by positivity))
    (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun j _ => by positivity)
    (Finset.prod_nonneg fun k _ => (Real.exp_pos _).le))
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff] at e6
  refine e6.trans (add_le_add ?_ ?_)
  · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
    have := a4 k j
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h'ᴴ, ← Matrix.mul_assoc] at this
    gcongr
  · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
    have := c4 k j
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, ← Matrix.mul_assoc] at this
    gcongr

lemma scalar_eq (p q : ℝ) (h : ∀ a : ℝ, 0 < a → 0 ≤ (a⁻¹ ^ 2 - 1) * q + (a ^ 2 - 1) * p) : p = q := by
  have key : ∀ a : ℝ, 0 < a → 0 ≤ (a ^ 2 - 1) * (a ^ 2 * p - q) := by
    intro a ha
    have := mul_nonneg (sq_nonneg a) (h a ha)
    have e : a ^ 2 * ((a⁻¹ ^ 2 - 1) * q + (a ^ 2 - 1) * p) = (a ^ 2 - 1) * (a ^ 2 * p - q) := by
      field_simp
      ring
    rwa [e] at this
  have lim : Filter.Tendsto (fun a : ℝ => a ^ 2 * p - q) (nhds 1) (nhds (p - q)) := by
    have : Continuous (fun a : ℝ => a ^ 2 * p - q) := by fun_prop
    simpa using this.tendsto 1
  have h1 : 0 ≤ p - q := by
    refine ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))) ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : (1:ℝ) < a := ha
    exact nonneg_of_mul_nonneg_right (key a (by linarith)) (by nlinarith)
  have h2 : p - q ≤ 0 := by
    refine le_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with a ha h0
    have ha : a < (1:ℝ) := ha
    have h0 : 0 < a := h0
    by_contra hc
    push Not at hc
    nlinarith [key a h0, mul_pos hc (show 0 < 1 - a ^ 2 by nlinarith)]
  linarith

lemma Hs_herm (V : κ → Matrix (Fin n) (Fin n) ℂ) (l : κ → Fin n → ℝ) : (Hs V l).IsHermitian := by
  unfold Matrix.IsHermitian Hs
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3

lemma pair_cont {κ₀ : Type} [Fintype κ₀] (τ₀ : Fin N → κ₀) (τ : Fin N → κ) (t₀ t : (Fin N → Fin n) → ℂ) :
    Continuous (fun p : (κ₀ → Matrix (Fin n) (Fin n) ℂ) × (κ → Matrix (Fin n) (Fin n) ℂ) =>
      ‖pair τ₀ τ t₀ t p.1 p.2‖) := by
  unfold pair
  simp only [Matrix.mulVec, dotProduct, tens, Pi.star_apply]
  have h1 : ∀ k i j, Continuous (fun p : (κ₀ → Matrix (Fin n) (Fin n) ℂ) × (κ → Matrix (Fin n) (Fin n) ℂ) =>
      p.1 k i j) := fun k i j =>
    (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply k).comp continuous_fst))
  have h2 : ∀ k i j, Continuous (fun p : (κ₀ → Matrix (Fin n) (Fin n) ℂ) × (κ → Matrix (Fin n) (Fin n) ℂ) =>
      p.2 k i j) := fun k i j =>
    (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply k).comp continuous_snd))
  refine continuous_norm.comp (continuous_finsetSum _ fun v _ => Continuous.mul ?_ ?_)
  · refine continuous_star.comp (continuous_finsetSum _ fun w _ => Continuous.mul ?_ continuous_const)
    exact continuous_finsetProd _ fun i _ => h1 _ _ _
  · refine (continuous_finsetSum _ fun w _ => Continuous.mul ?_ continuous_const)
    exact continuous_finsetProd _ fun i _ => h2 _ _ _

/-- conjugated real diagonal matrix. -/
noncomputable def Dg (Z : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Z * diagonal (fun i => (d i : ℂ)) * Zᴴ

lemma Dg_herm (Z : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) : (Dg Z d)ᴴ = Dg Z d := by
  have h : (diagonal (fun i => (d i : ℂ)))ᴴ = diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
  rw [Dg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    h, Matrix.mul_assoc]

lemma Dg_mul (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Zᴴ * Z = 1) (d e : Fin n → ℝ) :
    Dg Z d * Dg Z e = Dg Z (fun i => d i * e i) := by
  unfold Dg
  calc _ = Z * diagonal (fun i => (d i : ℂ)) * (Zᴴ * Z) * diagonal (fun i => (e i : ℂ)) * Zᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hZ, Matrix.mul_one, Matrix.mul_assoc Z, Matrix.diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul]

lemma Dg_trace (Z : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (Dg Z d * M).trace.re = ∑ i, d i * ((Zᴴ * M * Z) i i).re := by
  rw [Dg, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]

lemma Dg_one (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z * Zᴴ = 1) : Dg Z (fun _ => 1) = 1 := by
  simp [Dg, hZ]

lemma Dg_sum (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z * Zᴴ = 1)
    (W : κ → Matrix (Fin n) (Fin n) ℂ) (m : κ → Fin n → ℕ)
    (hW : ∀ k, W k ∈ Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ) :
    ∑ k, ∑ j, (m k j : ℝ) * ((((W k)ᴴ * Dg Z d * W k) j j).re - 1) =
      ∑ i, (d i - 1) * ((Zᴴ * Hs W (fun k j => (m k j : ℝ)) * Z) i i).re := by
  have e : ∀ G : Matrix (Fin n) (Fin n) ℂ, ∑ k, ∑ j, (m k j : ℝ) * (((W k)ᴴ * G * W k) j j).re =
      (G * Hs W (fun k j => (m k j : ℝ))).trace.re := by
    intro G
    rw [Hs_trace]
    simp only [Complex.re_sum, Complex.re_ofReal_mul]
  have e1 := e (Dg Z d)
  have e2 := e (Dg Z (fun _ => 1))
  rw [Dg_trace] at e1 e2
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_one]
  rw [e1, ← e2]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have := Matrix.mem_unitaryGroup_iff'.mp (hW k)
  rw [Matrix.star_eq_conjTranspose] at this
  rw [Dg_one Z hZ, Matrix.mul_one, this]; simp

lemma diag_eq {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] {τ₀ : Fin N → κ₀} {τ : Fin N → κ}
    {l₀ : κ₀ → Fin n → ℕ} {l : κ → Fin n → ℕ}
    {t₀ t : (Fin N → Fin n) → ℂ} (h₀ : t₀ ∈ HW τ₀ l₀) (h : t ∈ HW τ l)
    (V₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ)
    (hV₀ : ∀ k, V₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hpos : 0 < ‖pair τ₀ τ t₀ t V₀ V‖)
    (hmax : ∀ W₀ W, (∀ k, W₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      (∀ k, W k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      ‖pair τ₀ τ t₀ t W₀ W‖ ≤ ‖pair τ₀ τ t₀ t V₀ V‖)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ1 : Zᴴ * Z = 1) (hZ2 : Z * Zᴴ = 1) (i : Fin n) :
    ((Zᴴ * Hs V (fun k j => (l k j : ℝ)) * Z) i i).re =
      ((Zᴴ * Hs V₀ (fun k j => (l₀ k j : ℝ)) * Z) i i).re := by
  apply scalar_eq
  intro a ha
  let d : Fin n → ℝ := fun j => if j = i then a else 1
  have hd : ∀ j, d j ≠ 0 := by intro j; by_cases h : j = i <;> simp [d, h, ha.ne']
  have hHG : (Dg Z (fun j => (d j)⁻¹))ᴴ * Dg Z d = 1 := by
    rw [Dg_herm, Dg_mul Z hZ1, ← Dg_one Z hZ2]
    congr 1; funext j; exact inv_mul_cancel₀ (hd j)
  have h5 := moment_ineq h₀ h V₀ V hpos hmax _ _ hHG
  rw [Dg_herm, Dg_herm, Dg_mul Z hZ1, Dg_mul Z hZ1, Dg_sum Z hZ2 V₀ l₀ hV₀, Dg_sum Z hZ2 V l hV,
    Finset.sum_eq_single i, Finset.sum_eq_single i] at h5
  · simpa [d, pow_two] using h5
  · intro j _ hj; simp [d, hj]
  · simp
  · intro j _ hj; simp [d, hj]
  · simp

lemma herm_eq (L L₀ : Matrix (Fin n) (Fin n) ℂ) (hL : L.IsHermitian) (hL₀ : L₀.IsHermitian)
    (h : ∀ Z : Matrix (Fin n) (Fin n) ℂ, Zᴴ * Z = 1 → Z * Zᴴ = 1 → ∀ i,
      ((Zᴴ * L * Z) i i).re = ((Zᴴ * L₀ * Z) i i).re) : L₀ = L := by
  have hD : (L - L₀).IsHermitian := hL.sub hL₀
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin n) (Fin n) ℂ, Z = hD.eigenvectorUnitary := ⟨_, rfl⟩
  have hZ1 : Zᴴ * Z = 1 := by
    rw [hZ]; exact (Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.2)
  have hZ2 : Z * Zᴴ = 1 := by
    rw [hZ]; exact (Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.2)
  have h3 := hD.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, ← hZ] at h3
  have h6 : Zᴴ * (L - L₀) * Z = diagonal (RCLike.ofReal ∘ hD.eigenvalues) := by
    conv_lhs => rw [h3]
    calc _ = (Zᴴ * Z) * diagonal (RCLike.ofReal ∘ hD.eigenvalues) * (Zᴴ * Z) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZ1, Matrix.mul_one, Matrix.one_mul]
  have hev : hD.eigenvalues = 0 := by
    funext i
    have h7 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) h6
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re, h Z hZ1 hZ2 i,
      sub_self, Matrix.diagonal_apply_eq] at h7
    simpa using h7.symm
  have := hD.eigenvalues_eq_zero_iff.mp hev
  exact (sub_eq_zero.mp this).symm

lemma exists_max {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] (τ₀ : Fin N → κ₀) (τ : Fin N → κ)
    (t₀ t : (Fin N → Fin n) → ℂ) :
    ∃ (V₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ),
      (∀ k, V₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ (∀ k, V k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∀ W₀ W, (∀ k, W₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      (∀ k, W k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      ‖pair τ₀ τ t₀ t W₀ W‖ ≤ ‖pair τ₀ τ t₀ t V₀ V‖ := by
  have key : ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (S₀ : Set A) (S : Set B)
      (f : A × B → ℝ), Continuous f → IsCompact S₀ → IsCompact S → S₀.Nonempty → S.Nonempty →
      ∃ a ∈ S₀, ∃ b ∈ S, ∀ a' ∈ S₀, ∀ b' ∈ S, f (a', b') ≤ f (a, b) := by
    intro A B _ _ S₀ S f hf h1 h2 n1 n2
    obtain ⟨p, hp, hmax⟩ := (h1.prod h2).exists_isMaxOn (n1.prod n2) hf.continuousOn
    exact ⟨p.1, hp.1, p.2, hp.2, fun a ha b hb => hmax (Set.mk_mem_prod ha hb)⟩
  have hc : ∀ κ' : Type, IsCompact {V : κ' → Matrix (Fin n) (Fin n) ℂ |
      ∀ k, V k ∈ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))} := by
    intro κ'
    exact isCompact_pi_infinite (fun _ => compact_unitary)
  have hn : ∀ κ' : Type, {V : κ' → Matrix (Fin n) (Fin n) ℂ |
      ∀ k, V k ∈ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))}.Nonempty := by
    intro κ'
    exact ⟨fun _ => 1, fun _ => (Matrix.unitaryGroup (Fin n) ℂ).one_mem⟩
  obtain ⟨V₀, h1, V, h2, h3⟩ := key _ _ _ _ _ (pair_cont τ₀ τ t₀ t) (hc κ₀) (hc κ) (hn κ₀) (hn κ)
  exact ⟨V₀, V, h1, h2, fun W₀ W a b => h3 W₀ a W b⟩

lemma moment {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] {τ₀ : Fin N → κ₀} {τ : Fin N → κ}
    {l₀ : κ₀ → Fin n → ℕ} {l : κ → Fin n → ℕ}
    {t₀ t : (Fin N → Fin n) → ℂ} (h₀ : t₀ ∈ HW τ₀ l₀) (h : t ∈ HW τ l)
    (g₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (g : κ → Matrix (Fin n) (Fin n) ℂ)
    (hne : pair τ₀ τ t₀ t g₀ g ≠ 0) :
    ∃ (V₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ),
      (∀ k, V₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ (∀ k, V k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      Hs V₀ (fun k j => (l₀ k j : ℝ)) = Hs V (fun k j => (l k j : ℝ)) := by
  obtain ⟨V₀, V, hV₀, hV, hmax⟩ := exists_max τ₀ τ t₀ t
  have hpos : 0 < ‖pair τ₀ τ t₀ t V₀ V‖ := by
    choose W₀ b₀ a1 a2 a3 _ using fun k => qr (g₀ k)
    choose W b c1 c2 c3 _ using fun k => qr (g k)
    have e2 := pair_up h₀ h W₀ b₀ W b a2 c2
    rw [← funext a3, ← funext c3] at e2
    have e3 : 0 < ‖pair τ₀ τ t₀ t W₀ W‖ := by
      rw [norm_pos_iff]
      intro h0
      rw [h0, norm_zero, mul_zero, norm_eq_zero] at e2
      exact hne e2
    exact e3.trans_le (hmax _ _ a1 c1)
  exact ⟨V₀, V, hV₀, hV, herm_eq _ _ (Hs_herm _ _) (Hs_herm _ _)
    fun Z h1 h2 i => diag_eq h₀ h V₀ V hV₀ hV hpos hmax Z h1 h2 i⟩

/-- if the projections do not multiply to zero, a decomposition of integral spectra exists. -/
lemma prj_moment {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] (τ₀ : Fin N → κ₀) (τ : Fin N → κ)
    (l₀ : κ₀ → Fin n → ℕ) (l : κ → Fin n → ℕ) (hne : prj (Iso τ₀ l₀) * prj (Iso τ l) ≠ 0) :
    ∃ (V₀ : κ₀ → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ),
      (∀ k, V₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ (∀ k, V k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      Hs V₀ (fun k j => (l₀ k j : ℝ)) = Hs V (fun k j => (l k j : ℝ)) := by
  by_contra hcon
  have h1 : ∀ x ∈ Iso τ₀ l₀, ∀ y ∈ Iso τ l, star x ⬝ᵥ y = 0 := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨g, t, ht, rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨g', t', ht', rfl⟩ := h
        by_contra h
        exact hcon (moment ht ht' g g' h)
      | zero => simp
      | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
      | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [star_add, add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [star_smul, smul_dotProduct, ha, smul_zero]
  apply hne
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.zero_mulVec, ← dotProduct_star_self_eq_zero, ← Matrix.mulVec_mulVec]
  have hy : prj (Iso τ l) *ᵥ Pi.single i 1 ∈ Iso τ l := prj_mem _ _
  generalize prj (Iso τ l) *ᵥ Pi.single i 1 = y at hy
  have a := h1 (prj (Iso τ₀ l₀) *ᵥ y) (prj_mem _ _) y hy
  rw [Matrix.dotProduct_mulVec]
  have : star (prj (Iso τ₀ l₀) *ᵥ y) ᵥ* prj (Iso τ₀ l₀) = star (prj (Iso τ₀ l₀) *ᵥ y) := by
    conv_rhs => rw [← prj_eq _ (prj_mem (Iso τ₀ l₀) y), Matrix.star_mulVec, prj_herm]
  rw [this]
  exact a
