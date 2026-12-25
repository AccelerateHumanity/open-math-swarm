
section LD2

open scoped Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {d m : ℕ}

lemma P_mul (W U : Matrix (Fin m) (Fin m) ℂ) (q) : P (W * U) q = W * P U q * Wᴴ := by
  simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma P_smul (U : Matrix (Fin m) (Fin m) ℂ) (q : Fin m → ℝ) (c : ℝ) :
    P U (fun i => q i / c) = ((c : ℂ)⁻¹) • P U q := by
  have : Matrix.diagonal (fun i => ((q i / c : ℝ) : ℂ)) = (c : ℂ)⁻¹ • Matrix.diagonal (fun i => (q i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [div_eq_inv_mul]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [P, this, P]; simp

lemma P_cont {Y : Type} [TopologicalSpace Y] (f : Y → Matrix (Fin m) (Fin m) ℂ) (q : Y → Fin m → ℝ)
    (hf : Continuous f) (hq : ∀ i, Continuous fun y => q y i) : Continuous fun y => P (f y) (q y) := by
  unfold P
  refine Continuous.matrix_mul (Continuous.matrix_mul hf ?_) (Continuous.matrix_conjTranspose hf)
  exact Continuous.matrix_diagonal (continuous_pi fun i => Complex.continuous_ofReal.comp (hq i))

lemma gap_point (B M U V R : K → Matrix (Fin m) (Fin m) ℂ) (q : K × Fin m → ℝ)
    (hM : ∀ k, (M k)ᴴ = M k) (hMM : ∀ k, M k * M k = B k)
    (htr : ∑ k, (B k).trace.re = 1) (hU' : ∀ k, (U k)ᴴ * U k = 1) (hV' : ∀ k, (V k)ᴴ * V k = 1)
    (hMU : ∀ k, M k * U k = V k * R k) (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1)
    (hge' : 1 ≤ ∑ c : K × Fin m, √(‖R c.1 c.2 c.2‖ ^ 2 * q c)) (k : K) :
    P (U k) (fun i => q (k, i)) = B k := by
  have hgram : ∀ k, (R k)ᴴ * R k = (U k)ᴴ * B k * U k := fun k => by
    have : (V k * R k)ᴴ * (V k * R k) = (R k)ᴴ * R k := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V k)ᴴ, hV', Matrix.one_mul]
    rw [← this, ← hMU, Matrix.conjTranspose_mul, hM, ← hMM]
    simp only [Matrix.mul_assoc]
  have hcs : ∑ c : K × Fin m, cs (R c.1) c.2 = 1 := by
    rw [Fintype.sum_prod_type, ← htr]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (B k).trace = ((R k)ᴴ * R k).trace := by
      rw [hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 (hU' k), Matrix.one_mul]
    rw [this, Matrix.trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [cs_eq]; rfl
  set p : K × Fin m → ℝ := fun c => ‖R c.1 c.2 c.2‖ ^ 2 with hp
  have hp0 : ∀ c, 0 ≤ p c := fun c => by positivity
  have hple : ∑ c, p c ≤ 1 := hcs ▸ Finset.sum_le_sum fun c _ => diag_le_cs _ _
  have h1 : ∑ c, (√(p c) - √(q c)) ^ 2 = ∑ c, p c + ∑ c, q c - 2 * ∑ c, √(p c * q c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.sqrt_mul (hp0 c), sub_sq, Real.sq_sqrt (hp0 c), Real.sq_sqrt (hq0 c)]; ring
  have h2 : ∑ c, (√(p c) - √(q c)) ^ 2 = 0 :=
    le_antisymm (by rw [h1]; linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpq : ∀ c, p c = q c := fun c => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (√(p c) - √(q c))).1 h2 c (Finset.mem_univ _)
    exact (Real.sqrt_inj (hp0 c) (hq0 c)).1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  have h3 : ∀ c : K × Fin m, cs (R c.1) c.2 = p c := by
    have h4 : ∑ c : K × Fin m, (cs (R c.1) c.2 - p c) = 0 := by
      rw [Finset.sum_sub_distrib, hcs, Finset.sum_congr rfl fun c _ => hpq c, hq1, sub_self]
    intro c
    exact sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      sub_nonneg.2 (diag_le_cs (R c.1) c.2)).1 h4 c (Finset.mem_univ _))
  have hoff : ∀ k i l, l ≠ i → R k l i = 0 := fun k i l hl => by
    have h5 := h3 (k, i)
    simp only [cs, hp] at h5
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h5
    have h6 : ∑ l ∈ univ.erase i, ‖R k l i‖ ^ 2 = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg ‖R k l i‖).1 h6 l
      (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hdiag : ∀ k, (R k)ᴴ * R k = Matrix.diagonal (fun i => (q (k, i) : ℂ)) := fun k => by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h
        rw [Matrix.diagonal_apply_eq, ← hpq, Matrix.conjTranspose_apply, RCLike.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      · rw [hoff k j i h, Matrix.diagonal_apply_ne _ h, mul_zero]
    · intro l _ hl
      rw [Matrix.conjTranspose_apply, hoff k i l hl]; simp
    · simp
  have hUU := mul_eq_one_comm.1 (hU' k)
  rw [P, ← hdiag, hgram]
  calc U k * ((U k)ᴴ * B k * U k) * (U k)ᴴ = (U k * (U k)ᴴ) * B k * (U k * (U k)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = B k := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

/-- Auxiliary parameter space. -/
abbrev XX (K : Type) (m : ℕ) :=
  (K → Matrix (Fin m) (Fin m) ℂ) × (K → Matrix (Fin m) (Fin m) ℂ) × (K × Fin m → ℝ)

/-- The triangular factor as a function of the parameters. -/
noncomputable def RR (M : K → Matrix (Fin m) (Fin m) ℂ) (p : XX K m) (k : K) : Matrix (Fin m) (Fin m) ℂ :=
  (p.2.1 k)ᴴ * (M k * p.1 k)

lemma RR_cont (M : K → Matrix (Fin m) (Fin m) ℂ) (k i j) : Continuous fun p : XX K m => RR M p k i j := by
  have : Continuous fun p : XX K m => RR M p k :=
    Continuous.matrix_mul (Continuous.matrix_conjTranspose
      ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))
      (Continuous.matrix_mul continuous_const ((continuous_apply k).comp continuous_fst))
  exact (continuous_apply j).comp ((continuous_apply i).comp this)

lemma Pk_cont (B : K → Matrix (Fin m) (Fin m) ℂ) (k) :
    Continuous fun p : XX K m => ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖ := by
  have h2 : Continuous fun p : XX K m => P (p.1 k) (fun i => p.2.2 (k, i)) :=
    P_cont _ _ ((continuous_apply k).comp continuous_fst)
      fun i => (continuous_apply (k, i)).comp (continuous_snd.comp continuous_snd)
  exact continuous_norm.comp (h2.sub continuous_const)

lemma compact_simplex (C : Type) [Fintype C] : IsCompact {q : C → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1} := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : C => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hs : Continuous fun q : C → ℝ => ∑ c, q c :=
    continuous_finsetSum _ fun c _ => continuous_apply c
  have h2 : IsClosed {q : C → ℝ | ∑ c, q c = 1} := isClosed_eq hs continuous_const
  have h3 : IsClosed (⋂ c, {q : C → ℝ | 0 ≤ q c}) :=
    isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
  have e : {q : C → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1} =
      (⋂ c, {q : C → ℝ | 0 ≤ q c}) ∩ {q : C → ℝ | ∑ c, q c = 1} := by ext q; simp
  rw [e]
  refine IsCompact.of_isClosed_subset h1 (h3.inter h2) ?_
  rw [← e]
  intro q hq c _
  have h4 : ∑ c, q c = 1 := hq.2
  have h5 : q c ≤ ∑ c, q c := Finset.single_le_sum (fun c _ => hq.1 c) (Finset.mem_univ c)
  exact ⟨hq.1 c, h4 ▸ h5⟩

lemma gap (B M : K → Matrix (Fin m) (Fin m) ℂ) (hM : ∀ k, (M k)ᴴ = M k) (hMM : ∀ k, M k * M k = B k)
    (htr : ∑ k, (B k).trace.re = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (U V R : K → Matrix (Fin m) (Fin m) ℂ) (q : K × Fin m → ℝ),
      (∀ k, (U k)ᴴ * U k = 1) → (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) →
      (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → (∃ k, ε ≤ ‖P (U k) (fun i => q (k, i)) - B k‖) →
      ∑ c : K × Fin m, √(‖R c.1 c.2 c.2‖ ^ 2 * q c) ≤ ρ := by
  have hf : Continuous fun p : XX K m => ∑ c : K × Fin m, √(‖RR M p c.1 c.2 c.2‖ ^ 2 * p.2.2 c) := by
    refine continuous_finsetSum _ fun c _ => Real.continuous_sqrt.comp (Continuous.mul ?_ ?_)
    · exact (continuous_norm.comp (RR_cont M _ _ _)).pow 2
    · exact (continuous_apply c).comp (continuous_snd.comp continuous_snd)
  have hZ0 := (compact_units K m).prod ((compact_units K m).prod (compact_simplex (K × Fin m)))
  have hZ2 : IsClosed (⋃ k, {p : XX K m | ε ≤ ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖}) :=
    isClosed_iUnion_of_finite fun k => isClosed_le continuous_const (Pk_cont B k)
  have hZ := hZ0.inter_right hZ2
  have hlt : ∀ p ∈ (({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
      ({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {q : K × Fin m → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1})) ∩
      (⋃ k, {p : XX K m | ε ≤ ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖})),
      ∑ c : K × Fin m, √(‖RR M p c.1 c.2 c.2‖ ^ 2 * p.2.2 c) < 1 := by
    rintro ⟨U, V, q⟩ ⟨⟨hU, hV, hq⟩, hfar⟩
    by_contra hge
    push Not at hge
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hfar
    have hk' : ε ≤ ‖P (U k) (fun i => q (k, i)) - B k‖ := hk
    have hV' : ∀ k, (V k)ᴴ * V k = 1 := hV
    rw [gap_point B M U V (RR M (U, V, q)) q hM hMM htr hU hV (fun k => by
      change _ = V k * ((V k)ᴴ * (M k * U k))
      rw [← Matrix.mul_assoc (V k), mul_eq_one_comm.1 (hV' k), Matrix.one_mul]) hq.1 hq.2 hge k,
      sub_self, norm_zero] at hk'
    linarith
  have key : ∀ ρ : ℝ, (∀ p ∈ (({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
      ({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {q : K × Fin m → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1})) ∩
      (⋃ k, {p : XX K m | ε ≤ ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖})),
      ∑ c : K × Fin m, √(‖RR M p c.1 c.2 c.2‖ ^ 2 * p.2.2 c) ≤ ρ) →
      ∀ (U V R : K → Matrix (Fin m) (Fin m) ℂ) (q : K × Fin m → ℝ),
      (∀ k, (U k)ᴴ * U k = 1) → (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) →
      (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → (∃ k, ε ≤ ‖P (U k) (fun i => q (k, i)) - B k‖) →
      ∑ c : K × Fin m, √(‖R c.1 c.2 c.2‖ ^ 2 * q c) ≤ ρ := by
    intro ρ h2 U V R q hU hV _ hMU hq0 hq1 hfar
    have hReq : RR M (U, V, q) = R := by
      funext k
      change (V k)ᴴ * (M k * U k) = R k
      rw [hMU, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    have := h2 (U, V, q) ⟨⟨hU, hV, hq0, hq1⟩, Set.mem_iUnion.2 hfar⟩
    rw [hReq] at this
    exact this
  rcases Set.eq_empty_or_nonempty (({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
      ({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {q : K × Fin m → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1})) ∩
      (⋃ k, {p : XX K m | ε ≤ ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖})) with he | hne
  · exact ⟨0, le_rfl, one_pos, key 0 fun p hp => by rw [he] at hp; exact hp.elim⟩
  · obtain ⟨p, hp, hmax⟩ := hZ.exists_isMaxOn hne hf.continuousOn
    exact ⟨_, Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, hlt p hp, key _ fun p' hp' => hmax hp'⟩

/-- Contents of words. -/
def ct {N : ℕ} (z : Fin N → K × Fin m) : K × Fin m → ℕ := fun c => (univ.filter fun a => z a = c).card

lemma ct_sum {N : ℕ} (z : Fin N → K × Fin m) : ∑ c, ct z c = N := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := univ) (f := z)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  simpa [ct] using this.symm

/-- `L / N` is, up to unitary conjugation, `ε`-close to `B`. -/
def Near (B : K → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) (N : ℕ) (L : K × Fin m → ℕ) : Prop :=
  ∃ U : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
    ∀ k, ‖P (U k) (fun i => (L (k, i) : ℝ) / N) - B k‖ < ε

open Classical in
/-- Far contents. -/
noncomputable def Far (B : K → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) (N : ℕ) : Finset (K × Fin m → ℕ) :=
  (univ.image (ct (N := N))).filter fun L => ¬ Near B ε N L

lemma ct_card (N : ℕ) : (univ.image (ct (N := N) (K := K) (m := m))).card ≤
    (N + 1) ^ Fintype.card (K × Fin m) := by
  have : univ.image (ct (N := N) (K := K) (m := m)) ⊆ Fintype.piFinset fun _ => range (N + 1) := by
    intro L hL
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hL
    refine Fintype.mem_piFinset.2 fun c => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    exact (Finset.card_le_univ _).trans (by simp)
  refine (Finset.card_le_card this).trans ?_
  rw [Fintype.card_piFinset]; simp

lemma card_words (N : ℕ) (L : K × Fin m → ℕ) :
    ∑ w : Fin N → K, (univ.filter fun j : Fin N → Fin m => cnt w j = L).card =
      (univ.filter fun z : Fin N → K × Fin m => ct z = L).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun p _ a => (p.1 a, p.2 a)) (fun z _ => ⟨fun a => (z a).1, fun a => (z a).2⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    have := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
  · intro z hz
    have := (Finset.mem_filter.1 hz).2
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩⟩
  · intro p _; rfl
  · intro z _; rfl

lemma poly_exp (k : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ((N : ℝ) + 1) ^ k * ρ ^ (2 * N) ≤ η := by
  set r := max ρ (1 / 2) with hr
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt h1 (by norm_num)
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := r) (by rwa [abs_of_pos hr0])
  have h3 := (h2.comp (Filter.tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (mul_pos hη hr0))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 h3
  refine ⟨N0, fun N hN => ?_⟩
  have h4 := hN0 N hN
  simp only [Function.comp, Nat.cast_add, Nat.cast_one, pow_succ r] at h4
  rw [← mul_assoc] at h4
  have h5 := lt_of_mul_lt_mul_right h4 hr0.le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h5.le
  calc ρ ^ (2 * N) ≤ r ^ (2 * N) := pow_le_pow_left₀ h0 (le_max_left _ _) _
    _ ≤ r ^ N := pow_le_pow_of_le_one hr0.le hr1.le (by omega)

lemma exists_sqrt (H : Matrix (Fin m) (Fin m) ℂ) (hH : H.PosSemidef) :
    ∃ M : Matrix (Fin m) (Fin m) ℂ, Mᴴ = M ∧ M * M = H := by
  have h := hH.isHermitian.spectral_theorem
  set V : Matrix (Fin m) (Fin m) ℂ := (hH.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) with hV
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.isHermitian.eigenvectorUnitary.2
  refine ⟨P V fun i => √(hH.isHermitian.eigenvalues i), P_herm _ _, ?_⟩
  have h2 : H = P V hH.isHermitian.eigenvalues := by
    conv_lhs => rw [h]
    simp only [P, Unitary.conjStarAlgAut_apply]
    rfl
  conv_rhs => rw [h2]
  simp only [P]
  calc _ = V * (Matrix.diagonal (fun i => ((√(hH.isHermitian.eigenvalues i) : ℝ) : ℂ)) * (Vᴴ * V) *
        Matrix.diagonal (fun i => ((√(hH.isHermitian.eigenvalues i) : ℝ) : ℂ))) * Vᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hVV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 3
        ext i
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hH.eigenvalues_nonneg i)]

lemma LD (A : K → Matrix (Fin d) (Fin m) ℂ) (htr : ∑ k, ((A k)ᴴ * A k).trace.re = 1)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N ≥ N0, 0 < N →
      ∑ w : Fin N → K, HS w A (WF w (Far (fun k => (A k)ᴴ * A k) ε N)) ≤ η := by
  classical
  choose M hM hMM using fun k => exists_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self (A k))
  obtain ⟨ρ, h0, h1, hρ⟩ := gap _ M hM hMM htr ε hε
  obtain ⟨N0, hN0⟩ := poly_exp (Fintype.card (K × Fin m × Fin m) + Fintype.card (K × Fin m)) ρ h0 h1 η hη
  refine ⟨N0, fun N hN hNpos => ?_⟩
  refine le_trans ?_ (hN0 N hN)
  let Z : (K × Fin m → ℕ) → ℕ := fun L => (univ.filter fun z : Fin N → K × Fin m => ct z = L).card
  let β : (K × Fin m → ℕ) → ℝ := fun L => ρ ^ (2 * N) / Z L
  have hβ0 : ∀ L, 0 ≤ β L := fun L => by positivity
  have hZpos : ∀ L ∈ Far (fun k => (A k)ᴴ * A k) ε N, (0 : ℝ) < Z L := fun L hL => by
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hL).1
    exact_mod_cast Finset.card_pos.2 ⟨z, by simp [hz]⟩
  have hβ : ∀ L ∈ Far (fun k => (A k)ᴴ * A k) ε N, ∀ U V R : K → Matrix (Fin m) (Fin m) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) →
      (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) → ‖chi L R‖ ^ 2 ≤ β L := by
    intro L hL U V R hU hV hR hMU
    have hsum : ∑ c, L c = N := by
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hL).1
      rw [← hz]; exact ct_sum z
    have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hfar := (Finset.mem_filter.1 hL).2
    have h2 := hρ U V R (fun c => (L c : ℝ) / N) hU hV hR hMU (fun c => by positivity)
      (by rw [← Finset.sum_div, ← Nat.cast_sum, hsum]; exact div_self hN'.ne') (by
        by_contra hcon
        push Not at hcon
        exact hfar ⟨U, hU, hcon⟩)
    have h3 := multinom hNpos (fun c : K × Fin m => ‖R c.1 c.2 c.2‖ ^ 2) (fun _ => by positivity) L hsum
    have h4 : ‖chi L R‖ ^ 2 = ∏ c : K × Fin m, (‖R c.1 c.2 c.2‖ ^ 2) ^ L c := by
      rw [chi, norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun c _ => by rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [le_div_iff₀ (hZpos L hL), h4, mul_comm]
    exact h3.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) h2 _)
  calc ∑ w : Fin N → K, HS w A (WF w (Far (fun k => (A k)ᴴ * A k) ε N))
      ≤ ∑ w : Fin N → K, ∑ L ∈ Far (fun k => (A k)ᴴ * A k) ε N,
          (((N + 1) ^ (Fintype.card (K × Fin m × Fin m)) *
      (univ.filter fun j : Fin N → Fin m => cnt w j = L).card : ℕ) : ℝ) * β L := by
        refine Finset.sum_le_sum fun w _ => (HS_WF w A M hM hMM _ β hβ0 hβ).trans ?_
        refine Finset.sum_le_sum fun L _ => mul_le_mul_of_nonneg_right ?_ (hβ0 L)
        exact_mod_cast II_dim w L
    _ = ∑ L ∈ Far (fun k => (A k)ᴴ * A k) ε N,
          ((N : ℝ) + 1) ^ (Fintype.card (K × Fin m × Fin m)) * ρ ^ (2 * N) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finset.mul_sum, card_words]
        have := (hZpos L hL).ne'
        change ((((N + 1) ^ _ * Z L : ℕ)) : ℝ) * (ρ ^ (2 * N) / Z L) = _
        push_cast
        field_simp
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_add, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast (Finset.card_filter_le _ _).trans (ct_card N)

end LD2
