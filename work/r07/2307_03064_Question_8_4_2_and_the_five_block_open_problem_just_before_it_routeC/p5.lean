
lemma trace_cs {a b : Type*} [Fintype a] [Fintype b] (X Y : Matrix a b ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  have h1 : ∀ X Y : Matrix a b ℂ, (Xᴴ * Y).trace = ∑ p : b × a, star (X p.2 p.1) * Y p.2 p.1 := by
    intro X Y
    rw [Fintype.sum_prod_type]
    rfl
  have h2 : ∀ X : Matrix a b ℂ, (Xᴴ * X).trace.re = ∑ p : b × a, ‖X p.2 p.1‖ ^ 2 := by
    intro X
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  rw [h1, h2, h2]
  calc _ ≤ (∑ p : b × a, ‖X p.2 p.1‖ * ‖Y p.2 p.1‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul, norm_star]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma tens_eq_zero {N : ℕ} {m n : Type*} (G : Fin N → Matrix m n ℂ) (i : Fin N) (h : G i = 0) :
    tens G = 0 := by
  ext v w
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; rfl)

lemma tens_trace {N : ℕ} {m : Type*} [Fintype m] (G : Fin N → Matrix m m ℂ) :
    (tens G).trace = ∏ i, (G i).trace := by
  classical
  simp only [Matrix.trace, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

lemma tens_sum {N : ℕ} {m n : Type*} (B : κ → Matrix m n ℂ) :
    tens (fun _ : Fin N => ∑ k, B k) = ∑ τ : Fin N → κ, tens (fun i => B (τ i)) := by
  ext v w
  simp only [tens, Matrix.sum_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- the piece of `A^{⊗N}` of type `l`. -/
noncomputable def piece {m : Type*} [Fintype m] (N : ℕ) (l : κ → Fin n → ℕ) (B : κ → Matrix m (Fin n) ℂ) :
    Matrix (Fin N → m) (Fin N → Fin n) ℂ :=
  ∑ τ : Fin N → κ, tens (fun i => B (τ i)) * prj (Iso τ l)

lemma piece_sum {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ) :
    ∑ l : Ty κ n N, piece N (wt l) B = tens (fun _ : Fin N => ∑ k, B k) := by
  unfold piece
  rw [Finset.sum_comm, tens_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Matrix.mul_sum, sum_prj, Matrix.mul_one]

/-- blocks with mutually orthogonal rows or mutually orthogonal columns. -/
structure Tiled {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ)
    (E : κ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  herm : ∀ k, (E k)ᴴ = E k
  supp : ∀ k, B k * E k = B k
  orth : ∀ k k', k ≠ k' → (B k)ᴴ * B k' = 0 ∨ E k * E k' = 0

lemma piece_mass {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ)
    (E : κ → Matrix (Fin n) (Fin n) ℂ) (h : Tiled B E) (l : κ → Fin n → ℕ) :
    ((piece N l B)ᴴ * piece N l B).trace.re = mass N l (fun k => (B k)ᴴ * B k) := by
  unfold piece mass
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single τ]
  · rw [Matrix.conjTranspose_mul, prj_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (tens _)ᴴ,
      tens_conjTranspose, tens_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, prj_idem,
      Matrix.trace_mul_comm]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hσ
    rcases h.orth (τ i) (σ i) (Ne.symm hi) with h1 | h1
    · have : (tens (fun i => B (τ i)))ᴴ * tens (fun i => B (σ i)) = 0 := by
        rw [tens_conjTranspose, tens_mul]
        exact tens_eq_zero _ i h1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (tens _)ᴴ, this]
      simp
    · have hQ : ∀ ρ : Fin N → κ, tens (fun i => B (ρ i)) * prj (Iso ρ l) =
          tens (fun i => B (ρ i)) * prj (Iso ρ l) * tens (fun i => E (ρ i)) := by
        intro ρ
        rw [Matrix.mul_assoc, prj_tens, ← Matrix.mul_assoc, tens_mul]
        simp only [h.supp]
      have h2 : tens (fun i => E (σ i)) * (tens (fun i => E (τ i)))ᴴ = 0 := by
        rw [tens_conjTranspose, tens_mul]
        refine tens_eq_zero _ i ?_
        have := congrArg Matrix.conjTranspose h1
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, h.herm] at this
        exact this
      rw [hQ τ, hQ σ, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc, Matrix.mul_assoc (_ * _) _ _, h2]
      simp
  · simp

lemma tiled_unit {m : Type*} [Fintype m] (A : Matrix m (Fin n) ℂ) :
    Tiled (κ := Unit) (fun _ => A) (fun _ => 1) :=
  ⟨by simp, by simp, fun k k' h => absurd (Subsingleton.elim k k') h⟩

lemma exists_types {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ)
    (E : κ → Matrix (Fin n) (Fin n) ℂ) (h : Tiled B E)
    (htr : ((∑ k, B k)ᴴ * ∑ k, B k).trace = 1) (N : ℕ) :
    ∃ (l₀ : Ty Unit n N) (l : Ty κ n N),
      (∃ (V₀ : Unit → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ),
        (∀ k, V₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ (∀ k, V k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
        Hs V₀ (fun k j => (wt l₀ k j : ℝ)) = Hs V (fun k j => (wt l k j : ℝ))) ∧
      1 ≤ ((Fintype.card (Ty Unit n N × Ty κ n N) : ℝ)) ^ 2 *
        (mass N (wt l₀) (fun _ => (∑ k, B k)ᴴ * ∑ k, B k) * mass N (wt l) (fun k => (B k)ᴴ * B k)) := by
  set A := ∑ k, B k with hA
  let f : Ty Unit n N × Ty κ n N → ℂ := fun p =>
    ((piece N (wt p.1) (fun _ : Unit => A))ᴴ * piece N (wt p.2) B).trace
  have h1 : ∑ p, f p = 1 := by
    have e1 := piece_sum (N := N) (fun _ : Unit => A)
    have e2 := piece_sum (N := N) B
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul] at e1
    rw [← hA] at e2
    have e3 : ((tens (fun _ : Fin N => A))ᴴ * tens (fun _ : Fin N => A)).trace = 1 := by
      rw [tens_conjTranspose, tens_mul, tens_trace, htr]; simp
    rw [← e3]
    have e4 := congrArg₂ (fun X Y : Matrix (Fin N → m) (Fin N → Fin n) ℂ => (Xᴴ * Y).trace) e1 e2
    simp only at e4
    rw [← e4, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l₀ _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p => ‖f p‖)
  have h2 : 1 ≤ (Fintype.card (Ty Unit n N × Ty κ n N) : ℝ) * ‖f p‖ := by
    calc (1:ℝ) = ‖∑ p, f p‖ := by rw [h1, norm_one]
      _ ≤ ∑ p, ‖f p‖ := norm_sum_le _ _
      _ ≤ ∑ _p : Ty Unit n N × Ty κ n N, ‖f p‖ := Finset.sum_le_sum fun q _ => hp q
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : f p ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero] at h2
    linarith
  refine ⟨p.1, p.2, ?_, ?_⟩
  · have h4 : ∃ (τ₀ : Fin N → Unit) (τ : Fin N → κ),
        prj (Iso τ₀ (wt p.1)) * prj (Iso τ (wt p.2)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply h3
      simp only [f, piece]
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun τ₀ _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun τ _ => ?_
      have := congrArg Matrix.conjTranspose (hcon τ₀ τ)
      rw [Matrix.conjTranspose_mul, prj_herm, prj_herm, Matrix.conjTranspose_zero] at this
      rw [Matrix.conjTranspose_mul, prj_herm, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
      simp
    obtain ⟨τ₀, τ, h4⟩ := h4
    exact prj_moment τ₀ τ _ _ h4
  · have h5 := trace_cs (piece N (wt p.1) (fun _ : Unit => A)) (piece N (wt p.2) B)
    rw [piece_mass _ _ (tiled_unit A), piece_mass _ _ h] at h5
    calc (1:ℝ) ≤ ((Fintype.card (Ty Unit n N × Ty κ n N) : ℝ) * ‖f p‖) ^ 2 := one_le_pow₀ h2
      _ = (Fintype.card (Ty Unit n N × Ty κ n N) : ℝ) ^ 2 * ‖f p‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

lemma log_bound (l : κ → Fin n → ℕ) (V : κ → Matrix (Fin n) (Fin n) ℂ)
    (hV : ∀ k, (V k)ᴴ * V k = 1) (s : κ → Fin n → ℝ) (hs : ∀ k j, 0 ≤ s k j)
    (hanti : ∀ k, Antitone (s k)) (hsum : ∑ k, ∑ j, s k j = 1) (C : ℝ) (hC : 0 < C)
    (hm : 1 ≤ C * mass N l (fun k => Dg (V k) (s k))) (k : κ) (j : Fin n) (t : ℝ) :
    t * l k j ≤ Real.log C + (Fintype.card κ * (n * n) : ℕ) * Real.log (N + 1) +
      N * (s k j * (Real.exp t - 1)) := by
  let b : κ → Fin n → ℝ := fun k' j' => if k' = k ∧ j' = j then Real.exp t else 1
  have hb : ∀ k j, 0 < b k j := by
    intro k j; simp only [b]; split_ifs <;> positivity
  have h1 := mass_bound (N := N) l V hV s hs hanti b hb
  have h2 : ∏ k', ∏ j', b k' j' ^ l k' j' = Real.exp (t * l k j) := by
    rw [Finset.prod_eq_single k, Finset.prod_eq_single j]
    · simp only [b, and_self, if_true]
      rw [← Real.exp_nat_mul, mul_comm]
    · intro b' _ hb; simp [b, hb]
    · simp
    · intro b' _ hb; simp [b, hb]
    · simp
  have h3 : ∑ k', ∑ j', s k' j' * b k' j' = 1 + s k j * (Real.exp t - 1) := by
    have : ∑ k', ∑ j', s k' j' * b k' j' - ∑ k', ∑ j', s k' j' = s k j * (Real.exp t - 1) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp [b]; ring
        · intro b' _ hb; simp [b, hb]
        · simp
      · intro b' _ hb; simp [b, hb]
      · simp
    rw [hsum] at this
    linarith
  rw [h2, h3] at h1
  have h0 : 0 ≤ 1 + s k j * (Real.exp t - 1) := by
    rw [← h3]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg (hs k j) (hb k j).le
  have h4 : (1 + s k j * (Real.exp t - 1)) ^ N ≤ Real.exp (N * (s k j * (Real.exp t - 1))) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ h0 ?_ _
    linarith [Real.add_one_le_exp (s k j * (Real.exp t - 1))]
  have h5 : Real.exp (t * l k j) ≤ C * ((N + 1 : ℝ) ^ (Fintype.card κ * (n * n)) *
      Real.exp (N * (s k j * (Real.exp t - 1)))) := by
    calc _ ≤ (C * mass N l (fun k => Dg (V k) (s k))) * Real.exp (t * l k j) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hm
      _ = C * (mass N l (fun k => Dg (V k) (s k)) * Real.exp (t * l k j)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hC.le
        gcongr
  have hN : (0:ℝ) < N + 1 := by positivity
  have h6 := Real.log_le_log (Real.exp_pos _) h5
  rw [Real.log_exp, Real.log_mul hC.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at h6
  linarith

lemma mass_le (l : κ → Fin n → ℕ) (V : κ → Matrix (Fin n) (Fin n) ℂ)
    (hV : ∀ k, (V k)ᴴ * V k = 1) (s : κ → Fin n → ℝ) (hs : ∀ k j, 0 ≤ s k j)
    (hanti : ∀ k, Antitone (s k)) (hsum : ∑ k, ∑ j, s k j = 1) :
    mass N l (fun k => Dg (V k) (s k)) ≤ (N + 1 : ℝ) ^ (Fintype.card κ * (n * n)) := by
  have := mass_bound (N := N) l V hV s hs hanti (fun _ _ => 1) (fun _ _ => one_pos)
  simpa [hsum] using this

/-- a scalar squeezed by all exponential bounds. -/
lemma exp_squeeze (x s : ℝ) (hs : 0 ≤ s) (h : ∀ t : ℝ, t * x ≤ s * (Real.exp t - 1)) : x = s := by
  have h1 : ∀ t : ℝ, |t| ≤ 1 → t * x ≤ s * (t + t ^ 2) := by
    intro t ht
    refine (h t).trans (mul_le_mul_of_nonneg_left ?_ hs)
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
    linarith
  have lim : Filter.Tendsto (fun t : ℝ => s * (1 + t)) (nhds 0) (nhds s) := by
    have : Continuous (fun t : ℝ => s * (1 + t)) := by fun_prop
    simpa using this.tendsto 0
  apply le_antisymm
  · refine ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with t h0 h2
    have h0 : 0 < t := h0
    have h2 : t < 1 := h2
    have := h1 t (abs_le.mpr ⟨by linarith, h2.le⟩)
    refine le_of_mul_le_mul_left ?_ h0
    linarith
  · refine le_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ)))] with t h0 h2
    have h0 : t < 0 := h0
    have h2 : -1 < t := h2
    have := h1 t (abs_le.mpr ⟨h2.le, by linarith⟩)
    refine le_of_mul_le_mul_left (a := -t) ?_ (by linarith)
    linarith
