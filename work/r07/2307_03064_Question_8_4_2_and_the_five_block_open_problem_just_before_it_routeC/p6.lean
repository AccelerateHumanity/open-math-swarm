
lemma card_ty (κ : Type) [Fintype κ] [DecidableEq κ] (n N : ℕ) :
    (Fintype.card (Ty κ n N) : ℝ) = (N + 1 : ℝ) ^ (n * Fintype.card κ) := by
  simp [Ty, ← pow_mul]

lemma step {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ)
    (E : κ → Matrix (Fin n) (Fin n) ℂ) (h : Tiled B E)
    (htr : ((∑ k, B k)ᴴ * ∑ k, B k).trace = 1)
    (Z₀ : Unit → Matrix (Fin n) (Fin n) ℂ) (Z : κ → Matrix (Fin n) (Fin n) ℂ)
    (hZ₀ : ∀ k, (Z₀ k)ᴴ * Z₀ k = 1) (hZ : ∀ k, (Z k)ᴴ * Z k = 1)
    (s₀ : Unit → Fin n → ℝ) (s : κ → Fin n → ℝ) (hs₀ : ∀ k j, 0 ≤ s₀ k j) (hs : ∀ k j, 0 ≤ s k j)
    (ha₀ : ∀ k, Antitone (s₀ k)) (ha : ∀ k, Antitone (s k))
    (hsum₀ : ∑ k, ∑ j, s₀ k j = 1) (hsum : ∑ k, ∑ j, s k j = 1)
    (hS₀ : ∀ k, (∑ k, B k)ᴴ * ∑ k, B k = Dg (Z₀ k) (s₀ k)) (hS : ∀ k, (B k)ᴴ * B k = Dg (Z k) (s k)) :
    ∃ c : ℝ, ∀ N : ℕ, ∃ (l₀ : Ty Unit n N) (l : Ty κ n N)
      (V₀ : Unit → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ),
        (∀ k, V₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ (∀ k, V k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
        Hs V₀ (fun k j => (wt l₀ k j : ℝ)) = Hs V (fun k j => (wt l k j : ℝ)) ∧
        (∀ k j t, t * wt l₀ k j ≤ c * Real.log (N + 1) + N * (s₀ k j * (Real.exp t - 1))) ∧
        (∀ k j t, t * wt l k j ≤ c * Real.log (N + 1) + N * (s k j * (Real.exp t - 1))) := by
  set D₀ := Fintype.card Unit * (n * n) with hD₀
  set D := Fintype.card κ * (n * n) with hD
  set e := (n * Fintype.card Unit + n * Fintype.card κ) * 2 with he
  refine ⟨(e + D + D₀ : ℕ), fun N => ?_⟩
  obtain ⟨l₀, l, ⟨V₀, V, h1, h2, h3⟩, h4⟩ := exists_types B E h htr N
  rw [funext hS, funext hS₀] at h4
  rw [Fintype.card_prod, Nat.cast_mul, card_ty, card_ty, ← pow_add, ← pow_mul, ← he] at h4
  have hN : (0:ℝ) < N + 1 := by positivity
  have m0 := mass_le (N := N) (wt l₀) Z₀ hZ₀ s₀ hs₀ ha₀ hsum₀
  have m1 := mass_le (N := N) (wt l) Z hZ s hs ha hsum
  rw [← hD₀] at m0
  rw [← hD] at m1
  set M₀ := mass N (wt l₀) (fun k => Dg (Z₀ k) (s₀ k)) with hM₀
  set M := mass N (wt l) (fun k => Dg (Z k) (s k)) with hM
  have hprod : 0 < M₀ * M := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hN e).le hc
    linarith
  have nn : ∀ {κ' : Type} [Fintype κ'] [DecidableEq κ'] {m : Type _} [Fintype m]
      (B : κ' → Matrix m (Fin n) ℂ) (E) (_ : Tiled B E) (l : κ' → Fin n → ℕ),
      0 ≤ mass N l (fun k => (B k)ᴴ * B k) := by
    intro κ' _ _ m _ B E h l
    rw [← piece_mass B E h]
    have := (Matrix.posSemidef_conjTranspose_mul_self (piece N l B)).trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  have n0 : 0 ≤ M₀ := by
    rw [hM₀, ← funext hS₀]
    exact nn _ _ (tiled_unit _) _
  have n1 : 0 ≤ M := by
    rw [hM, ← funext hS]
    exact nn _ _ h _
  have q0 : 1 ≤ (N + 1 : ℝ) ^ (e + D) * M₀ := by
    calc (1:ℝ) ≤ _ := h4
      _ = (N + 1 : ℝ) ^ e * M₀ * M := by ring
      _ ≤ (N + 1 : ℝ) ^ e * M₀ * (N + 1 : ℝ) ^ D := by gcongr
      _ = _ := by rw [pow_add]; ring
  have q1 : 1 ≤ (N + 1 : ℝ) ^ (e + D₀) * M := by
    calc (1:ℝ) ≤ _ := h4
      _ = (N + 1 : ℝ) ^ e * M * M₀ := by ring
      _ ≤ (N + 1 : ℝ) ^ e * M * (N + 1 : ℝ) ^ D₀ := by gcongr
      _ = _ := by rw [pow_add]; ring
  refine ⟨l₀, l, V₀, V, h1, h2, h3, fun k j t => ?_, fun k j t => ?_⟩
  · have := log_bound (N := N) (wt l₀) Z₀ hZ₀ s₀ hs₀ ha₀ hsum₀ _ (by positivity) q0 k j t
    rw [Real.log_pow, ← hD₀] at this
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  · have := log_bound (N := N) (wt l) Z hZ s hs ha hsum _ (by positivity) q1 k j t
    rw [Real.log_pow, ← hD] at this
    refine this.trans (le_of_eq ?_)
    push_cast; ring

lemma Hs_smul (V : κ → Matrix (Fin n) (Fin n) ℂ) (l : κ → Fin n → ℝ) (c : ℝ) :
    Hs V (fun k j => c * l k j) = (c : ℂ) • Hs V l := by
  unfold Hs
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : diagonal (fun j => ((c * l k j : ℝ) : ℂ)) = (c : ℂ) • diagonal (fun j => ((l k j : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    congr 1; funext j; simp
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

lemma Hs_cont : Continuous (fun p : (κ → Matrix (Fin n) (Fin n) ℂ) × (κ → Fin n → ℝ) => Hs p.1 p.2) := by
  unfold Hs
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous (fun p : (κ → Matrix (Fin n) (Fin n) ℂ) × (κ → Fin n → ℝ) => p.1 k) :=
    (continuous_apply k).comp continuous_fst
  have h2 : Continuous (fun p : (κ → Matrix (Fin n) (Fin n) ℂ) × (κ → Fin n → ℝ) =>
      diagonal (fun j => ((p.2 k j : ℝ) : ℂ))) := by
    refine Continuous.matrix_diagonal (continuous_pi fun j => Complex.continuous_ofReal.comp ?_)
    exact (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)
  exact (h1.matrix_mul h2).matrix_mul h1.matrix_conjTranspose

lemma ulim (V : ℕ → κ → Matrix (Fin n) (Fin n) ℂ)
    (hV : ∀ a k, V a k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ W : κ → Matrix (Fin n) (Fin n) ℂ, (∀ k, W k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (V ∘ φ) Filter.atTop (nhds W) := by
  have hc : IsCompact {V : κ → Matrix (Fin n) (Fin n) ℂ |
      ∀ k, V k ∈ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))} :=
    isCompact_pi_infinite (fun _ => compact_unitary)
  haveI : FirstCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  obtain ⟨W, hW, φ, h1, h2⟩ := hc.tendsto_subseq (x := V) (fun a => hV a)
  exact ⟨W, hW, φ, h1, h2⟩

lemma log_lim (c : ℝ) :
    Filter.Tendsto (fun a : ℕ => c * Real.log ((a + 1 : ℕ) + 1) / ((a + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Filter.Tendsto (fun a : ℕ => ((a + 1 : ℕ) : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have h3 := (h1.comp h2).const_mul c
  rw [mul_zero] at h3
  refine h3.congr fun a => ?_
  simp only [Function.comp]
  rw [mul_div_assoc]
  congr 2 <;> ring

lemma ty_lim (c : ℝ) (s : κ → Fin n → ℝ) (hs : ∀ k j, 0 ≤ s k j)
    (l : ∀ a : ℕ, Ty κ n (a + 1))
    (h : ∀ a k j t, t * wt (l a) k j ≤ c * Real.log ((a + 1 : ℕ) + 1) +
      ((a + 1 : ℕ) : ℝ) * (s k j * (Real.exp t - 1))) :
    Filter.Tendsto (fun a k j => ((a + 1 : ℕ) : ℝ)⁻¹ * (wt (l a) k j : ℝ)) Filter.atTop (nhds s) := by
  rw [tendsto_pi_nhds]
  intro k
  rw [tendsto_pi_nhds]
  intro j
  have hmem : ∀ a, ((a + 1 : ℕ) : ℝ)⁻¹ * (wt (l a) k j : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    intro a
    have h1 : (wt (l a) k j : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (l a k j).2
    refine ⟨by positivity, ?_⟩
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact h1
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨x, _, φ, hφ, hx⟩ := isCompact_Icc.tendsto_subseq (x := fun a => ((ns a + 1 : ℕ) : ℝ)⁻¹ *
    (wt (l (ns a)) k j : ℝ)) (fun a => hmem (ns a))
  refine ⟨φ, ?_⟩
  have : x = s k j := by
    apply exp_squeeze x _ (hs k j)
    intro t
    have l1 := ((log_lim c).comp (hns.comp hφ.tendsto_atTop)).add_const (s k j * (Real.exp t - 1))
    rw [zero_add] at l1
    refine le_of_tendsto_of_tendsto' (hx.const_mul t) l1 fun a => ?_
    have h2 := h (ns (φ a)) k j t
    have hp : (0:ℝ) < ((ns (φ a) + 1 : ℕ) : ℝ) := by positivity
    simp only [Function.comp]
    rw [← sub_nonneg] at h2 ⊢
    have := mul_nonneg (inv_pos.mpr hp).le h2
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [← this]
  exact hx

lemma core {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ)
    (E : κ → Matrix (Fin n) (Fin n) ℂ) (h : Tiled B E)
    (htr : ((∑ k, B k)ᴴ * ∑ k, B k).trace = 1)
    (Z₀ : Unit → Matrix (Fin n) (Fin n) ℂ) (Z : κ → Matrix (Fin n) (Fin n) ℂ)
    (hZ₀ : ∀ k, (Z₀ k)ᴴ * Z₀ k = 1) (hZ : ∀ k, (Z k)ᴴ * Z k = 1)
    (s₀ : Unit → Fin n → ℝ) (s : κ → Fin n → ℝ) (hs₀ : ∀ k j, 0 ≤ s₀ k j) (hs : ∀ k j, 0 ≤ s k j)
    (ha₀ : ∀ k, Antitone (s₀ k)) (ha : ∀ k, Antitone (s k))
    (hsum₀ : ∑ k, ∑ j, s₀ k j = 1) (hsum : ∑ k, ∑ j, s k j = 1)
    (hS₀ : ∀ k, (∑ k, B k)ᴴ * ∑ k, B k = Dg (Z₀ k) (s₀ k)) (hS : ∀ k, (B k)ᴴ * B k = Dg (Z k) (s k)) :
    ∃ (V₀ : Unit → Matrix (Fin n) (Fin n) ℂ) (V : κ → Matrix (Fin n) (Fin n) ℂ),
        (∀ k, V₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ (∀ k, V k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
        Hs V₀ s₀ = Hs V s := by
  obtain ⟨c, hc⟩ := step B E h htr Z₀ Z hZ₀ hZ s₀ s hs₀ hs ha₀ ha hsum₀ hsum hS₀ hS
  choose l₀ l V₀ V h1 h2 h3 h4 h5 using fun a : ℕ => hc (a + 1)
  have t0 := ty_lim c s₀ hs₀ l₀ h4
  have t1 := ty_lim c s hs l h5
  obtain ⟨W₀, w1, φ, p1, p2⟩ := ulim V₀ h1
  obtain ⟨W, w2, ψ, p3, p4⟩ := ulim (V ∘ φ) (fun a => h2 (φ a))
  refine ⟨W₀, W, w1, w2, ?_⟩
  have hφψ := p1.tendsto_atTop.comp p3.tendsto_atTop
  have a0 := (Hs_cont.tendsto (W₀, s₀)).comp ((p2.comp p3.tendsto_atTop).prodMk_nhds (t0.comp hφψ))
  have a1 := (Hs_cont.tendsto (W, s)).comp (p4.prodMk_nhds (t1.comp hφψ))
  refine tendsto_nhds_unique a0 (a1.congr fun a => ?_)
  simp only [Function.comp]
  rw [Hs_smul, Hs_smul, h3]

end
end Swarm
