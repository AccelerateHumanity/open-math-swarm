import Problems.A2609_09366_01.Statement

open Filter Topology Asymptotics Set

namespace Problems.A2609_09366_01

/-! ## The counterexample: `g = 1` on `(0,1)`, `g(1) = 2`. -/

/-- The counterexample profile. -/
noncomputable def gc : ℝ → ℝ := fun x => if x = 1 then 2 else 1

lemma contraction (z c e : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 (1 / 2)))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |z (n + 1)| ≤ c n * |z n| + e n) :
    Tendsto z atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ n in atTop, c n ≤ 3 / 4 := hc.eventually (ge_mem_nhds (by norm_num))
  have h2 : ∀ᶠ n in atTop, e n ≤ ε / 8 := he.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (h1.and h2))
  set M := max (|z N| - ε / 2) 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have key : ∀ k : ℕ, |z (N + k)| - ε / 2 ≤ (3 / 4 : ℝ) ^ k * M := by
    intro k
    induction k with
    | zero => simp [M]
    | succ k ih =>
      obtain ⟨ha, hb, hc'⟩ := hN (N + k) (by omega)
      have h3 : c (N + k) * |z (N + k)| ≤ 3 / 4 * |z (N + k)| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      have h4 : |z (N + (k + 1))| ≤ 3 / 4 * |z (N + k)| + ε / 8 := by
        rw [show N + (k + 1) = N + k + 1 by ring]; linarith
      rw [pow_succ]
      nlinarith
  have ht : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num)).mul_const M
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 := key (K + k)
  have e2 := hK (K + k) (by omega)
  rw [Real.dist_eq, sub_zero, show N + K + k = N + (K + k) by ring]
  linarith

lemma gc_one : gc 1 = 2 := by simp [gc]

lemma coef_succ (β : ℝ) (n : ℕ) :
    coef gc β (n + 1) = (((n + 1 : ℕ) : ℝ) ^ (-β) - partialSum gc β n) / 2 := by
  rw [coef, gc_one]
  congr 2
  have hfin : ∀ k : Fin (n + 1), coef gc β k * gc ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) = coef gc β k := by
    intro k
    have hk : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≠ 1 := by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [Ne, div_eq_one_iff_eq hpos.ne']
      have : (k : ℕ) < n + 1 := k.isLt
      intro heq
      have : ((k : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [show gc ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 from if_neg hk, mul_one]
  rw [Finset.sum_congr rfl (fun k _ => hfin k), Fin.sum_univ_eq_sum_range (fun k => coef gc β k)]
  clear hfin
  unfold partialSum
  induction n with
  | zero => simp [coef]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma partialSum_succ (β : ℝ) (n : ℕ) :
    partialSum gc β (n + 1) = (partialSum gc β n + ((n + 1 : ℕ) : ℝ) ^ (-β)) / 2 := by
  have h : partialSum gc β (n + 1) = partialSum gc β n + coef gc β (n + 1) := by
    unfold partialSum
    rw [Finset.sum_Icc_succ_top (by omega)]
  rw [h, coef_succ]
  ring

lemma gc_transparent (β : ℝ) : Transparent gc β := by
  refine ⟨1, ?_⟩
  set w : ℕ → ℝ := fun n => (n : ℝ) ^ (-β) with hw
  have wpos : ∀ n : ℕ, 0 < n → 0 < w n := fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set B : ℕ → ℝ := fun n => partialSum gc β n / w n with hB
  set r : ℕ → ℝ := fun n => w n / w (n + 1) with hr
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (1 : ℝ)
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) ^ (-β)) atTop (𝓝 ((1 : ℝ) ^ (-β))) :=
      h1.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h2
    refine h2.congr' (Eventually.of_forall fun n => ?_)
    simp only [hr, hw]
    rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity)]
    push_cast
    ring_nf
  have hrec : ∀ n : ℕ, 0 < n → B (n + 1) - 1 = (r n * (B n - 1) + (r n - 1)) / 2 := by
    intro n hn
    have h0 := wpos n hn
    have h1 := wpos (n + 1) (by omega)
    simp only [hB, hr]
    rw [partialSum_succ]
    have : ((n + 1 : ℕ) : ℝ) ^ (-β) = w (n + 1) := rfl
    rw [this]
    field_simp
    ring
  have hz : Tendsto (fun n => B n - 1) atTop (𝓝 0) := by
    apply contraction (fun n => B n - 1) (fun n => |r n| / 2) (fun n => |r n - 1| / 2)
    · have : Tendsto (fun n => |r n| / 2) atTop (𝓝 (|1| / 2)) := (hrlim.abs).div_const 2
      simpa using this
    · have : Tendsto (fun n => |r n - 1| / 2) atTop (𝓝 (|1 - 1| / 2)) :=
        ((hrlim.sub_const 1).abs).div_const 2
      simpa using this
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hrec n hn, abs_div, abs_two]
      have := abs_add_le (r n * (B n - 1)) (r n - 1)
      rw [abs_mul] at this
      linarith
  have hlo : (fun n => B n - 1) =o[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 hz
  have := hlo.mul_isBigO (isBigO_refl w atTop)
  simp only [one_mul] at this
  refine this.congr' (Eventually.of_forall fun n => rfl) ?_ |>.congr_left ?_
  · rfl
  · intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [hB, hw, partialSum]
    · have := wpos n h
      simp only [hB, hw]
      field_simp

lemma gc_tau : tau gc = ⊤ := by
  apply top_unique
  apply le_sSup
  intro β _
  exact gc_transparent β

lemma gc_riemann : RiemannIntegrableOn gc 0 1 := by
  refine ⟨zero_lt_one, ?_⟩
  apply BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt
  · refine ⟨2, fun x _ => ?_⟩
    simp only [gc]
    split_ifs <;> norm_num
  · -- the only discontinuity is the hyperplane `x 0 = 1`, a null set
    have hnull : (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ))
        {x | x 0 = 1} = 0 := by
      have : {x : Fin 1 → ℝ | x 0 = 1} = Set.pi Set.univ (fun _ => {(1 : ℝ)}) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
          forall_const]
        constructor
        · intro h i; rw [Fin.fin_one_eq_zero i]; exact h
        · intro h; exact h 0
      rw [this, MeasureTheory.volume_pi_pi]
      simp
    have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)), x 0 ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simpa using hnull
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with x hx
    apply ContinuousAt.continuousWithinAt
    have hopen : IsOpen {y : Fin 1 → ℝ | y 0 ≠ 1} :=
      isOpen_ne_fun (continuous_apply 0) continuous_const
    have : (fun y : Fin 1 → ℝ => gc (y 0)) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [gc, hy]
    exact (continuousAt_const.congr this.symm)

theorem solution : ¬ statement := by
  intro h
  have hg := h gc (by rw [RecurrenceAdmissible, gc_one]; norm_num)
    (fun x _ => by simp only [gc]; split_ifs <;> norm_num)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, by simp [gc]⟩
    (Or.inl ⟨⟨2, fun x _ => by simp only [gc]; split_ifs <;> norm_num⟩, gc_riemann⟩)
  obtain ⟨t, ht, _⟩ := hg
  rw [gc_tau] at ht
  exact EReal.coe_ne_top t ht.symm

end Problems.A2609_09366_01
