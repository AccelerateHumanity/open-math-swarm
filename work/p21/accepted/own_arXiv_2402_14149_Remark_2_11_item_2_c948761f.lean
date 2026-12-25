import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-!
# `E[T_MRCA(0, δ_l + δ_l')]` for the continuum seed-bank coalescent is not monotone in `l`

Source: L. Jiao, Properties of the continuum seed-bank coalescent, arXiv:2402.14149, Remark 2.11,
item 2. Only two individuals occur in the statement, so the process is defined for two
individuals, following Definition 2.1 and formula (2.5) of the paper.

The main result is `dips`: for every nonzero finite measure `μ` on `(0, ∞)` with
`∫ (1 / l) μ(dl) < ∞` and every `l' > 0`, the function `l ↦ E[T_MRCA(0, δ_l + δ_l')]` takes at some
`l₁` a value smaller than at some `l₀ < l₁` and smaller than at some `l₂ > l₁`.
-/

namespace Swarm

/-- The state space of the continuum seed-bank `2`-coalescent, i.e. the marked partitions of
`{1, 2}` with flags in `[0, ∞)`. `Sum.inl (a, b)` is the partition `{1}{2}` with flag `a` on the
block `{1}` and flag `b` on the block `{2}`; `Sum.inr a` is the partition `{1, 2}` with flag `a`.
Flag `0` means active, flag `l > 0` means dormant with transition rate `l`. -/
abbrev State : Type := (ℝ≥0 × ℝ≥0) ⊕ ℝ≥0

/-- The rate at which the flag of one block changes: an active block (flag `0`) gets a flag in `B`
at rate `μ B`, a dormant block with flag `l > 0` becomes active at rate `l`. -/
noncomputable def flagRate (μ : Measure ℝ≥0) (a : ℝ≥0) : Measure ℝ≥0 :=
  if a = 0 then μ else (a : ℝ≥0∞) • Measure.dirac 0

/-- The transition rates of the continuum seed-bank `2`-coalescent (Definition 2.1 of the paper):
`rates μ x B` is the rate of jumping from `x` into `B`. The flag of each block changes at the rates
`flagRate`, and two active blocks merge into one active block at rate `1`. -/
noncomputable def rates (μ : Measure ℝ≥0) : State → Measure State
  | Sum.inl (a, b) =>
      (flagRate μ a).map (fun l => Sum.inl (l, b)) + (flagRate μ b).map (fun l => Sum.inl (a, l))
        + (if a = 0 ∧ b = 0 then Measure.dirac (Sum.inr 0) else 0)
  | Sum.inr a => (flagRate μ a).map Sum.inr

/-- The total jump rate in the state `x`. -/
noncomputable def totalRate (μ : Measure ℝ≥0) (x : State) : ℝ≥0∞ := rates μ x Set.univ

/-- The law of the state after a jump from `x`: the normalised jump rates (if no jump is possible
from `x`, the chain stays in `x`). -/
noncomputable def jumpLaw (μ : Measure ℝ≥0) (x : State) : Measure State :=
  if totalRate μ x = 0 then Measure.dirac x else (totalRate μ x)⁻¹ • rates μ x

lemma flagRate_univ (μ : Measure ℝ≥0) (a : ℝ≥0) :
    flagRate μ a Set.univ = if a = 0 then μ Set.univ else (a : ℝ≥0∞) := by
  unfold flagRate; split_ifs <;> simp

lemma measurable_flagRate (μ : Measure ℝ≥0) : Measurable (flagRate μ) := by
  unfold flagRate
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [smul_apply, smul_eq_mul]
  fun_prop

instance (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (a : ℝ≥0) : IsFiniteMeasure (flagRate μ a) := by
  constructor
  rw [flagRate_univ]
  split_ifs
  · exact measure_lt_top _ _
  · exact ENNReal.coe_lt_top

lemma measurable_rates (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Measurable (rates μ) := by
  have key : ∀ F : (ℝ≥0 × ℝ≥0) × ℝ≥0 → State, Measurable F → ∀ g : ℝ≥0 × ℝ≥0 → ℝ≥0, Measurable g →
      Measurable fun p : ℝ≥0 × ℝ≥0 => (flagRate μ (g p)).map (fun l => F (p, l)) := by
    intro F hF g hg
    have : (fun p : ℝ≥0 × ℝ≥0 => (flagRate μ (g p)).map (fun l => F (p, l))) =
        fun p => if g p = 0 then μ.map (fun l => F (p, l))
          else (g p : ℝ≥0∞) • Measure.dirac (F (p, 0)) := by
      funext p
      unfold flagRate
      split_ifs
      · rfl
      · have hq : Measurable fun l => F (p, l) := hF.comp measurable_prodMk_left
        rw [Measure.map_smul (hf := hq.aemeasurable), Measure.map_dirac' hq]
    rw [this]
    refine Measurable.ite (hg (measurableSet_singleton 0)) ?_ ?_
    · refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have : (fun p : ℝ≥0 × ℝ≥0 => μ.map (fun l => F (p, l)) s)
          = fun p => μ (Prod.mk p ⁻¹' (F ⁻¹' s)) := by
        funext p
        rw [Measure.map_apply (by fun_prop) hs]; rfl
      rw [this]
      exact measurable_measure_prodMk_left (hF hs)
    · refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      simp only [smul_apply, smul_eq_mul]
      refine Measurable.mul (by fun_prop) ?_
      exact (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (by fun_prop))
  refine measurable_fun_sum ?_ ?_
  · have h1 := key (fun q => Sum.inl (q.2, q.1.2)) (by fun_prop) Prod.fst measurable_fst
    have h2 := key (fun q => Sum.inl (q.1.1, q.2)) (by fun_prop) Prod.snd measurable_snd
    have h3 : Measurable fun p : ℝ≥0 × ℝ≥0 =>
        (if p.1 = 0 ∧ p.2 = 0 then Measure.dirac (Sum.inr 0) else 0 : Measure State) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurable_fst (measurableSet_singleton 0)).inter
        (measurable_snd (measurableSet_singleton 0))
    exact (h1.add h2).add h3
  · have h1 := key (fun q => Sum.inr q.2) (by fun_prop) Prod.fst measurable_fst
    exact h1.comp (measurable_id.prodMk measurable_const : Measurable fun a : ℝ≥0 => (a, (0:ℝ≥0)))

lemma totalRate_inl (μ : Measure ℝ≥0) (a b : ℝ≥0) :
    totalRate μ (Sum.inl (a, b)) = (if a = 0 then μ Set.univ else (a : ℝ≥0∞)) +
      (if b = 0 then μ Set.univ else (b : ℝ≥0∞)) + (if a = 0 ∧ b = 0 then 1 else 0) := by
  unfold totalRate rates
  simp only [add_apply]
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
    flagRate_univ, flagRate_univ]
  congr 1
  split_ifs <;> simp

lemma totalRate_inr (μ : Measure ℝ≥0) (a : ℝ≥0) :
    totalRate μ (Sum.inr a) = if a = 0 then μ Set.univ else (a : ℝ≥0∞) := by
  unfold totalRate rates
  simp only
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, flagRate_univ]

lemma totalRate_ne_top (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) : totalRate μ x ≠ ∞ := by
  rcases x with ⟨a, b⟩ | a
  · rw [totalRate_inl]
    split_ifs <;> simp [measure_ne_top]
  · rw [totalRate_inr]
    split_ifs <;> simp [measure_ne_top]

lemma measurable_totalRate (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Measurable (totalRate μ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (measurable_rates μ)

lemma measurable_jumpLaw (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Measurable (jumpLaw μ) := by
  refine Measurable.ite (measurable_totalRate μ (measurableSet_singleton 0))
    Measure.measurable_dirac ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [smul_apply, smul_eq_mul]
  exact (measurable_totalRate μ).inv.mul ((Measure.measurable_coe hs).comp (measurable_rates μ))

/-- The transition kernel of the embedded jump chain. -/
noncomputable def jumpKernel (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Kernel State State :=
  ⟨jumpLaw μ, measurable_jumpLaw μ⟩

instance (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : IsMarkovKernel (jumpKernel μ) := by
  constructor
  intro x
  constructor
  change jumpLaw μ x Set.univ = 1
  unfold jumpLaw
  split_ifs with h
  · simp
  · simp only [smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (totalRate_ne_top μ x)

/-- The law of the embedded jump chain `(Y 0, Y 1, ...)` started at `x`: the Markov chain with
transition kernel `jumpKernel μ` (Ionescu-Tulcea theorem). -/
noncomputable def chainLaw (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) :
    Measure (ℕ → State) :=
  Kernel.traj (X := fun _ => State)
    (fun n => (jumpKernel μ).comap (fun h : (i : Finset.Iic n) → State => h ⟨n, by simp⟩)
      (measurable_pi_apply _)) 0 (fun _ => x)

/-- The probability space carrying the process, as in (2.5) of the paper: the embedded jump chain
`Y` together with an independent sequence `D` of independent exponential variables with
parameter `1`. -/
noncomputable def law (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) :
    Measure ((ℕ → State) × (ℕ → ℝ)) :=
  (chainLaw μ x).prod (Measure.infinitePi fun _ => expMeasure 1)

/-- The time of the `k`-th jump: the holding time in the `j`-th visited state `Y j` is
`D j / totalRate μ (Y j)`. -/
noncomputable def jumpTime (μ : Measure ℝ≥0) (w : (ℕ → State) × (ℕ → ℝ)) (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range k, ENNReal.ofReal (w.2 j) / totalRate μ (w.1 j)

/-- `IsAt μ w t x`: the continuum seed-bank `2`-coalescent is in the state `x` at time `t`, i.e.
`x = Y k` for the `k` such that `t` lies between the `k`-th and the `(k+1)`-st jump time. -/
def IsAt (μ : Measure ℝ≥0) (w : (ℕ → State) × (ℕ → ℝ)) (t : ℝ≥0) (x : State) : Prop :=
  ∃ k, jumpTime μ w k ≤ t ∧ (t : ℝ≥0∞) < jumpTime μ w (k + 1) ∧ w.1 k = x

/-- The time to the most recent common ancestor (1.2): the infimum of the times `t > 0` at which
there is exactly one active block and no dormant block (`∞` if there is no such time). -/
noncomputable def TMRCA (μ : Measure ℝ≥0) (w : (ℕ → State) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : 0 < t ∧ IsAt μ w t (Sum.inr 0)), (t : ℝ≥0∞)

/-- `E[T_MRCA(0, δ_l + δ_l')]` for `l, l' > 0`: the expected time to the most recent common ancestor
for the process started from no active block and two dormant blocks with rates `l` and `l'`. -/
noncomputable def expectedTMRCA (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (l l' : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ w, TMRCA μ w ∂(law μ (Sum.inl (l, l')))

/-- **Remark 2.11, item 2 of arXiv:2402.14149.** For every finite measure `μ` on `(0, ∞)` (a measure
on `[0, ∞)` without mass at `0`) and every fixed `l' > 0`, the expectation
`E[T_MRCA(0, δ_l + δ_l')]` is monotone (in one direction or the other) as a function of
`l ∈ (0, ∞)`. -/
def Statement : Prop :=
  ∀ (μ : Measure ℝ≥0) [IsFiniteMeasure μ], μ {0} = 0 → ∀ l' : ℝ≥0, 0 < l' →
    AntitoneOn (fun l => expectedTMRCA μ l l') (Set.Ioi 0) ∨
      MonotoneOn (fun l => expectedTMRCA μ l l') (Set.Ioi 0)

/-! ### One-step equation and expectations along the chain -/

/-- One step of the chain acting on functions. -/
noncomputable def stp (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (F : State → ℝ≥0∞) : State → ℝ≥0∞ :=
  fun x => ∫⁻ y, F y ∂(jumpKernel μ x)

lemma measurable_stp (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {F : State → ℝ≥0∞} (hF : Measurable F) :
    Measurable (stp μ F) := hF.lintegral_kernel

lemma chain_zero (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) {F : State → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ y, F (y 0) ∂(chainLaw μ x) = F x := by
  unfold chainLaw
  rw [Kernel.lintegral_traj _ (by fun_prop)]
  simp [Function.updateFinset]

lemma traj_succ {κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → State) State}
    [∀ n, IsMarkovKernel (κ n)] (x : (i : Finset.Iic 0) → State) (n : ℕ)
    {F : State × State → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F (y n, y (n + 1)) ∂(Kernel.traj (X := fun _ => State) κ 0 x)
      = ∫⁻ h, ∫⁻ z, F (h ⟨n, by simp⟩, z) ∂(κ n h) ∂(Kernel.partialTraj (X := fun _ => State) κ 0 n x) := by
  rw [← Kernel.traj_comp_partialTraj (X := fun _ => State) (κ := κ) (Nat.zero_le n),
    Kernel.comp_apply,
    Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
  refine lintegral_congr fun h => ?_
  rw [Kernel.lintegral_traj _ (by fun_prop)]
  have h2 := Kernel.map_traj_succ_self (X := fun _ => State) (κ := κ) (a := n)
  rw [← h2, Kernel.map_apply _ (by fun_prop), lintegral_map (by fun_prop) (by fun_prop)]
  simp [Function.updateFinset]

lemma chain_succ' (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) (n : ℕ)
    {F : State × State → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F (y n, y (n + 1)) ∂(chainLaw μ x)
      = ∫⁻ y, ∫⁻ z, F (y n, z) ∂(jumpKernel μ (y n)) ∂(chainLaw μ x) := by
  have hm : Measurable fun q : State => ∫⁻ z, F (q, z) ∂(jumpKernel μ q) :=
    hF.lintegral_kernel_prod_right'
  unfold chainLaw
  rw [traj_succ _ n hF, ← Kernel.traj_map_frestrictLe_apply,
    lintegral_map ?_ (Preorder.measurable_frestrictLe n)]
  · rfl
  · exact hm.comp (measurable_pi_apply _)

lemma chain_iter (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) (n : ℕ) :
    ∀ {F : State → ℝ≥0∞}, Measurable F →
    ∫⁻ y, F (y n) ∂(chainLaw μ x) = (stp μ)^[n] F x := by
  induction n with
  | zero => intro F hF; exact chain_zero μ x hF
  | succ n ih =>
    intro F hF
    have := chain_succ' μ x n (F := fun q => F q.2) (by fun_prop)
    simp only at this
    rw [this, Function.iterate_succ_apply]
    exact ih (measurable_stp μ hF)

lemma lintegral_exp : ∫⁻ t, ENNReal.ofReal t ∂(expMeasure 1) = 1 := by
  have h1 : ∫⁻ t, ENNReal.ofReal t ∂(expMeasure 1)
      = ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t) * t ^ ((2:ℝ) - 1)) := by
    unfold expMeasure gammaMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold gammaPDF; fun_prop) (by fun_prop),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply, Set.indicator, Set.mem_Ioi]
    split_ifs with h
    · rw [gammaPDF_of_nonneg h.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      norm_num
    · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h), mul_zero]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent (by norm_num)),
    ← Real.Gamma_eq_integral (by norm_num)]
  · norm_num
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have : (0:ℝ) < t := ht
    simp only [Pi.zero_apply]
    positivity

lemma exp_pos_ae : ∀ᵐ t ∂(expMeasure 1), 0 < t := by
  unfold expMeasure gammaMeasure
  rw [ae_withDensity_iff (by unfold gammaPDF; fun_prop)]
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with t h0 ht
  by_contra h
  exact ht (gammaPDF_of_neg (lt_of_le_of_ne (not_lt.1 h) h0))

/-! ### The path-wise description of `TMRCA` -/

/-- The inverse total rate, on the states with two blocks. -/
noncomputable def gg (μ : Measure ℝ≥0) : State → ℝ≥0∞
  | Sum.inl p => (totalRate μ (Sum.inl p))⁻¹
  | Sum.inr _ => 0

/-- The indicator of the states with two blocks. -/
def nn : State → ℝ≥0∞
  | Sum.inl _ => 1
  | Sum.inr _ => 0

lemma measurable_gg (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Measurable (gg μ) :=
  measurable_fun_sum ((measurable_totalRate μ).comp measurable_inl).inv measurable_const

lemma measurable_nn : Measurable nn := measurable_fun_sum measurable_const measurable_const

lemma totalRate_inl_ne_zero (μ : Measure ℝ≥0) (p : ℝ≥0 × ℝ≥0) :
    totalRate μ (Sum.inl p) ≠ 0 := by
  obtain ⟨a, b⟩ := p
  rw [totalRate_inl]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-- Admissible paths. -/
def Good (w : (ℕ → State) × (ℕ → ℝ)) : Prop :=
  (∀ j, 0 < w.2 j) ∧ (∃ p, w.1 0 = Sum.inl p) ∧
  (∀ n a, w.1 n = Sum.inr a → ∃ b, w.1 (n + 1) = Sum.inr b) ∧
  (∀ n p a, w.1 n = Sum.inl p → w.1 (n + 1) = Sum.inr a → a = 0)

lemma good_mono {w : (ℕ → State) × (ℕ → ℝ)} (hw : Good w) {k j : ℕ} (hkj : k ≤ j) {a : ℝ≥0}
    (hk : w.1 k = Sum.inr a) : ∃ b, w.1 j = Sum.inr b := by
  induction j, hkj using Nat.le_induction with
  | base => exact ⟨a, hk⟩
  | succ n _ ih => obtain ⟨b, hb⟩ := ih; exact hw.2.2.1 n b hb

/-- The total time spent in the states with two blocks. -/
noncomputable def twoTime (μ : Measure ℝ≥0) (w : (ℕ → State) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ∑' j, gg μ (w.1 j) * ENNReal.ofReal (w.2 j)

lemma twoTime_le (μ : Measure ℝ≥0) {w : (ℕ → State) × (ℕ → ℝ)} (hw : Good w) :
    twoTime μ w ≤ TMRCA μ w := by
  refine le_iInf₂ fun t ht => ?_
  obtain ⟨_, k, h1, _, h3⟩ := ht
  refine le_trans ?_ h1
  unfold twoTime jumpTime
  rw [tsum_eq_sum (s := Finset.range k)]
  · refine Finset.sum_le_sum fun j _ => ?_
    rcases w.1 j with p | a
    · simp only [gg]; rw [mul_comm, div_eq_mul_inv]
    · simp [gg]
  · intro j hj
    obtain ⟨b, hb⟩ := good_mono hw (not_lt.1 (by simpa using hj)) h3
    simp [hb, gg]

lemma le_twoTime (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {w : (ℕ → State) × (ℕ → ℝ)} (hw : Good w)
    (h : ∃ k a, w.1 k = Sum.inr a) : TMRCA μ w ≤ twoTime μ w := by
  classical
  set k := Nat.find h with hk
  obtain ⟨a, ha⟩ := Nat.find_spec h
  rw [← hk] at ha
  have hlt : ∀ j < k, ∃ p, w.1 j = Sum.inl p := by
    intro j hj
    have := Nat.find_min h hj
    rcases hq : w.1 j with p | b
    · exact ⟨p, rfl⟩
    · exact absurd ⟨b, hq⟩ this
  obtain ⟨p0, hp0⟩ := hw.2.1
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, hp0] at ha
    cases ha
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have ha0 : a = 0 := by
    obtain ⟨p, hp⟩ := hlt m (by omega)
    exact hw.2.2.2 m p a hp (by rw [← ha, hm])
  subst ha0
  have hS : jumpTime μ w k ≤ twoTime μ w := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (sum_le_tsum (Finset.range k))
    obtain ⟨p, hp⟩ := hlt j (by simpa using hj)
    rw [hp]; simp only [gg]; rw [mul_comm, div_eq_mul_inv]
  refine le_trans ?_ hS
  have hfin : jumpTime μ w k ≠ ∞ := by
    unfold jumpTime
    refine (ENNReal.sum_lt_top.2 fun j hj => ?_).ne
    obtain ⟨p, hp⟩ := hlt j (by simpa using hj)
    rw [hp]
    exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (totalRate_inl_ne_zero μ p)
  have hterm : ∀ j, ENNReal.ofReal (w.2 j) / totalRate μ (w.1 j) ≠ 0 := by
    intro j
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.2 (hw.1 j)).ne' (totalRate_ne_top μ _)).ne'
  have hpos : jumpTime μ w k ≠ 0 := by
    unfold jumpTime
    intro h0
    rw [Finset.sum_eq_zero_iff] at h0
    exact hterm 0 (h0 0 (by simp; omega))
  refine iInf₂_le_of_le (jumpTime μ w k).toNNReal ⟨?_, k, ?_, ?_, ha⟩ ?_
  · exact ENNReal.toNNReal_pos hpos hfin
  · rw [ENNReal.coe_toNNReal hfin]
  · rw [ENNReal.coe_toNNReal hfin]
    conv_rhs => rw [jumpTime, Finset.sum_range_succ]
    exact ENNReal.lt_add_right hfin (hterm k)
  · rw [ENNReal.coe_toNNReal hfin]

/-! ### Integrals against the jump rates -/

/-- Integral against `flagRate`. -/
noncomputable def fl (μ : Measure ℝ≥0) (a : ℝ≥0) (G : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 then ∫⁻ l, G l ∂μ else a * G 0

lemma lintegral_flagRate (μ : Measure ℝ≥0) (a : ℝ≥0) (G : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ l, G l ∂(flagRate μ a) = fl μ a G := by
  unfold flagRate fl
  split_ifs
  · rfl
  · rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma lintegral_rates_inl (μ : Measure ℝ≥0) (a b : ℝ≥0) {F : State → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(rates μ (Sum.inl (a, b))) =
      fl μ a (fun l => F (Sum.inl (l, b))) + fl μ b (fun l => F (Sum.inl (a, l)))
        + (if a = 0 ∧ b = 0 then F (Sum.inr 0) else 0) := by
  unfold rates
  simp only
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_map hF (by fun_prop),
    lintegral_map hF (by fun_prop), lintegral_flagRate, lintegral_flagRate]
  congr 1
  split_ifs
  · rw [lintegral_dirac' _ hF]
  · simp

lemma lintegral_rates_inr (μ : Measure ℝ≥0) (a : ℝ≥0) {F : State → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(rates μ (Sum.inr a)) = fl μ a (fun l => F (Sum.inr l)) := by
  unfold rates
  simp only
  rw [lintegral_map hF (by fun_prop), lintegral_flagRate]

lemma stp_eq (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {F : State → ℝ≥0∞} (hF : Measurable F)
    (x : State) : stp μ F x =
      if totalRate μ x = 0 then F x else (totalRate μ x)⁻¹ * ∫⁻ y, F y ∂(rates μ x) := by
  change ∫⁻ y, F y ∂(jumpLaw μ x) = _
  unfold jumpLaw
  split_ifs
  · rw [lintegral_dirac' _ hF]
  · rw [lintegral_smul_measure, smul_eq_mul]

lemma stp_inl (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {F : State → ℝ≥0∞} (hF : Measurable F)
    (p : ℝ≥0 × ℝ≥0) : stp μ F (Sum.inl p) =
      (totalRate μ (Sum.inl p))⁻¹ * ∫⁻ y, F y ∂(rates μ (Sum.inl p)) := by
  rw [stp_eq μ hF, ite_eq_right (totalRate_inl_ne_zero μ p)]

lemma stp_inr (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {F : State → ℝ≥0∞} (hF : Measurable F)
    (h0 : ∀ a, F (Sum.inr a) = 0) (a : ℝ≥0) : stp μ F (Sum.inr a) = 0 := by
  rw [stp_eq μ hF, lintegral_rates_inr μ a hF]
  simp [h0, fl]

/-! ### Almost every path is admissible -/

/-- The forbidden transitions. -/
def Bad : Set (State × State) :=
  {q | (q.1 ∈ Set.range Sum.inr ∧ q.2 ∈ Set.range Sum.inl) ∨
    (q.1 ∈ Set.range Sum.inl ∧ q.2 ∈ Sum.inr '' {a | a ≠ 0})}

lemma measurableSet_Bad : MeasurableSet Bad := by
  have h0 : MeasurableSet {a : ℝ≥0 | a ≠ 0} := (measurableSet_singleton 0).compl
  exact ((measurable_fst measurableSet_range_inr).inter (measurable_snd measurableSet_range_inl)).union
    ((measurable_fst measurableSet_range_inl).inter (measurable_snd h0.inr_image))

lemma bad_zero (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) :
    ∫⁻ z, Bad.indicator 1 (x, z) ∂(jumpKernel μ x) = 0 := by
  have hF : Measurable fun z => Bad.indicator (1 : State × State → ℝ≥0∞) (x, z) :=
    (measurable_one.indicator measurableSet_Bad).comp measurable_prodMk_left
  change stp μ (fun z => Bad.indicator (1 : State × State → ℝ≥0∞) (x, z)) x = 0
  rcases x with ⟨a, b⟩ | a
  · rw [stp_inl μ hF, lintegral_rates_inl μ a b hF]
    simp [Bad, fl]
  · exact stp_inr μ hF (fun b => by simp [Bad]) a

lemma ae_not_bad (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) :
    ∀ᵐ y ∂(chainLaw μ x), ∀ n, (y n, y (n + 1)) ∉ Bad := by
  rw [ae_all_iff]
  intro n
  have hF : Measurable (Bad.indicator (1 : State × State → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Bad
  have h := chain_succ' μ x n hF
  simp only [bad_zero, lintegral_zero] at h
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  filter_upwards [h] with y hy hb
  simp [Set.indicator_of_mem hb] at hy

instance (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) : IsProbabilityMeasure (chainLaw μ x) := by
  unfold chainLaw; infer_instance

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

lemma ae_good (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (p : ℝ≥0 × ℝ≥0) :
    ∀ᵐ w ∂(law μ (Sum.inl p)), Good w := by
  have h1 : ∀ᵐ w ∂(law μ (Sum.inl p)), ∀ n, (w.1 n, w.1 (n + 1)) ∉ Bad :=
    Measure.quasiMeasurePreserving_fst.ae (ae_not_bad μ _)
  have h2 : ∀ᵐ w ∂(law μ (Sum.inl p)), ∀ j, 0 < w.2 j := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun y : ℕ → ℝ => ∀ j, 0 < y j) ?_
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) j).quasiMeasurePreserving.ae
      exp_pos_ae
  have h3 : ∀ᵐ w ∂(law μ (Sum.inl p)), ∃ p, w.1 0 = Sum.inl p := by
    have h3' : ∀ᵐ y ∂(chainLaw μ (Sum.inl p)), ∃ p, y 0 = Sum.inl p := by
      have hF : Measurable ((Set.range (Sum.inr : ℝ≥0 → State)).indicator (1 : State → ℝ≥0∞)) :=
        measurable_one.indicator measurableSet_range_inr
      have h := chain_zero μ (Sum.inl p) hF
      rw [Set.indicator_of_notMem (by simp), lintegral_eq_zero_iff (by fun_prop)] at h
      filter_upwards [h] with y hy
      rcases hq : y 0 with q | a
      · exact ⟨q, rfl⟩
      · simp [hq] at hy
    exact Measure.quasiMeasurePreserving_fst.ae h3'
  filter_upwards [h1, h2, h3] with w h1 h2 h3
  refine ⟨h2, h3, fun n a hn => ?_, fun n q a hn hn' => ?_⟩
  · rcases hq : w.1 (n + 1) with q | b
    · exact absurd (Or.inl ⟨⟨a, hn.symm⟩, ⟨q, hq.symm⟩⟩) (h1 n)
    · exact ⟨b, rfl⟩
  · by_contra ha
    exact h1 n (Or.inr ⟨⟨q, hn.symm⟩, ⟨a, ha, hn'.symm⟩⟩)

/-! ### Potentials -/

/-- The expected total cost along the chain. -/
noncomputable def pot (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (G : State → ℝ≥0∞) (x : State) : ℝ≥0∞ :=
  ∑' n, (stp μ)^[n] G x

lemma measurable_iter (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {G : State → ℝ≥0∞} (hG : Measurable G)
    (n : ℕ) : Measurable ((stp μ)^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_stp μ ih

lemma measurable_pot (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {G : State → ℝ≥0∞} (hG : Measurable G) :
    Measurable (pot μ G) := Measurable.tsum fun n => measurable_iter μ hG n

lemma pot_eq (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {G : State → ℝ≥0∞} (hG : Measurable G)
    (x : State) : pot μ G x = G x + stp μ (pot μ G) x := by
  unfold pot
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  conv_rhs => rw [stp]
  rw [lintegral_tsum fun n => (measurable_iter μ hG n).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [Function.iterate_succ_apply']; rfl

lemma pot_le (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {G W : State → ℝ≥0∞} (hG : Measurable G)
    (hW : ∀ x, G x + stp μ W x ≤ W x) (x : State) : pot μ G x ≤ W x := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    refine le_trans ?_ (hW x)
    rw [add_comm]
    refine add_le_add le_rfl ?_
    calc ∑ k ∈ Finset.range n, (stp μ)^[k + 1] G x
        = ∑ k ∈ Finset.range n, ∫⁻ y, (stp μ)^[k] G y ∂(jumpKernel μ x) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Function.iterate_succ_apply']; rfl
      _ = ∫⁻ y, ∑ k ∈ Finset.range n, (stp μ)^[k] G y ∂(jumpKernel μ x) :=
          (lintegral_finsetSum _ fun k _ => measurable_iter μ hG k).symm
      _ ≤ _ := lintegral_mono fun y => ih y

lemma pot_mono (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {G H : State → ℝ≥0∞} (hH : Measurable H)
    (h : ∀ x, G x ≤ H x) (hG : Measurable G) (x : State) : pot μ G x ≤ pot μ H x := by
  refine pot_le μ hG (fun y => ?_) x
  rw [pot_eq μ hH y]
  exact add_le_add (h y) le_rfl

lemma lintegral_twoTime (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) :
    ∫⁻ w, twoTime μ w ∂(law μ x) = pot μ (gg μ) x := by
  have hg := measurable_gg μ
  have hg1 : ∀ j, Measurable fun y : ℕ → State => gg μ (y j) := fun j => hg.comp (measurable_pi_apply j)
  have he1 : ∀ j, Measurable fun d : ℕ → ℝ => ENNReal.ofReal (d j) :=
    fun j => ENNReal.measurable_ofReal.comp (measurable_pi_apply j)
  unfold twoTime pot
  have hp : ∀ j, AEMeasurable (fun w : (ℕ → State) × (ℕ → ℝ) =>
      gg μ (w.1 j) * ENNReal.ofReal (w.2 j)) (law μ x) := fun j =>
    (((hg1 j).comp measurable_fst).mul ((he1 j).comp measurable_snd)).aemeasurable
  rw [lintegral_tsum hp]
  refine tsum_congr fun j => ?_
  unfold law
  rw [lintegral_prod_mul (f := fun y : ℕ → State => gg μ (y j))
    (g := fun d : ℕ → ℝ => ENNReal.ofReal (d j)) (hg1 j).aemeasurable (he1 j).aemeasurable, chain_iter μ x j hg]
  have : ∫⁻ d : ℕ → ℝ, ENNReal.ofReal (d j) ∂(Measure.infinitePi fun _ => expMeasure 1) = 1 := by
    rw [← lintegral_exp]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) j).lintegral_comp
      (f := fun t => ENNReal.ofReal t) (by fun_prop)
  rw [this, mul_one]

lemma ae_hits (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : State) (h : pot μ nn x ≠ ∞) :
    ∀ᵐ w ∂(law μ x), ∃ k a, w.1 k = Sum.inr a := by
  have hn := measurable_nn
  have hn1 : ∀ j, Measurable fun y : ℕ → State => nn (y j) := fun j => hn.comp (measurable_pi_apply j)
  have h1 : ∫⁻ y, ∑' n, nn (y n) ∂(chainLaw μ x) = pot μ nn x := by
    rw [lintegral_tsum fun j => (hn1 j).aemeasurable]
    exact tsum_congr fun j => chain_iter μ x j hn
  have h2 : ∀ᵐ y ∂(chainLaw μ x), ∑' n, nn (y n) < ∞ :=
    ae_lt_top (Measurable.tsum hn1) (by rw [h1]; exact h)
  refine Measure.quasiMeasurePreserving_fst.ae
    (p := fun y : ℕ → State => ∃ k a, y k = Sum.inr a) ?_
  filter_upwards [h2] with y hy
  by_contra hcon
  push Not at hcon
  have : ∀ n, nn (y n) = 1 := by
    intro n
    rcases hq : y n with q | a
    · rfl
    · exact absurd hq (hcon n a)
  simp [this] at hy

lemma expected_eq (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (l l' : ℝ≥0)
    (h : pot μ nn (Sum.inl (l, l')) ≠ ∞) :
    expectedTMRCA μ l l' = pot μ (gg μ) (Sum.inl (l, l')) := by
  rw [← lintegral_twoTime]
  refine le_antisymm (lintegral_mono_ae ?_)
    (lintegral_mono_ae ((ae_good μ _).mono fun w hw => twoTime_le μ hw))
  filter_upwards [ae_good μ (l, l'), ae_hits μ _ h] with w hw hh using le_twoTime μ hw hh

/-! ### Symmetry and the equations of the potential -/

/-- Invariance under exchanging the two blocks. -/
def Sym (F : State → ℝ≥0∞) : Prop := ∀ a b, F (Sum.inl (a, b)) = F (Sum.inl (b, a))

lemma totalRate_symm (μ : Measure ℝ≥0) (a b : ℝ≥0) :
    totalRate μ (Sum.inl (a, b)) = totalRate μ (Sum.inl (b, a)) := by
  rw [totalRate_inl, totalRate_inl]
  simp only [and_comm (a := a = 0)]
  congr 1
  exact add_comm _ _

lemma sym_stp (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {F : State → ℝ≥0∞} (hF : Measurable F)
    (h : Sym F) : Sym (stp μ F) := by
  intro a b
  rw [stp_inl μ hF, stp_inl μ hF, totalRate_symm, lintegral_rates_inl μ a b hF,
    lintegral_rates_inl μ b a hF]
  simp only [and_comm (a := a = 0)]
  congr 2
  rw [add_comm]
  congr 1 <;> congr 1 <;> funext l <;> exact h _ _

lemma sym_pot (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Sym (pot μ (gg μ)) := by
  have : ∀ n, Sym ((stp μ)^[n] (gg μ)) := by
    intro n
    induction n with
    | zero => intro a b; simp only [Function.iterate_zero, id, gg]; rw [totalRate_symm]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact sym_stp μ (measurable_iter μ (measurable_gg μ) n) ih
  intro a b
  exact tsum_congr fun n => this n a b

lemma pot_inr (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (a : ℝ≥0) : pot μ (gg μ) (Sum.inr a) = 0 := by
  have : ∀ n, ∀ a, (stp μ)^[n] (gg μ) (Sum.inr a) = 0 := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [Function.iterate_succ_apply']
      exact stp_inr μ (measurable_iter μ (measurable_gg μ) n) ih a
  simp [pot, this]

lemma pot_eqn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (a b : ℝ≥0) :
    totalRate μ (Sum.inl (a, b)) * pot μ (gg μ) (Sum.inl (a, b)) =
      1 + (fl μ a (fun l => pot μ (gg μ) (Sum.inl (l, b)))
        + fl μ b (fun l => pot μ (gg μ) (Sum.inl (a, l)))) := by
  have hm := measurable_pot μ (measurable_gg μ)
  have h0 := totalRate_inl_ne_zero μ (a, b)
  have h1 := totalRate_ne_top μ (Sum.inl (a, b))
  conv_lhs => rw [pot_eq μ (measurable_gg μ), stp_inl μ hm, lintegral_rates_inl μ a b hm]
  simp only [gg, pot_inr, ite_self, add_zero]
  rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]

/-! ### A finite supersolution -/

lemma exists_delta (μ : Measure ℝ≥0) (hK : ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ d : ℝ≥0, 0 < d ∧ ∫⁻ l : ℝ≥0, (if l < d then ((l⁻¹ : ℝ≥0) : ℝ≥0∞) else 0) ∂μ < ε := by
  have hlim : Filter.Tendsto (fun n : ℕ => ∫⁻ l : ℝ≥0,
      (if l < 1 / ((n : ℝ≥0) + 1) then ((l⁻¹ : ℝ≥0) : ℝ≥0∞) else 0) ∂μ) Filter.atTop
      (nhds (∫⁻ _ : ℝ≥0, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun l : ℝ≥0 => ((l⁻¹ : ℝ≥0) : ℝ≥0∞))
      (fun n => ?_) (fun n => ?_) hK ?_
    · exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
    · refine .of_forall fun l => ?_
      dsimp only
      split_ifs <;> simp
    · refine .of_forall fun l => ?_
      by_cases hl : l = 0
      · simp [hl]
      · refine tendsto_const_nhds.congr' ?_
        have ht : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [ht.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hl))] with n hn
        rw [ite_eq_right (not_lt.2 hn.le)]
  rw [lintegral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((n : ℝ≥0) + 1), by positivity, hn⟩

/-- `φ(l) = α + β / l`. -/
noncomputable def phi (α β l : ℝ≥0) : ℝ≥0 := α + β * l⁻¹

/-- The supersolution. -/
noncomputable def WW (α β B : ℝ≥0) : State → ℝ≥0∞
  | Sum.inr _ => 0
  | Sum.inl (a, b) =>
      if a = 0 then (if b = 0 then (B : ℝ≥0∞) else ((B + phi α β b : ℝ≥0) : ℝ≥0∞))
      else (if b = 0 then ((B + phi α β a : ℝ≥0) : ℝ≥0∞) else
        ((1 + (a + b)⁻¹ + B + (a * phi α β b + b * phi α β a) * (a + b)⁻¹ : ℝ≥0) : ℝ≥0∞))

lemma measurable_WW (α β B : ℝ≥0) : Measurable (WW α β B) := by
  refine measurable_fun_sum ?_ measurable_const
  have ha : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have hb : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 = 0} := measurable_snd (measurableSet_singleton 0)
  have hp : Measurable (phi α β) := by unfold phi; fun_prop
  exact Measurable.ite ha (Measurable.ite hb measurable_const (by fun_prop))
    (Measurable.ite hb (by fun_prop) (by fun_prop))

lemma sym_WW (α β B : ℝ≥0) : Sym (WW α β B) := by
  intro a b
  simp only [WW]
  split_ifs <;> first | rfl | (congr 1; rw [add_comm a b, add_comm (a * _)])

/-- The pointwise inequality behind the supersolution. -/
lemma point_ineq {α β l m d : ℝ≥0} (hl : 0 < l) (hm : 0 < m) (hd : 0 < d) (hβ : 1 ≤ β) :
    (l + m)⁻¹ + (l * phi α β m + m * phi α β l) * (l + m)⁻¹ ≤
      phi α β l + β * ((if m < d then m⁻¹ else 0) + l * (d⁻¹ * d⁻¹)) := by
  have key : l * (m⁻¹ * (l + m)⁻¹) ≤ (if m < d then m⁻¹ else 0) + l * (d⁻¹ * d⁻¹) := by
    split_ifs with h
    · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      calc l * (m⁻¹ * (l + m)⁻¹) = m⁻¹ * (l * (l + m)⁻¹) := by ring
        _ ≤ m⁻¹ * 1 := by
          gcongr
          rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le
        _ = _ := mul_one _
    · rw [zero_add]
      have h' := not_lt.1 h
      have : d ≤ l + m := h'.trans (le_add_of_nonneg_left zero_le)
      gcongr
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right key β))
  have h1 : (l * phi α β m + m * phi α β l) * (l + m)⁻¹
      = α + β * (m * (l⁻¹ * (l + m)⁻¹)) + β * (l * (m⁻¹ * (l + m)⁻¹)) := by
    unfold phi
    field_simp
    ring
  have h2 : phi α β l = α + β * (m * (l⁻¹ * (l + m)⁻¹)) + β * (l + m)⁻¹ := by
    unfold phi
    field_simp
    ring
  rw [h1, h2]
  have h3 : (l + m)⁻¹ ≤ β * (l + m)⁻¹ := le_mul_of_one_le_left zero_le hβ
  calc _ = α + β * (m * (l⁻¹ * (l + m)⁻¹)) + (l + m)⁻¹ + β * (l * (m⁻¹ * (l + m)⁻¹)) := by ring
    _ ≤ _ := by gcongr

lemma ae_pos {μ : Measure ℝ≥0} (h0 : μ {0} = 0) : ∀ᵐ l ∂μ, 0 < l := by
  rw [ae_iff]
  simpa using h0

/-- The cost for which the supersolution works. -/
noncomputable def cost (μ : Measure ℝ≥0) (x : State) : ℝ≥0∞ := gg μ x + nn x

lemma super_of_mul (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {W : State → ℝ≥0∞} (hW : Measurable W)
    (p : ℝ≥0 × ℝ≥0)
    (h : 1 + totalRate μ (Sum.inl p) + ∫⁻ y, W y ∂(rates μ (Sum.inl p))
      ≤ totalRate μ (Sum.inl p) * W (Sum.inl p)) :
    cost μ (Sum.inl p) + stp μ W (Sum.inl p) ≤ W (Sum.inl p) := by
  have h0 := totalRate_inl_ne_zero μ p
  have h1 := totalRate_ne_top μ (Sum.inl p)
  rw [stp_inl μ hW]
  simp only [cost, gg, nn]
  calc _ = (totalRate μ (Sum.inl p))⁻¹ * (1 + totalRate μ (Sum.inl p) +
        ∫⁻ y, W y ∂(rates μ (Sum.inl p))) := by
        rw [mul_add, mul_add, ENNReal.inv_mul_cancel h0 h1, mul_one]
    _ ≤ (totalRate μ (Sum.inl p))⁻¹ * (totalRate μ (Sum.inl p) * W (Sum.inl p)) := by gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]

lemma exists_super (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (h0 : μ {0} = 0)
    (hK : ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞) :
    ∃ α β B : ℝ≥0, ∀ x, cost μ x + stp μ (WW α β B) x ≤ WW α β B x := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ≥0∞) = μ Set.univ :=
    ⟨(μ Set.univ).toNNReal, ENNReal.coe_toNNReal (measure_ne_top _ _)⟩
  obtain ⟨d, hd, hdε⟩ := exists_delta μ hK (ε := 2⁻¹) (by simp)
  set β : ℝ≥0 := 2 * (1 + 2 * c) with hβ
  set α : ℝ≥0 := 1 + β * (d⁻¹ * d⁻¹ * c) with hα
  have hβ1 : 1 ≤ β := by
    rw [hβ]
    calc (1:ℝ≥0) ≤ 2 * (1 + 0) := by norm_num
      _ ≤ _ := by gcongr; exact zero_le
  have hphi : ∫⁻ l, (phi α β l : ℝ≥0∞) ∂μ ≠ ∞ := by
    have : ∫⁻ l, (phi α β l : ℝ≥0∞) ∂μ = α * c + β * ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ := by
      simp only [phi, ENNReal.coe_add, ENNReal.coe_mul]
      rw [lintegral_add_left measurable_const, lintegral_const, hc,
        lintegral_const_mul _ (by fun_prop)]
    rw [this]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hK⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ≥0, (I : ℝ≥0∞) = ∫⁻ l, (phi α β l : ℝ≥0∞) ∂μ :=
    ⟨_, ENNReal.coe_toNNReal hphi⟩
  set B : ℝ≥0 := 2 + 2 * c + 2 * I with hB
  clear_value B α β
  have hW := measurable_WW α β B
  have hS := sym_WW α β B
  have hphim : Measurable fun l => (phi α β l : ℝ≥0∞) := by unfold phi; fun_prop
  -- the case of one active and one dormant block
  have hone : ∀ l : ℝ≥0, l ≠ 0 →
      cost μ (Sum.inl (l, 0)) + stp μ (WW α β B) (Sum.inl (l, 0)) ≤ WW α β B (Sum.inl (l, 0)) := by
    intro l hl
    have hlp : 0 < l := pos_iff_ne_zero.2 hl
    refine super_of_mul μ hW _ ?_
    rw [lintegral_rates_inl μ l 0 hW, totalRate_inl]
    simp only [fl, hl, false_and, ite_false, ite_true, add_zero, WW]
    have hint : ∫⁻ m, (if m = 0 then ((B + phi α β l : ℝ≥0) : ℝ≥0∞) else
        ((1 + (l + m)⁻¹ + B + (l * phi α β m + m * phi α β l) * (l + m)⁻¹ : ℝ≥0) : ℝ≥0∞)) ∂μ
        ≤ ((1 + B + phi α β l + β * (l * (d⁻¹ * d⁻¹)) : ℝ≥0) : ℝ≥0∞) * c + β * 2⁻¹ := by
      calc _ ≤ ∫⁻ m, (((1 + B + phi α β l + β * (l * (d⁻¹ * d⁻¹)) : ℝ≥0) : ℝ≥0∞)
            + β * (if m < d then ((m⁻¹ : ℝ≥0) : ℝ≥0∞) else 0)) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_pos h0] with m hm
            rw [ite_eq_right hm.ne']
            have hp := point_ineq (α := α) hlp hm hd hβ1
            have hq : (1 + (l + m)⁻¹ + B + (l * phi α β m + m * phi α β l) * (l + m)⁻¹ : ℝ≥0) ≤
                (1 + B + phi α β l + β * (l * (d⁻¹ * d⁻¹))) + β * (if m < d then m⁻¹ else 0) := by
              calc _ = 1 + B + ((l + m)⁻¹ + (l * phi α β m + m * phi α β l) * (l + m)⁻¹) := by ring
                _ ≤ 1 + B + (phi α β l + β * ((if m < d then m⁻¹ else 0) + l * (d⁻¹ * d⁻¹))) := by
                  gcongr
                _ = _ := by ring
            refine (ENNReal.coe_le_coe.2 hq).trans (le_of_eq ?_)
            split_ifs <;> push_cast <;> rfl
        _ = ((1 + B + phi α β l + β * (l * (d⁻¹ * d⁻¹)) : ℝ≥0) : ℝ≥0∞) * c
              + β * ∫⁻ m, (if m < d then ((m⁻¹ : ℝ≥0) : ℝ≥0∞) else 0) ∂μ := by
            rw [lintegral_add_left measurable_const, lintegral_const, ← hc,
              lintegral_const_mul _ (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)]
        _ ≤ _ := by gcongr
    refine (add_le_add le_rfl (add_le_add le_rfl hint)).trans ?_
    rw [← hc]
    have h2 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv two_ne_zero]; rfl
    rw [h2]
    have hfin : 1 + (l + c) + (l * B + ((1 + B + phi α β l + β * (l * (d⁻¹ * d⁻¹))) * c + β * 2⁻¹))
        ≤ (l + c) * (B + phi α β l) := by
      have e1 : l * phi α β l = l * α + β := by unfold phi; field_simp
      have e2 : β * 2⁻¹ = 1 + 2 * c := by rw [hβ]; field_simp
      have e3 : β = (1 + 2 * c) + (1 + 2 * c) := by rw [hβ]; ring
      have e4 : l * α = l + β * (l * (d⁻¹ * d⁻¹)) * c := by rw [hα]; ring
      have e5 : l * phi α β l = l + β * (l * (d⁻¹ * d⁻¹)) * c + ((1 + 2 * c) + (1 + 2 * c)) := by
        rw [e1, e4, ← e3]
      have e6 : (l + c) * (B + phi α β l) = l * B + l * phi α β l + c * B + c * phi α β l := by ring
      rw [e6, e5, e2]
      apply le_of_eq
      ring
    exact_mod_cast hfin
  refine ⟨α, β, B, ?_⟩
  rintro (⟨a, b⟩ | a)
  · by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb
      refine super_of_mul μ hW _ ?_
      rw [lintegral_rates_inl μ 0 0 hW, totalRate_inl]
      simp only [fl, and_self, ite_true, WW, add_zero]
      have hint : ∫⁻ m, (if m = 0 then (B : ℝ≥0∞) else ((B + phi α β m : ℝ≥0) : ℝ≥0∞)) ∂μ
          = ((B * c + I : ℝ≥0) : ℝ≥0∞) := by
        rw [lintegral_congr_ae (g := fun m => (B : ℝ≥0∞) + (phi α β m : ℝ≥0∞))]
        · rw [lintegral_add_left measurable_const, lintegral_const, ← hc, ← hI]
          push_cast; rfl
        · filter_upwards [ae_pos h0] with m hm
          rw [ite_eq_right hm.ne', ENNReal.coe_add]
      rw [hint, ← hc]
      have hfin : 1 + (c + c + 1) + ((B * c + I) + (B * c + I)) ≤ (c + c + 1) * B := by
        have : (c + c + 1) * B = B * c + B * c + (2 + 2 * c + 2 * I) := by
          rw [add_mul, one_mul]; nth_rw 2 [hB]; ring
        rw [this]
        apply le_of_eq
        ring
      exact_mod_cast hfin
    · subst ha
      have e := sym_stp μ hW hS 0 b
      rw [e, hS 0 b]
      have e2 : cost μ (Sum.inl (0, b)) = cost μ (Sum.inl (b, 0)) := by
        simp only [cost, gg, nn]; rw [totalRate_symm]
      rw [e2]
      exact hone b hb
    · subst hb
      exact hone a ha
    · refine super_of_mul μ hW _ ?_
      rw [lintegral_rates_inl μ a b hW, totalRate_inl]
      simp only [fl, ha, hb, false_and, ite_false, ite_true, add_zero, WW]
      have hab : a + b ≠ 0 := by simp [ha]
      have hfin : 1 + (a + b) + (a * (B + phi α β b) + b * (B + phi α β a)) ≤
          (a + b) * (1 + (a + b)⁻¹ + B + (a * phi α β b + b * phi α β a) * (a + b)⁻¹) := by
        apply le_of_eq
        field_simp
        ring
      exact_mod_cast hfin
  · rw [stp_inr μ hW (fun _ => rfl)]
    simp [cost, gg, nn, WW]


/-! ### The value of the potential at two active blocks -/

section value

variable (μ : Measure ℝ≥0) [IsFiniteMeasure μ]

/-- `u(l)`: the potential at one active block and one dormant block with rate `l`. -/
noncomputable def uu (l : ℝ≥0) : ℝ≥0∞ := pot μ (gg μ) (Sum.inl (l, 0))

/-- `A`: the potential at two active blocks. -/
noncomputable def AA : ℝ≥0∞ := pot μ (gg μ) (Sum.inl (0, 0))

/-- The kernel `1 / (l + m)`. -/
noncomputable def kk (l m : ℝ≥0) : ℝ≥0∞ := (((l + m)⁻¹ : ℝ≥0) : ℝ≥0∞)

lemma measurable_uu : Measurable (uu μ) := by
  have := measurable_pot μ (measurable_gg μ)
  exact this.comp (measurable_inl.comp (measurable_id.prodMk measurable_const))

lemma measurable_kk : Measurable fun p : ℝ≥0 × ℝ≥0 => kk p.1 p.2 := by unfold kk; fun_prop

lemma measurable_kk_left (l : ℝ≥0) : Measurable (kk l) := measurable_kk.comp measurable_prodMk_left

lemma kk_symm (l m : ℝ≥0) : kk l m = kk m l := by unfold kk; rw [add_comm]

lemma eq_A : (μ Set.univ + μ Set.univ + 1) * AA μ = 1 + 2 * ∫⁻ l, uu μ l ∂μ := by
  have h := pot_eqn μ 0 0
  rw [totalRate_inl] at h
  simp only [fl, and_self, ite_true] at h
  have h2 : ∀ l, pot μ (gg μ) (Sum.inl (0, l)) = uu μ l := fun l => sym_pot μ 0 l
  simp only [h2] at h
  rw [two_mul]
  exact h

lemma eq_two {l m : ℝ≥0} (hl : 0 < l) (hm : 0 < m) :
    pot μ (gg μ) (Sum.inl (l, m)) = kk l m + l * (kk l m * uu μ m) + m * kk l m * uu μ l := by
  have h := pot_eqn μ l m
  rw [totalRate_inl] at h
  simp only [fl, hl.ne', hm.ne', false_and, ite_false, add_zero] at h
  rw [sym_pot μ 0 m] at h
  have hk : kk l m * ((l : ℝ≥0∞) + m) = 1 := by
    unfold kk
    have : (l + m)⁻¹ * (l + m) = 1 := inv_mul_cancel₀ (by positivity)
    exact_mod_cast this
  calc _ = kk l m * ((l : ℝ≥0∞) + m) * pot μ (gg μ) (Sum.inl (l, m)) := by rw [hk, one_mul]
    _ = kk l m * (1 + (l * uu μ m + m * uu μ l)) := by rw [mul_assoc, h]; rfl
    _ = _ := by ring

lemma kk_le_left {l : ℝ≥0} (hl : 0 < l) (m : ℝ≥0) : kk l m ≤ ((l⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  unfold kk
  refine ENNReal.coe_le_coe.2 ?_
  gcongr
  exact le_add_of_nonneg_right zero_le

lemma hh_ne_top {l : ℝ≥0} (hl : 0 < l) : ∫⁻ m, kk l m ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun m => kk_le_left hl m)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)

/-- Equation (2.15) of the paper, for the potential. -/
lemma eq_u (h0 : μ {0} = 0) {l : ℝ≥0} (hl : 0 < l) (hu : uu μ l ≠ ∞) :
    uu μ l + uu μ l * ∫⁻ m, kk l m ∂μ =
      ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ m, kk l m ∂μ
        + ∫⁻ m, kk l m * uu μ m ∂μ := by
  have hum := measurable_uu μ
  have hkm := measurable_kk_left l
  have h := pot_eqn μ l 0
  rw [totalRate_inl] at h
  simp only [fl, hl.ne', false_and, ite_false, ite_true, add_zero] at h
  change ((l : ℝ≥0∞) + μ Set.univ) * uu μ l = 1 + (l * AA μ + _) at h
  set J : ℝ≥0∞ := ∫⁻ m : ℝ≥0, m * kk l m * uu μ l ∂μ with hJ
  have e1 : ∫⁻ m, pot μ (gg μ) (Sum.inl (l, m)) ∂μ
      = ∫⁻ m, kk l m ∂μ + l * ∫⁻ m, kk l m * uu μ m ∂μ + J := by
    rw [lintegral_congr_ae ((ae_pos h0).mono fun m hm => eq_two μ hl hm),
      lintegral_add_left (by fun_prop), lintegral_add_left hkm, lintegral_const_mul _ (by fun_prop)]
  have e2 : μ Set.univ * uu μ l = l * (uu μ l * ∫⁻ m, kk l m ∂μ) + J := by
    have : μ Set.univ * uu μ l = ∫⁻ _ : ℝ≥0, uu μ l ∂μ := by rw [lintegral_const, mul_comm]
    rw [this, hJ, ← lintegral_const_mul _ hkm, ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun m => ?_
    have hk : ((l : ℝ≥0∞) + m) * kk l m = 1 := by
      unfold kk
      have : (l + m) * (l + m)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      exact_mod_cast this
    calc uu μ l = ((l : ℝ≥0∞) + m) * kk l m * uu μ l := by rw [hk, one_mul]
      _ = _ := by ring
  have hJt : J ≠ ∞ := by
    have : μ Set.univ * uu μ l ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) hu
    rw [e2] at this
    exact (ENNReal.add_ne_top.1 this).2
  rw [e1, add_mul, e2] at h
  have h' : l * uu μ l + l * (uu μ l * ∫⁻ m, kk l m ∂μ) =
      1 + l * AA μ + ∫⁻ m, kk l m ∂μ + l * ∫⁻ m, kk l m * uu μ m ∂μ := by
    refine (ENNReal.add_left_inj hJt).1 ?_
    calc _ = l * uu μ l + (l * (uu μ l * ∫⁻ m, kk l m ∂μ) + J) := by ring
      _ = _ := h
      _ = _ := by ring
  have hi : ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * l = 1 := by
    have : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
    exact_mod_cast this
  calc _ = (((l⁻¹ : ℝ≥0) : ℝ≥0∞) * l) * (uu μ l + uu μ l * ∫⁻ m, kk l m ∂μ) := by rw [hi, one_mul]
    _ = ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * (l * uu μ l + l * (uu μ l * ∫⁻ m, kk l m ∂μ)) := by ring
    _ = ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * (1 + l * AA μ + ∫⁻ m, kk l m ∂μ + l * ∫⁻ m, kk l m * uu μ m ∂μ) := by
        rw [h']
    _ = ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + (((l⁻¹ : ℝ≥0) : ℝ≥0∞) * l) * AA μ
        + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ m, kk l m ∂μ
        + (((l⁻¹ : ℝ≥0) : ℝ≥0∞) * l) * ∫⁻ m, kk l m * uu μ m ∂μ := by ring
    _ = _ := by rw [hi, one_mul, one_mul]

lemma inv_le_u (h0 : μ {0} = 0) {l : ℝ≥0} (hl : 0 < l) : ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ uu μ l := by
  by_cases hu : uu μ l = ∞
  · rw [hu]; exact le_top
  have h := eq_u μ h0 hl hu
  set H := ∫⁻ m, kk l m ∂μ
  have hH : 1 + H ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hh_ne_top μ hl⟩
  refine (ENNReal.mul_le_mul_iff_right (a := 1 + H) (by simp) hH).1 ?_
  calc (1 + H) * ((l⁻¹ : ℝ≥0) : ℝ≥0∞) = ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * H := by ring
    _ ≤ ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * H + ∫⁻ m, kk l m * uu μ m ∂μ :=
        le_trans (add_le_add le_self_add le_rfl) le_self_add
    _ = (1 + H) * uu μ l := by rw [← h]; ring

/-- Finiteness of the potentials when `∫ (1 / l) μ(dl) < ∞`. -/
lemma finite_all (h0 : μ {0} = 0) (hK : ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞) :
    AA μ ≠ ∞ ∧ (∀ l, 0 < l → uu μ l ≠ ∞) ∧ ∫⁻ l, uu μ l ∂μ ≠ ∞ ∧
      ∀ l m : ℝ≥0, 0 < l → 0 < m → pot μ nn (Sum.inl (l, m)) ≠ ∞ := by
  obtain ⟨α, β, B, hs⟩ := exists_super μ h0 hK
  have hcm : Measurable (cost μ) := (measurable_gg μ).add measurable_nn
  have hle : ∀ x, pot μ (gg μ) x ≤ WW α β B x := fun x =>
    (pot_mono μ hcm (fun y => le_self_add) (measurable_gg μ) x).trans (pot_le μ hcm hs x)
  have hub : ∀ l : ℝ≥0, 0 < l → uu μ l ≤ ((B + α : ℝ≥0) : ℝ≥0∞) + β * ((l⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro l hl
    refine (hle _).trans (le_of_eq ?_)
    simp only [WW, hl.ne', ite_false, ite_true, phi]
    push_cast
    ring
  refine ⟨?_, fun l hl => ?_, ?_, fun l m hl hm => ?_⟩
  · refine ne_top_of_le_ne_top ?_ (hle _)
    simp [WW]
  · refine ne_top_of_le_ne_top ?_ (hub l hl)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae ((ae_pos h0).mono fun l hl => hub l hl))
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.coe_ne_top hK⟩
  · refine ne_top_of_le_ne_top ?_ ((pot_mono μ hcm (fun y => le_add_self) measurable_nn _).trans
      (pot_le μ hcm hs _))
    simp only [WW, hl.ne', hm.ne', ite_false]
    exact ENNReal.coe_ne_top

omit [IsFiniteMeasure μ] in
lemma hh_le (h0 : μ {0} = 0) (l : ℝ≥0) :
    ∫⁻ m, kk l m ∂μ ≤ ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ := by
  refine lintegral_mono_ae ((ae_pos h0).mono fun m hm => ?_)
  rw [kk_symm]
  exact kk_le_left hm l

/-- One step of the minimum principle. -/
lemma u_step (h0 : μ {0} = 0) {i : ℝ≥0∞} (hi : ∀ l, 0 < l → i ≤ uu μ l) {l : ℝ≥0} (hl : 0 < l)
    (hu : uu μ l ≠ ∞) :
    ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * (1 + ∫⁻ m, kk l m ∂μ) + AA μ + i * ∫⁻ m, kk l m ∂μ ≤
      uu μ l * (1 + ∫⁻ m, kk l m ∂μ) := by
  have h := eq_u μ h0 hl hu
  have h2 : i * ∫⁻ m, kk l m ∂μ ≤ ∫⁻ m, kk l m * uu μ m ∂μ := by
    rw [← lintegral_const_mul _ (measurable_kk_left l)]
    refine lintegral_mono_ae ((ae_pos h0).mono fun m hm => ?_)
    rw [mul_comm]
    exact mul_le_mul' le_rfl (hi m hm)
  calc _ ≤ ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * (1 + ∫⁻ m, kk l m ∂μ) + AA μ + ∫⁻ m, kk l m * uu μ m ∂μ :=
        add_le_add le_rfl h2
    _ = _ := by rw [mul_add, mul_add, mul_one, mul_one, h]; ring

/-- The minimum principle: it takes at least as long from one active and one dormant block as from
two active blocks. -/
lemma A_le_u (h0 : μ {0} = 0) (hK : ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞) {l : ℝ≥0}
    (hl : 0 < l) : AA μ ≤ uu μ l := by
  obtain ⟨hA, hu, -, -⟩ := finite_all μ h0 hK
  set K := ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ
  set i : ℝ≥0∞ := ⨅ (l : ℝ≥0) (_ : 0 < l), uu μ l with hidef
  have hi : ∀ l, 0 < l → i ≤ uu μ l := fun l hl => iInf₂_le l hl
  refine le_trans ?_ (hi l hl)
  by_contra hcon
  push Not at hcon
  have hit : i ≠ ∞ := hcon.ne_top
  have hK1 : 0 < 1 + K.toReal := by positivity
  have hAi : i.toReal < (AA μ).toReal := (ENNReal.toReal_lt_toReal hit hA).2 hcon
  -- every value is at least `i + (A - i) / (1 + K)`
  have key : ∀ m, 0 < m →
      ENNReal.ofReal (i.toReal + ((AA μ).toReal - i.toReal) / (1 + K.toReal)) ≤ uu μ m := by
    intro m hm
    have hh := hh_ne_top μ hm
    have hhK := hh_le μ h0 m
    have hs : AA μ + i * ∫⁻ x, kk m x ∂μ ≤ uu μ m * (1 + ∫⁻ x, kk m x ∂μ) :=
      le_trans (add_le_add le_add_self le_rfl) (u_step μ h0 hi hm (hu m hm))
    set H := ∫⁻ x, kk m x ∂μ
    have hs' := (ENNReal.toReal_le_toReal
      (ENNReal.add_ne_top.2 ⟨hA, ENNReal.mul_ne_top hit hh⟩)
      (ENNReal.mul_ne_top (hu m hm) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hh⟩))).2 hs
    rw [ENNReal.toReal_add hA (ENNReal.mul_ne_top hit hh), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add ENNReal.one_ne_top hh, ENNReal.toReal_one] at hs'
    have hHK : H.toReal ≤ K.toReal := (ENNReal.toReal_le_toReal hh hK).2 hhK
    have hH0 : 0 ≤ H.toReal := ENNReal.toReal_nonneg
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have h3 : ((AA μ).toReal - i.toReal) / (1 + K.toReal) ≤
        ((AA μ).toReal - i.toReal) / (1 + H.toReal) := by
      apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have h4 : ((AA μ).toReal - i.toReal) / (1 + H.toReal) ≤ (uu μ m).toReal - i.toReal := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have h5 := le_iInf₂ key
  rw [← hidef] at h5
  have h6 := (ENNReal.ofReal_le_iff_le_toReal hit).1 h5
  have : 0 < ((AA μ).toReal - i.toReal) / (1 + K.toReal) := div_pos (by linarith) hK1
  linarith

lemma A_add_inv_le_u (h0 : μ {0} = 0) (hK : ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞) {l : ℝ≥0}
    (hl : 0 < l) : AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ uu μ l := by
  obtain ⟨hA, hu, -, -⟩ := finite_all μ h0 hK
  have h := u_step μ h0 (fun m hm => A_le_u μ h0 hK hm) hl (hu l hl)
  have hH : 1 + ∫⁻ m, kk l m ∂μ ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hh_ne_top μ hl⟩
  refine (ENNReal.mul_le_mul_iff_left (c := 1 + ∫⁻ m, kk l m ∂μ) (by simp) hH).1 ?_
  refine le_trans (le_of_eq ?_) h
  ring

/-- The strict inequality on which the counterexample rests. -/
lemma A_add_inv_lt_u (h0 : μ {0} = 0) (hK : ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞)
    (hμ : μ ≠ 0) {l : ℝ≥0} (hl : 0 < l) : AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) < uu μ l := by
  refine lt_of_le_of_ne (A_add_inv_le_u μ h0 hK hl) fun heq => ?_
  obtain ⟨hA, hu, hU, -⟩ := finite_all μ h0 hK
  have h := eq_u μ h0 hl (hu l hl)
  have hh := hh_ne_top μ hl
  have hpos : 0 < ∫⁻ m : ℝ≥0, kk l m * ((m⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ := by
    rw [lintegral_pos_iff_support (by unfold kk; fun_prop)]
    have : (0 : ℝ≥0∞) < μ (Set.Ioi 0) := by
      have h1 : μ (Set.Ioi 0) = μ Set.univ := by
        refine measure_congr ?_
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [ae_pos h0] with x hx
        simpa using hx
      rw [h1]
      exact pos_iff_ne_zero.2 (by simpa using hμ)
    refine this.trans_le (measure_mono fun m hm => ?_)
    have hm' : (0 : ℝ≥0) < m := hm
    have : 0 < (l + m)⁻¹ * m⁻¹ := by positivity
    have h2 : ((((l + m)⁻¹ * m⁻¹ : ℝ≥0)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast this.ne'
    simpa [Function.mem_support, kk] using h2
  have hge : (AA μ) * ∫⁻ m, kk l m ∂μ + ∫⁻ m : ℝ≥0, kk l m * ((m⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≤
      ∫⁻ m, kk l m * uu μ m ∂μ := by
    rw [← lintegral_const_mul _ (measurable_kk_left l), ← lintegral_add_left (by unfold kk; fun_prop)]
    refine lintegral_mono_ae ((ae_pos h0).mono fun m hm => ?_)
    calc _ = kk l m * (AA μ + ((m⁻¹ : ℝ≥0) : ℝ≥0∞)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (A_add_inv_le_u μ h0 hK hm)
  set H := ∫⁻ m, kk l m ∂μ
  set P := ∫⁻ m : ℝ≥0, kk l m * ((m⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ
  rw [← heq] at h
  have hfin : ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * H + AA μ * H ≠ ∞ := by
    simp [ENNReal.mul_eq_top, hA, hh]
  have h7 : ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * H + AA μ * H + P ≤
      ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * H + AA μ * H + 0 := by
    calc _ = ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * H + (AA μ * H + P) := by ring
      _ ≤ ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * H
            + ∫⁻ m, kk l m * uu μ m ∂μ := add_le_add le_rfl hge
      _ = _ := by rw [← h]; ring
  exact absurd ((ENNReal.add_le_add_iff_left hfin).1 h7) (not_le.2 hpos)

/-- An upper bound for `u` which tends to `A` at infinity. -/
lemma u_le (h0 : μ {0} = 0) {l : ℝ≥0} (hl : 0 < l) (hl1 : 1 ≤ l) (hu : uu μ l ≠ ∞) :
    uu μ l ≤ AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * (1 + μ Set.univ + ∫⁻ m, uu μ m ∂μ) := by
  have h := eq_u μ h0 hl hu
  have h1 : ∫⁻ m, kk l m ∂μ ≤ μ Set.univ := by
    refine (lintegral_mono fun m => (kk_le_left hl m).trans ?_).trans (le_of_eq lintegral_one)
    have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
    exact_mod_cast this
  have h2 : ∫⁻ m, kk l m * uu μ m ∂μ ≤ ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ m, uu μ m ∂μ := by
    rw [← lintegral_const_mul _ (measurable_uu μ)]
    exact lintegral_mono fun m => mul_le_mul' (kk_le_left hl m) le_rfl
  calc _ ≤ uu μ l + uu μ l * ∫⁻ m, kk l m ∂μ := le_self_add
    _ = _ := h
    _ ≤ ((l⁻¹ : ℝ≥0) : ℝ≥0∞) + AA μ + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * μ Set.univ
        + ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ m, uu μ m ∂μ := by gcongr
    _ = _ := by ring

end value

/-- **Main result.** For every nonzero finite measure `μ` on `(0, ∞)` with `∫ (1 / l) μ(dl) < ∞` and
every `l' > 0`, the function `l ↦ E[T_MRCA(0, δ_l + δ_l')]` is finite and there are
`0 < l₀ < l₁ < l₂` such that its value at `l₁` is smaller than its values at `l₀` and at `l₂`. -/
theorem dips (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (h0 : μ {0} = 0) (hμ : μ ≠ 0)
    (hK : ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞) (l' : ℝ≥0) (hl' : 0 < l') :
    (∀ l, 0 < l → expectedTMRCA μ l l' ≠ ∞) ∧
    ∃ l₀ l₁ l₂ : ℝ≥0, 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < l₂ ∧
      expectedTMRCA μ l₁ l' < expectedTMRCA μ l₀ l' ∧
      expectedTMRCA μ l₁ l' < expectedTMRCA μ l₂ l' := by
  obtain ⟨hA, hu, hU, hn⟩ := finite_all μ h0 hK
  have hc := measure_ne_top μ Set.univ
  -- the values as real numbers
  have hE : ∀ l, 0 < l → expectedTMRCA μ l l' ≠ ∞ ∧ (expectedTMRCA μ l l').toReal =
      (1 + l * (uu μ l').toReal + l' * (uu μ l).toReal) / (l + l') := by
    intro l hl
    have e : expectedTMRCA μ l l' = kk l l' + l * (kk l l' * uu μ l') + l' * kk l l' * uu μ l := by
      rw [expected_eq μ l l' (hn l l' hl hl'), eq_two μ hl hl']
    have hk : kk l l' ≠ ∞ := ENNReal.coe_ne_top
    have t1 : (l : ℝ≥0∞) * (kk l l' * uu μ l') ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hk (hu l' hl'))
    have t2 : (l' : ℝ≥0∞) * kk l l' * uu μ l ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hk) (hu l hl)
    refine ⟨?_, ?_⟩
    · rw [e]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hk, t1⟩, t2⟩
    · rw [e, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hk, t1⟩) t2, ENNReal.toReal_add hk t1]
      simp only [ENNReal.toReal_mul, kk, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_add]
      field_simp
  refine ⟨fun l hl => (hE l hl).1, ?_⟩
  have hlt : ∀ l m, 0 < l → 0 < m → (expectedTMRCA μ l l').toReal < (expectedTMRCA μ m l').toReal →
      expectedTMRCA μ l l' < expectedTMRCA μ m l' := fun l m hl hm h =>
    (ENNReal.toReal_lt_toReal (hE l hl).1 (hE m hm).1).1 h
  have hp : (0 : ℝ) < l' := by exact_mod_cast hl'
  -- the strict inequality `A + 1 / l' < u(l')`
  have hs : (AA μ).toReal + (l' : ℝ)⁻¹ < (uu μ l').toReal := by
    have h := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA, ENNReal.coe_ne_top⟩)
      (hu l' hl')).2 (A_add_inv_lt_u μ h0 hK hμ hl')
    rwa [ENNReal.toReal_add hA ENNReal.coe_ne_top, ENNReal.coe_toReal, NNReal.coe_inv] at h
  set U := (uu μ l').toReal
  set a := (AA μ).toReal
  set C : ℝ := (1 + μ Set.univ + ∫⁻ m, uu μ m ∂μ).toReal with hC
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hCt : 1 + μ Set.univ + ∫⁻ m, uu μ m ∂μ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hc⟩, hU⟩
  have hup : ∀ l : ℝ≥0, 1 ≤ l → (uu μ l).toReal ≤ a + (l : ℝ)⁻¹ * C := by
    intro l hl1
    have hl : 0 < l := lt_of_lt_of_le one_pos hl1
    have hr : ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * (1 + μ Set.univ + ∫⁻ m, uu μ m ∂μ) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hCt
    have h := (ENNReal.toReal_le_toReal (hu l hl) (ENNReal.add_ne_top.2 ⟨hA, hr⟩)).2
      (u_le μ h0 hl hl1 (hu l hl))
    rwa [ENNReal.toReal_add hA hr, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv] at h
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  -- the point `l₁`
  obtain ⟨l₁, h1, hv1⟩ : ∃ l₁ : ℝ≥0, 1 ≤ l₁ ∧ (expectedTMRCA μ l₁ l').toReal < U := by
    set ε := U - a - (l' : ℝ)⁻¹ with hε
    have hε0 : 0 < ε := by linarith
    have hq : 0 ≤ C / ε := by positivity
    set l₁ : ℝ≥0 := ⟨1 + C / ε, by positivity⟩ with hl₁
    have hval : (l₁ : ℝ) = 1 + C / ε := rfl
    have hl1 : 1 ≤ l₁ := by rw [← NNReal.coe_le_coe, hval]; simpa using hq
    refine ⟨l₁, hl1, ?_⟩
    have hpos : (0 : ℝ) < l₁ := by rw [hval]; positivity
    rw [(hE l₁ (lt_of_lt_of_le one_pos hl1)).2, div_lt_iff₀ (by positivity)]
    have h2 : (l₁ : ℝ)⁻¹ * C < ε := by
      rw [inv_mul_lt_iff₀ hpos, hval, add_mul, div_mul_cancel₀ _ hε0.ne']
      linarith
    have h3 : (uu μ l₁).toReal < U - (l' : ℝ)⁻¹ := by linarith [hup l₁ hl1]
    have h4 : l' * (uu μ l₁).toReal < l' * (U - (l' : ℝ)⁻¹) := mul_lt_mul_of_pos_left h3 hp
    have h5 : (l' : ℝ) * (U - (l' : ℝ)⁻¹) = l' * U - 1 := by
      rw [mul_sub, mul_inv_cancel₀ hp.ne']
    linarith
  have hl1 : 0 < l₁ := lt_of_lt_of_le one_pos h1
  set V := (expectedTMRCA μ l₁ l').toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hr1 : (0 : ℝ) < l₁ := by exact_mod_cast hl1
  -- the point `l₂`
  obtain ⟨l₂, h2, hv2⟩ : ∃ l₂ : ℝ≥0, l₁ < l₂ ∧ V < (expectedTMRCA μ l₂ l').toReal := by
    have hUV : 0 < U - V := by linarith
    set l₂ : ℝ≥0 := ⟨l₁ + 1 + V * l' / (U - V), by positivity⟩ with hl₂
    have hval : (l₂ : ℝ) = l₁ + 1 + V * l' / (U - V) := rfl
    have hq : 0 ≤ V * l' / (U - V) := by positivity
    have h12 : l₁ < l₂ := by rw [← NNReal.coe_lt_coe, hval]; linarith
    refine ⟨l₂, h12, ?_⟩
    rw [(hE l₂ (hl1.trans h12)).2, lt_div_iff₀ (by positivity)]
    have h3 : (l₂ : ℝ) * (U - V) = (l₁ + 1) * (U - V) + V * l' := by
      rw [hval, add_mul, div_mul_cancel₀ _ hUV.ne']
    have h4 : 0 < ((l₁ : ℝ) + 1) * (U - V) := by positivity
    have h5 : 0 ≤ (l' : ℝ) * (uu μ l₂).toReal := by positivity
    nlinarith
  -- the point `l₀`
  obtain ⟨l₀, h00, h01, hv0⟩ : ∃ l₀ : ℝ≥0, 0 < l₀ ∧ l₀ < l₁ ∧
      V < (expectedTMRCA μ l₀ l').toReal := by
    set l₀ : ℝ≥0 := ⟨min (l₁ / 2) (min l' (1 / (2 * (V + 1)))), by positivity⟩ with hl₀
    have hval : (l₀ : ℝ) = min ((l₁ : ℝ) / 2) (min (l' : ℝ) (1 / (2 * (V + 1)))) := rfl
    have hp0 : (0 : ℝ) < l₀ := by rw [hval]; positivity
    have hp0' : 0 < l₀ := by exact_mod_cast hp0
    have a1 : (l₀ : ℝ) ≤ l₁ / 2 := by rw [hval]; exact min_le_left _ _
    have a2 : (l₀ : ℝ) ≤ l' := by rw [hval]; exact (min_le_right _ _).trans (min_le_left _ _)
    have a3 : (l₀ : ℝ) ≤ 1 / (2 * (V + 1)) := by
      rw [hval]; exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨l₀, hp0', by rw [← NNReal.coe_lt_coe]; linarith, ?_⟩
    rw [(hE l₀ hp0').2, lt_div_iff₀ (by positivity)]
    have h6 : (l₀ : ℝ)⁻¹ ≤ (uu μ l₀).toReal := by
      have h := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (hu l₀ hp0')).2 (inv_le_u μ h0 hp0')
      rwa [ENNReal.coe_toReal, NNReal.coe_inv] at h
    have h7 : 2 * (V + 1) ≤ (l₀ : ℝ)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hp0]
      simpa using a3
    have h8 : (l' : ℝ) * (2 * (V + 1)) ≤ l' * (uu μ l₀).toReal :=
      mul_le_mul_of_nonneg_left (h7.trans h6) hp.le
    have h9 : V * (l₀ + l') ≤ V * (l' + l') := mul_le_mul_of_nonneg_left (by linarith) hV0
    have h10 : 0 ≤ (l₀ : ℝ) * U := by positivity
    nlinarith
  exact ⟨l₀, l₁, l₂, h00, h01, h2, hlt _ _ hl1 h00 hv0, hlt _ _ hl1 (hl1.trans h2) hv2⟩

/-- For every nonzero finite `μ` on `(0, ∞)` with `∫ (1 / l) μ(dl) < ∞` and every `l' > 0`,
monotonicity in `l` fails in both directions. -/
theorem not_monotone (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (h0 : μ {0} = 0) (hμ : μ ≠ 0)
    (hK : ∫⁻ l : ℝ≥0, ((l⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞) (l' : ℝ≥0) (hl' : 0 < l') :
    ¬ (AntitoneOn (fun l => expectedTMRCA μ l l') (Set.Ioi 0) ∨
      MonotoneOn (fun l => expectedTMRCA μ l l') (Set.Ioi 0)) := by
  obtain ⟨-, l₀, l₁, l₂, h00, h01, h12, hv0, hv2⟩ := dips μ h0 hμ hK l' hl'
  have h1 : 0 < l₁ := h00.trans h01
  rintro (h | h)
  · exact absurd (h (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans h12)) h12.le) (not_le.2 hv2)
  · exact absurd (h (Set.mem_Ioi.2 h00) (Set.mem_Ioi.2 h1) h01.le) (not_le.2 hv0)

/-- The statement of Remark 2.11, item 2, is false, for example for `μ = δ_1` and `l' = 1`. -/
theorem solution : ¬ Statement := by
  intro h
  refine not_monotone (Measure.dirac 1) (by simp) (NeZero.ne _) (by simp) 1 one_pos ?_
  exact h (Measure.dirac 1) (by simp) 1 one_pos

end Swarm
