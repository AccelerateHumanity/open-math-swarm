import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

namespace Swarm

/-- Marks of the arrows entering a site: `(left arrow open, right arrow open)`. -/
abbrev Mk := Bool × Bool

/-- The set of sites reached at level `n` from the set `S` at level `0`. -/
def prc (S : Set ℤ) : ℕ → (ℕ × ℤ → Mk) → Set ℤ
  | 0, _ => S
  | n + 1, w => {x | ((w (n, x)).1 = true ∧ x - 1 ∈ prc S n w) ∨
      ((w (n, x)).2 = true ∧ x ∈ prc S n w)}

lemma prc_succ (S : Set ℤ) (n : ℕ) (w : ℕ × ℤ → Mk) (x : ℤ) :
    x ∈ prc S (n + 1) w ↔ ((w (n, x)).1 = true ∧ x - 1 ∈ prc S n w) ∨
      ((w (n, x)).2 = true ∧ x ∈ prc S n w) := Iff.rfl

/-- Space-time shift. -/
def shf (m : ℕ) (k : ℤ) (w : ℕ × ℤ → Mk) : ℕ × ℤ → Mk := fun i => w (m + i.1, k + i.2)

/-- Reflection. -/
def rfx (w : ℕ × ℤ → Mk) : ℕ × ℤ → Mk := fun i => (w (i.1, i.1 + 1 - i.2)).swap

lemma prc_mono {S S' : Set ℤ} (h : S ⊆ S') (n : ℕ) (w : ℕ × ℤ → Mk) :
    prc S n w ⊆ prc S' n w := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x hx
    rw [prc_succ] at hx ⊢
    exact hx.imp (fun h => ⟨h.1, ih h.2⟩) (fun h => ⟨h.1, ih h.2⟩)

lemma prc_shift (S : Set ℤ) (m : ℕ) (k : ℤ) (n : ℕ) (w : ℕ × ℤ → Mk) (x : ℤ) :
    x ∈ prc S (m + n) w ↔ x - k ∈ prc {y | y + k ∈ prc S m w} n (shf m k w) := by
  induction n generalizing x with
  | zero => simp [prc]
  | succ n ih =>
    rw [← add_assoc, prc_succ, prc_succ, ih, ih]
    simp only [shf]
    rw [show k + (x - k) = x by ring, show x - 1 - k = x - k - 1 by ring]

lemma prc_rfx (S : Set ℤ) (n : ℕ) (w : ℕ × ℤ → Mk) (x : ℤ) :
    x ∈ prc S n (rfx w) ↔ (n : ℤ) - x ∈ prc {y | -y ∈ S} n w := by
  induction n generalizing x with
  | zero => simp [prc]
  | succ n ih =>
    rw [prc_succ, prc_succ, ih, ih]
    simp only [rfx, Prod.fst_swap, Prod.snd_swap]
    push_cast
    rw [show (n : ℤ) - (x - 1) = n + 1 - x by ring, show (n : ℤ) + 1 - x - 1 = n - x by ring]
    exact or_comm

lemma prc_le {n : ℕ} {w : ℕ × ℤ → Mk} {x : ℤ} (h : x ∈ prc (Set.Iic 0) n w) : x ≤ n := by
  induction n generalizing x with
  | zero => simpa [prc] using h
  | succ n ih =>
    rw [prc_succ] at h
    push_cast
    rcases h with h | h <;> have := ih h.2 <;> omega

lemma prc_ge {n : ℕ} {w : ℕ × ℤ → Mk} {x : ℤ} (h : x ∈ prc (Set.Ici 0) n w) : 0 ≤ x := by
  induction n generalizing x with
  | zero => simpa [prc] using h
  | succ n ih =>
    rw [prc_succ] at h
    rcases h with h | h <;> have := ih h.2 <;> omega

/-- Planarity: the process from the origin fills the full process between two of its points. -/
lemma planar_mid {n : ℕ} {w : ℕ × ℤ → Mk} : ∀ {x u v : ℤ}, x ∈ prc Set.univ n w →
    u ∈ prc {0} n w → v ∈ prc {0} n w → u ≤ x → x ≤ v → x ∈ prc {0} n w := by
  induction n with
  | zero => intro x u v _ hu hv h1 h2; simp only [prc, Set.mem_singleton_iff] at *; omega
  | succ n ih =>
    intro x u v hx hu hv h1 h2
    by_cases hxu : x = u
    · rwa [hxu]
    by_cases hxv : x = v
    · rwa [hxv]
    have hx' := hx; have hu' := hu; have hv' := hv
    rw [prc_succ] at hx' hu' hv' ⊢
    rcases hx' with hx' | hx' <;> rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    all_goals first
      | exact Or.inl ⟨hx'.1, ih hx'.2 hu'.2 hv'.2 (by omega) (by omega)⟩
      | exact Or.inr ⟨hx'.1, ih hx'.2 hu'.2 hv'.2 (by omega) (by omega)⟩

lemma planar_right {n : ℕ} {w : ℕ × ℤ → Mk} : ∀ {x u : ℤ}, x ∈ prc (Set.Iic 0) n w →
    u ∈ prc {0} n w → u ≤ x → x ∈ prc {0} n w := by
  induction n with
  | zero =>
    intro x u hx hu h1; simp only [prc, Set.mem_singleton_iff, Set.mem_Iic] at *; omega
  | succ n ih =>
    intro x u hx hu h1
    by_cases hxu : x = u
    · rwa [hxu]
    have hx' := hx; have hu' := hu
    rw [prc_succ] at hx' hu' ⊢
    rcases hx' with hx' | hx' <;> rcases hu' with hu' | hu'
    all_goals first
      | exact Or.inl ⟨hx'.1, ih hx'.2 hu'.2 (by omega)⟩
      | exact Or.inr ⟨hx'.1, ih hx'.2 hu'.2 (by omega)⟩

lemma planar_left {n : ℕ} {w : ℕ × ℤ → Mk} : ∀ {x u : ℤ}, x ∈ prc (Set.Ici 0) n w →
    u ∈ prc {0} n w → x ≤ u → x ∈ prc {0} n w := by
  induction n with
  | zero =>
    intro x u hx hu h1; simp only [prc, Set.mem_singleton_iff, Set.mem_Ici] at *; omega
  | succ n ih =>
    intro x u hx hu h1
    by_cases hxu : x = u
    · rwa [hxu]
    have hx' := hx; have hu' := hu
    rw [prc_succ] at hx' hu' ⊢
    rcases hx' with hx' | hx' <;> rcases hu' with hu' | hu'
    all_goals first
      | exact Or.inl ⟨hx'.1, ih hx'.2 hu'.2 (by omega)⟩
      | exact Or.inr ⟨hx'.1, ih hx'.2 hu'.2 (by omega)⟩

/-- Right edge of the process started from the left half-line, truncated below at `0`. -/
noncomputable def edg (n : ℕ) (w : ℕ × ℤ → Mk) : ℕ :=
  @Nat.findGreatest (fun x : ℕ => (x : ℤ) ∈ prc (Set.Iic 0) n w) (Classical.decPred _) n

lemma edg_le (n : ℕ) (w : ℕ × ℤ → Mk) : edg n w ≤ n := by
  classical
  exact Nat.findGreatest_le n

lemma le_edg {n : ℕ} {w : ℕ × ℤ → Mk} {x : ℤ} (h : x ∈ prc (Set.Iic 0) n w) :
    x ≤ edg n w := by
  classical
  rcases le_or_gt x 0 with h0 | h0
  · omega
  · have h1 := prc_le h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
    have : m ≤ edg n w := by
      unfold edg
      exact Nat.le_findGreatest (by exact_mod_cast h1) h
    exact_mod_cast this

lemma edg_mem {n : ℕ} {w : ℕ × ℤ → Mk} {x : ℤ} (h : x ∈ prc (Set.Iic 0) n w) (h0 : 0 ≤ x) :
    (edg n w : ℤ) ∈ prc (Set.Iic 0) n w := by
  classical
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have h1 := prc_le h
  exact Nat.findGreatest_spec (P := fun x : ℕ => (x : ℤ) ∈ prc (Set.Iic 0) n w)
    (by exact_mod_cast h1) h

lemma edg_subadd (m n : ℕ) (w : ℕ × ℤ → Mk) :
    edg (m + n) w ≤ edg m w + edg n (shf m (edg m w) w) := by
  classical
  rcases Nat.eq_zero_or_pos (edg (m + n) w) with h | h
  · omega
  · have h1 : ((edg (m + n) w : ℕ) : ℤ) ∈ prc (Set.Iic 0) (m + n) w :=
      Nat.findGreatest_of_ne_zero (P := fun x : ℕ => (x : ℤ) ∈ prc (Set.Iic 0) (m + n) w)
        rfl h.ne'
    rw [prc_shift _ m (edg m w)] at h1
    have h2 := le_edg (prc_mono (S' := Set.Iic 0) (by
      intro y hy
      have := le_edg hy
      simp only [Set.mem_Iic]; omega) _ _ h1)
    omega

/-- Measurability: the `σ`-algebra of the marks with index in `S`. -/
@[reducible] def sg (S : Set (ℕ × ℤ)) : MeasurableSpace (ℕ × ℤ → Mk) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun u => u i) inferInstance

lemma sg_eval {S : Set (ℕ × ℤ)} {i : ℕ × ℤ} (hi : i ∈ S) :
    Measurable[sg S] (fun u : ℕ × ℤ → Mk => u i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

lemma sg_le (S : Set (ℕ × ℤ)) : sg S ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

lemma sg_mono {S T : Set (ℕ × ℤ)} (h : S ⊆ T) : sg S ≤ sg T := biSup_mono fun _ hi => h hi

lemma prc_meas (S : Set ℤ) (n : ℕ) : ∀ x : ℤ,
    MeasurableSet[sg {i | i.1 < n ∧ x - n < i.2 ∧ i.2 ≤ x}] {w | x ∈ prc S n w} := by
  induction n with
  | zero => intro x; exact @MeasurableSet.const _ (sg _) (x ∈ S)
  | succ n ih =>
    intro x
    have a1 := (sg_mono (T := {i : ℕ × ℤ | i.1 < n + 1 ∧ x - (n + 1 : ℕ) < i.2 ∧ i.2 ≤ x}) (by
      rintro i ⟨h1, h2, h3⟩; refine ⟨by omega, by push_cast; omega, by omega⟩)) _ (ih (x - 1))
    have a2 := (sg_mono (T := {i : ℕ × ℤ | i.1 < n + 1 ∧ x - (n + 1 : ℕ) < i.2 ∧ i.2 ≤ x}) (by
      rintro i ⟨h1, h2, h3⟩; refine ⟨by omega, by push_cast; omega, by omega⟩)) _ (ih x)
    have a3 := sg_eval (S := {i : ℕ × ℤ | i.1 < n + 1 ∧ x - (n + 1 : ℕ) < i.2 ∧ i.2 ≤ x})
      (i := (n, x)) ⟨by simp, by push_cast; omega, le_rfl⟩
    have a4 := a3 (t := {p | p.1 = true}) (Set.toFinite _).measurableSet
    have a5 := a3 (t := {p | p.2 = true}) (Set.toFinite _).measurableSet
    exact (a4.inter a1).union (a5.inter a2)

lemma edg_meas (n : ℕ) : Measurable[sg {i | i.1 < n}] (edg n) := by
  classical
  unfold edg
  refine @measurable_findGreatest _ (sg {i | i.1 < n}) _ (fun _ => Classical.decPred _) _ fun k _ => ?_
  exact sg_mono (by rintro i ⟨h, _⟩; exact h) _ (prc_meas _ n k)

/-- The law of the marks. -/
noncomputable abbrev PP (μ : Measure Mk) : Measure (ℕ × ℤ → Mk) := Measure.infinitePi fun _ => μ

lemma mp_gen (μ : Measure Mk) [IsProbabilityMeasure μ] (g : ℕ × ℤ → ℕ × ℤ)
    (hg : Function.Injective g) (h : Mk → Mk) :
    MeasurePreserving (fun (w : ℕ × ℤ → Mk) i => h (w (g i))) (PP μ) (PP (μ.map h)) := by
  have hh : Measurable h := measurable_of_countable _
  have h1 : iIndepFun (fun (i : ℕ × ℤ) (u : ℕ × ℤ → Mk) => u i) (PP μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have h2 := (h1.precomp hg).comp (fun _ => h) (fun _ => hh)
  have hm : ∀ i, Measurable (fun w : ℕ × ℤ → Mk => h (w (g i))) :=
    fun i => hh.comp (measurable_pi_apply _)
  refine ⟨Measurable.of_eval hm, ?_⟩
  have h3 := h2.map_fun_eq_infinitePi_map (fun i => hm i)
  refine h3.trans ?_
  congr 1
  funext i
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ × ℤ => μ) (g i)).map_eq
  conv_rhs => rw [← this]
  rw [Measure.map_map hh (measurable_pi_apply _)]
  rfl

lemma mp_shf (μ : Measure Mk) [IsProbabilityMeasure μ] (m : ℕ) (k : ℤ) :
    MeasurePreserving (shf m k) (PP μ) (PP μ) := by
  have := mp_gen μ (fun i => (m + i.1, k + i.2)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega) id
  rwa [Measure.map_id] at this

lemma mp_rfx (μ : Measure Mk) [IsProbabilityMeasure μ] :
    MeasurePreserving rfx (PP μ) (PP (μ.map Prod.swap)) :=
  mp_gen μ (fun i => (i.1, i.1 + 1 - i.2)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega) Prod.swap

lemma ind_sg (μ : Measure Mk) [IsProbabilityMeasure μ] {S T : Set (ℕ × ℤ)} (h : Disjoint S T) :
    Indep (sg S) (sg T) (PP μ) :=
  indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le)
    (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)) h

lemma shf_meas (m : ℕ) (k : ℤ) : Measurable[sg {i | m ≤ i.1}] (shf m k) := by
  refine @Measurable.of_eval _ _ _ (sg {i | m ≤ i.1}) _ _ fun i => ?_
  exact sg_eval (by simp)

lemma edg_meas' (n : ℕ) : Measurable (edg n) := (edg_meas n).mono (sg_le _) le_rfl

/-- Restart at the edge: the pair (edge, new displacement) has a product law. -/
lemma restart (μ : Measure Mk) [IsProbabilityMeasure μ] (m n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∫ w, f (edg m w) (edg n (shf m (edg m w) w)) ∂PP μ =
      ∫ w, ∫ w', f (edg m w) (edg n w') ∂PP μ ∂PP μ := by
  classical
  have hs : ∀ (F : ℕ → (ℕ × ℤ → Mk) → ℝ) w, F (edg m w) w =
      ∑ k ∈ Finset.range (m + 1), (if edg m w = k then (1:ℝ) else 0) * F k w := by
    intro F w
    rw [Finset.sum_eq_single (edg m w)]
    · simp
    · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]; simp
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (edg_le m w))) h
  have hbd : ∀ (g : ℕ → ℝ), ∃ C, ∀ w, ‖g (edg n w)‖ ≤ C := by
    intro g
    refine ⟨∑ k ∈ Finset.range (n + 1), ‖g k‖, fun w => ?_⟩
    exact Finset.single_le_sum (f := fun k => ‖g k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (edg_le n w)))
  have hI : ∀ k : ℕ, Measurable[sg {i | i.1 < m}] (fun w => if edg m w = k then (1:ℝ) else 0) :=
    fun k => (measurable_of_countable (fun j : ℕ => if j = k then (1:ℝ) else 0)).comp (edg_meas m)
  have hI' := fun k => (hI k).mono (sg_le _) le_rfl
  have hG : ∀ k : ℕ, Measurable[sg {i | m ≤ i.1}] (fun w => f k (edg n (shf m k w))) :=
    fun k => (measurable_of_countable (f k)).comp ((edg_meas' n).comp (shf_meas m k))
  have hG' := fun k => (hG k).mono (sg_le _) le_rfl
  have hint : ∀ k : ℕ, Integrable (fun w => (if edg m w = k then (1:ℝ) else 0)) (PP μ) := by
    intro k
    refine Integrable.of_bound (hI' k).aestronglyMeasurable 1 (Eventually.of_forall fun w => ?_)
    split_ifs <;> simp
  have hint2 : ∀ k : ℕ, Integrable (fun w => (if edg m w = k then (1:ℝ) else 0) *
      f k (edg n (shf m k w))) (PP μ) := by
    intro k
    obtain ⟨C, hC⟩ := hbd (f k)
    refine Integrable.of_bound ((hI' k).mul (hG' k)).aestronglyMeasurable C
      (Eventually.of_forall fun w => ?_)
    have := hC (shf m k w)
    split_ifs
    · simpa using this
    · simpa using (norm_nonneg _).trans this
  simp_rw [hs (fun k w => f k (edg n (shf m k w))), hs (fun k _ => ∫ w', f k (edg n w') ∂PP μ)]
  rw [integral_finsetSum _ (fun k _ => hint2 k),
    integral_finsetSum _ (fun k _ => (hint k).mul_const _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi : IndepFun (fun w => if edg m w = k then (1:ℝ) else 0)
      (fun w => f k (edg n (shf m k w))) (PP μ) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (ind_sg μ (S := {i | i.1 < m}) (T := {i | m ≤ i.1}) ?_) (hG k).comap_le) (hI k).comap_le
    rw [Set.disjoint_left]; intro i hi hi'; simp at hi hi'; omega
  have h1 := hi.integral_fun_mul_eq_mul_integral (hI' k).aestronglyMeasurable
    (hG' k).aestronglyMeasurable
  rw [h1, integral_mul_const]
  congr 1
  have h2 := (mp_shf μ m k).map_eq
  conv_rhs => rw [← h2]
  rw [integral_map (mp_shf μ m k).measurable.aemeasurable]
  exact ((measurable_of_countable (f k)).comp (edg_meas' n)).aestronglyMeasurable

lemma edg_int (μ : Measure Mk) [IsProbabilityMeasure μ] (n : ℕ) (g : ℕ → ℝ) :
    Integrable (fun w => g (edg n w)) (PP μ) := by
  refine Integrable.of_bound ((measurable_of_countable g).comp
    (edg_meas' n)).aestronglyMeasurable (∑ k ∈ Finset.range (n + 1), ‖g k‖)
    (Eventually.of_forall fun w => ?_)
  exact Finset.single_le_sum (f := fun k => ‖g k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (edg_le n w)))

end Swarm
