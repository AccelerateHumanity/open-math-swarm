import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

namespace Swarm

/-- The probability that the tree at `(j, k)` is burnt (`true`), given the status `l` of the tree at
`(j - 1, k)` and the status `d` of the tree at `(j, k - 1)`: formula (4) of the paper. -/
def burnProb (α β γ : ℝ) (l d : Bool) : ℝ :=
  match l, d with
  | false, false => 0
  | true, false => α
  | false, true => β
  | true, true => γ

/-- The probability that the tree at `(j, k)` has status `e`, given the statuses `l`, `d` of its two
neighbours `(j - 1, k)` and `(j, k - 1)`. -/
def statusProb (α β γ : ℝ) (l d e : Bool) : ℝ :=
  if e then burnProb α β γ l d else 1 - burnProb α β γ l d

/-- The σ-algebra `F_n = σ(X(j, k), j, k ≥ 0, j + k ≤ n)`: formula (3) of the paper. -/
@[reducible] def pastSigma {Ω : Type*} (X : ℤ → ℤ → Ω → Bool) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (j : ℕ) (k : ℕ) (_ : j + k ≤ n), MeasurableSpace.comap (X j k) ⊤

/-- The random field `X(j, k)` of the forest fire model with parameters `α, β, γ` on the probability
space `(Ω, P)`; `X j k ω = true` means that the tree at `(j, k)` is burnt. The field starts with
`X(0, 0) = 1`, vanishes for `j < 0` or `k < 0` (formula (2)), and the statuses
`X^{n+1}_j = X(j, n + 1 - j)`, `0 ≤ j ≤ n + 1`, are conditionally independent given `F_n`, with the
conditional laws of formula (4) (formula (6)). -/
structure IsForestFire {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α β γ : ℝ)
    (X : ℤ → ℤ → Ω → Bool) : Prop where
  measurable : ∀ j k, Measurable (X j k)
  origin : ∀ ω, X 0 0 ω = true
  boundary : ∀ j k, j < 0 ∨ k < 0 → ∀ ω, X j k ω = false
  condLaw : ∀ (n : ℕ) (e : ℕ → Bool),
    P[Set.indicator {ω | ∀ j ∈ Finset.range (n + 2), X j (n + 1 - j) ω = e j} (fun _ => (1 : ℝ))
        | pastSigma X n]
      =ᵐ[P] fun ω => ∏ j ∈ Finset.range (n + 2),
        statusProb α β γ (X ((j : ℤ) - 1) (n + 1 - j) ω) (X j (n - j) ω) (e j)

/-- `Y_n = X(0, n) + X(1, n - 1) + ... + X(n, 0)`, the number of burnt trees on the `n`-th
antidiagonal. -/
def burntCount {Ω : Type*} (X : ℤ → ℤ → Ω → Bool) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), if X j (n - j) ω = true then 1 else 0

/-- Open Question, Section 5.2 of V. G. Papanicolaou, "A Probabilistic Model for Forest Fires"
(arXiv:2510.05914): "Does `T_n` converge, at least in distribution?", where `T_n = Y_n / n` and the
parameters satisfy `0 < α, β ≤ γ ≤ 1` (formulas (5) and (9)) and `α + β > 1` (the case singled out
in the introduction). `Statement` is the affirmative answer: for every forest fire field with such
parameters there is a real random variable `T` such that `T_n → T` in distribution. -/
def Statement : Prop :=
  ∀ (α β γ : ℝ), 0 < α → 0 < β → α ≤ γ → β ≤ γ → γ ≤ 1 → 1 < α + β →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℤ → ℤ → Ω → Bool), IsForestFire P α β γ X →
      ∃ T : Ω → ℝ, TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) => (burntCount X n ω : ℝ) / n) atTop T (fun _ => P) P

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

/-! ### Second moment argument for the edge -/

lemma seq_lim {e q : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (heq : ∀ n, e n ^ 2 ≤ q n)
    (h1 : ∀ m n, e (m + n) ≤ e m + e n)
    (h2 : ∀ m n, q (m + n) ≤ q m + 2 * e m * e n + q n) :
    ∃ a, Tendsto (fun n : ℕ => e n / n) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ => q n / (n : ℝ) ^ 2) atTop (𝓝 (a ^ 2)) := by
  have hq : ∀ n, 0 ≤ q n := fun n => (sq_nonneg _).trans (heq n)
  have hes : ∀ n, e n ≤ √(q n) := fun n => Real.le_sqrt_of_sq_le (heq n)
  have s1 : Subadditive e := h1
  have s2 : Subadditive (fun n => √(q n)) := by
    intro m n
    refine Real.sqrt_le_iff.2 ⟨by positivity, (h2 m n).trans ?_⟩
    have := mul_le_mul (hes m) (hes n) (he n) (Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt (hq m), Real.sq_sqrt (hq n)]
  have b1 : BddBelow (Set.range fun n : ℕ => e n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (he n) (Nat.cast_nonneg n)⟩
  have b2 : BddBelow (Set.range fun n : ℕ => √(q n) / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)⟩
  have t1 := s1.tendsto_lim b1
  have t2 := (s2.tendsto_lim b2).pow 2
  set a := s1.lim
  set σ := s2.lim
  have t2' : Tendsto (fun n : ℕ => q n / (n : ℝ) ^ 2) atTop (𝓝 (σ ^ 2)) := by
    refine t2.congr fun n => ?_
    rw [div_pow, Real.sq_sqrt (hq n)]
  have k1 : a ^ 2 ≤ σ ^ 2 := by
    refine le_of_tendsto_of_tendsto' (t1.pow 2) t2' fun n => ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_right (heq n) (sq_nonneg _)
  have h2n : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n n) tendsto_id
  have k2 : σ ^ 2 ≤ (σ ^ 2 + a ^ 2) / 2 := by
    refine le_of_tendsto_of_tendsto (t2'.comp h2n) ((t2'.add (t1.pow 2)).div_const 2) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    push_cast
    rw [div_pow, ← add_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := h2 n n
    have h3 := heq n
    have h4 : q (n + n) ≤ 2 * (q n + e n ^ 2) := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 2 * 2)
    nlinarith
  refine ⟨a, t1, ?_⟩
  rwa [le_antisymm k1 (by linarith)]

lemma int_lin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u v : Ω → ℝ} (hu : Integrable u P) (hv : Integrable v P) (A B C : ℝ) :
    ∫ w, (A * u w + B * v w + C) ∂P = A * ∫ w, u w ∂P + B * ∫ w, v w ∂P + C := by
  have h1 : Integrable (fun w => A * u w) P := hu.const_mul A
  have h2 : Integrable (fun w => B * v w) P := hv.const_mul B
  have h3 : Integrable (fun w => A * u w + B * v w) P := h1.add h2
  rw [integral_add h3 (integrable_const _), integral_add h1 h2, integral_const_mul,
    integral_const_mul]
  simp

lemma edge_L2 (μ : Measure Mk) [IsProbabilityMeasure μ] :
    ∃ a : ℝ, 0 ≤ a ∧
      Tendsto (fun n : ℕ => ∫ w, ((edg n w : ℝ) / n - a) ^ 2 ∂PP μ) atTop (𝓝 0) := by
  set e : ℕ → ℝ := fun n => ∫ w, (edg n w : ℝ) ∂PP μ with he
  set q : ℕ → ℝ := fun n => ∫ w, (edg n w : ℝ) ^ 2 ∂PP μ with hq
  have i1 : ∀ n, Integrable (fun w => (edg n w : ℝ)) (PP μ) := fun n => edg_int μ n (fun k => k)
  have i2 : ∀ n, Integrable (fun w => (edg n w : ℝ) ^ 2) (PP μ) :=
    fun n => edg_int μ n (fun k => (k : ℝ) ^ 2)
  have key : ∀ a n, ∫ w, ((edg n w : ℝ) / n - a) ^ 2 ∂PP μ
      = q n / (n : ℝ) ^ 2 - 2 * a * (e n / n) + a ^ 2 := by
    intro a n
    have : ∀ w, ((edg n w : ℝ) / n - a) ^ 2 =
        ((n : ℝ) ^ 2)⁻¹ * (edg n w : ℝ) ^ 2 + (-(2 * a * (n : ℝ)⁻¹)) * (edg n w : ℝ) + a ^ 2 := by
      intro w; rw [div_eq_mul_inv]; ring
    simp_rw [this]
    rw [int_lin (i2 n) (i1 n)]
    simp only [he, hq]
    ring
  have hen : ∀ n, 0 ≤ e n := fun n => integral_nonneg fun w => Nat.cast_nonneg _
  have heq : ∀ n, e n ^ 2 ≤ q n := by
    intro n
    have h0 : 0 ≤ ∫ w, ((edg n w : ℝ) - e n) ^ 2 ∂PP μ := integral_nonneg fun w => sq_nonneg _
    have : ∀ w, ((edg n w : ℝ) - e n) ^ 2 =
        1 * (edg n w : ℝ) ^ 2 + (-(2 * e n)) * (edg n w : ℝ) + e n ^ 2 := by intro w; ring
    simp_rw [this] at h0
    rw [int_lin (i2 n) (i1 n)] at h0
    change 0 ≤ 1 * q n + (-(2 * e n)) * e n + e n ^ 2 at h0
    nlinarith
  have rst : ∀ (f : ℕ → ℕ → ℝ) m n, Integrable (fun w => f (edg m w) (edg n (shf m (edg m w) w)))
      (PP μ) := by
    intro f m n
    have hm : Measurable (fun w => f (edg m w) (edg n (shf m (edg m w) w))) := by
      have h1 : Measurable (fun p : ℕ × (ℕ × ℤ → Mk) => f p.1 (edg n (shf m p.1 p.2))) :=
        measurable_from_prod_countable_right fun k =>
          (measurable_of_countable (f k)).comp ((edg_meas' n).comp (mp_shf μ m k).measurable)
      exact h1.comp ((edg_meas' m).prodMk measurable_id)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1), ‖f p.1 p.2‖)
      (Eventually.of_forall fun w => ?_)
    exact Finset.single_le_sum (f := fun p : ℕ × ℕ => ‖f p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (edg_le m w)),
        Finset.mem_range.2 (Nat.lt_succ_of_le (edg_le n _))⟩ :
        (edg m w, edg n (shf m (edg m w) w)) ∈ _)
  have hsub : ∀ m n w, (edg (m + n) w : ℝ) ≤ (edg m w : ℝ) + edg n (shf m (edg m w) w) := by
    intro m n w; exact_mod_cast edg_subadd m n w
  have h1 : ∀ m n, e (m + n) ≤ e m + e n := by
    intro m n
    refine (integral_mono (i1 _) (rst (fun x y => (x : ℝ) + y) m n) (hsub m n)).trans ?_
    rw [restart μ m n (fun x y => (x : ℝ) + y)]
    have : ∀ w, ∫ w', ((edg m w : ℝ) + edg n w') ∂PP μ = edg m w + e n := by
      intro w; rw [integral_add (integrable_const _) (i1 n)]; simp [he]
    simp_rw [this]
    rw [integral_add (i1 m) (integrable_const _)]; simp [he]
  have h2 : ∀ m n, q (m + n) ≤ q m + 2 * e m * e n + q n := by
    intro m n
    refine (integral_mono (i2 _) (rst (fun x y => ((x : ℝ) + y) ^ 2) m n) (fun w => ?_)).trans ?_
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hsub m n w) 2
    rw [restart μ m n (fun x y => ((x : ℝ) + y) ^ 2)]
    have : ∀ w, ∫ w', ((edg m w : ℝ) + edg n w') ^ 2 ∂PP μ =
        (edg m w : ℝ) ^ 2 + (edg m w : ℝ) * (2 * e n) + q n := by
      intro w
      have : ∀ w', ((edg m w : ℝ) + edg n w') ^ 2 =
        1 * (edg n w' : ℝ) ^ 2 + (2 * edg m w) * (edg n w' : ℝ) + (edg m w : ℝ) ^ 2 := by
        intro w'; ring
      simp_rw [this]
      rw [int_lin (i2 n) (i1 n)]
      simp only [he, hq]; ring
    have h' : ∀ w, ∫ w', ((edg m w : ℝ) + edg n w') ^ 2 ∂PP μ =
        1 * (edg m w : ℝ) ^ 2 + (2 * e n) * (edg m w : ℝ) + q n := by
      intro w; rw [this]; ring
    simp_rw [h']
    rw [int_lin (i2 m) (i1 m)]
    simp only [he, hq]
    apply le_of_eq; ring
  obtain ⟨a, t1, t2⟩ := seq_lim hen heq h1 h2
  refine ⟨a, ge_of_tendsto' t1 fun n => div_nonneg (hen n) (Nat.cast_nonneg n), ?_⟩
  simp_rw [key]
  have := (t2.sub (t1.const_mul (2 * a))).add_const (a ^ 2)
  convert this using 2; ring

/-! ### Density -/

/-- The set of configurations for which `x` is reached at level `n` from the full line. -/
def Ful (n : ℕ) (x : ℤ) : Set (ℕ × ℤ → Mk) := {w | x ∈ prc Set.univ n w}

lemma ful_meas (n : ℕ) (x : ℤ) : MeasurableSet (Ful n x) := sg_le _ _ (prc_meas Set.univ n x)

lemma ful_shift (m n : ℕ) (x k : ℤ) : Ful (m + n) x ⊆ shf m k ⁻¹' Ful n (x - k) := by
  intro w hw
  have h : x ∈ prc Set.univ (m + n) w := hw
  rw [prc_shift _ m k] at h
  exact prc_mono (Set.subset_univ _) _ _ h

lemma ful_shift0 (n : ℕ) (x : ℤ) : Ful n x = shf 0 x ⁻¹' Ful n 0 := by
  ext w
  have h := prc_shift Set.univ 0 x n w x
  rw [Nat.zero_add] at h
  simpa [Ful, prc] using h

/-- The density of the full process at level `n`. -/
noncomputable def rho (μ : Measure Mk) (n : ℕ) : ℝ := (PP μ).real (Ful n 0)

lemma ful_prob (μ : Measure Mk) [IsProbabilityMeasure μ] (n : ℕ) (x : ℤ) :
    (PP μ).real (Ful n x) = rho μ n := by
  rw [ful_shift0, (mp_shf μ 0 x).measureReal_preimage (ful_meas n 0).nullMeasurableSet]; rfl

lemma rho_anti (μ : Measure Mk) [IsProbabilityMeasure μ] (m n : ℕ) :
    rho μ (m + n) ≤ rho μ n := by
  have h := ful_shift m n 0 0
  rw [sub_zero] at h
  refine (measureReal_mono h).trans ?_
  rw [(mp_shf μ m 0).measureReal_preimage (ful_meas n 0).nullMeasurableSet]; rfl

lemma ful_pair (μ : Measure Mk) [IsProbabilityMeasure μ] {M n : ℕ} (hMn : M ≤ n) {x y : ℤ}
    (hxy : x + M ≤ y ∨ y + M ≤ x) :
    (PP μ).real (Ful n x ∩ Ful n y) ≤ rho μ M ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hMn
  have h1 := ful_shift m M x 0
  have h2 := ful_shift m M y 0
  rw [sub_zero] at h1 h2
  refine (measureReal_mono (Set.inter_subset_inter h1 h2)).trans ?_
  rw [← Set.preimage_inter, (mp_shf μ m 0).measureReal_preimage
    ((ful_meas M x).inter (ful_meas M y)).nullMeasurableSet]
  have hd : Disjoint {i : ℕ × ℤ | i.1 < M ∧ x - M < i.2 ∧ i.2 ≤ x}
      {i : ℕ × ℤ | i.1 < M ∧ y - M < i.2 ∧ i.2 ≤ y} := by
    rw [Set.disjoint_left]; rintro i ⟨_, h, h'⟩ ⟨_, g, g'⟩; omega
  have := (Indep_iff _ _ _).1 (ind_sg μ hd) _ _ (prc_meas Set.univ M x) (prc_meas Set.univ M y)
  have h3 : (PP μ).real (Ful M x ∩ Ful M y) = (PP μ).real (Ful M x) * (PP μ).real (Ful M y) := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg _ this
  rw [h3, ful_prob, ful_prob, sq]

/-- Number of points of `I` reached from the full line. -/
noncomputable def cou (I : Finset ℕ) (n : ℕ) (w : ℕ × ℤ → Mk) : ℝ :=
  ∑ x ∈ I, (Ful n x).indicator (fun _ => (1 : ℝ)) w

lemma cou_meas (I : Finset ℕ) (n : ℕ) : Measurable (cou I n) :=
  Finset.measurable_sum _ fun x _ => measurable_const.indicator (ful_meas n x)

lemma cou_nonneg (I : Finset ℕ) (n : ℕ) (w) : 0 ≤ cou I n w :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma cou_le (I : Finset ℕ) (n : ℕ) (w) : cou I n w ≤ I.card := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans (by simp)
  exact Set.indicator_le_self' (fun _ _ => zero_le_one) _

lemma density_L2 (μ : Measure Mk) [IsProbabilityMeasure μ] :
    ∃ ρ : ℝ, ∀ (I : ℕ → Finset ℕ) (κ : ℝ),
      Tendsto (fun n : ℕ => ((I n).card : ℝ) / n) atTop (𝓝 κ) →
      Tendsto (fun n : ℕ => ∫ w, (cou (I n) n w / n - ρ * κ) ^ 2 ∂PP μ) atTop (𝓝 0) := by
  have hanti : Antitone (rho μ) := by
    intro n m h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact rho_anti μ k n
  have hr0 : ∀ n, 0 ≤ rho μ n := fun n => measureReal_nonneg
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hr0 n⟩
  set ρ := ⨅ i, rho μ i
  refine ⟨ρ, fun I κ hκ => ?_⟩
  set c := ρ * κ
  set k : ℕ → ℝ := fun n => ((I n).card : ℝ) / n with hk
  have hk0 : ∀ n, 0 ≤ k n := fun n => by positivity
  have i0 : ∀ n x, Integrable ((Ful n x).indicator (fun _ => (1 : ℝ))) (PP μ) :=
    fun n x => (integrable_const 1).indicator (ful_meas n x)
  have i1 : ∀ n, Integrable (cou (I n) n) (PP μ) := fun n => integrable_finsetSum _ fun x _ => i0 n x
  have esq : ∀ n w, cou (I n) n w ^ 2 = ∑ x ∈ I n, ∑ y ∈ I n,
      (Ful n x ∩ Ful n y).indicator (fun _ => (1 : ℝ)) w := by
    intro n w
    unfold cou
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : w ∈ Ful n x <;> by_cases h2 : w ∈ Ful n y <;> simp [Set.indicator, h1, h2]
  have i3 : ∀ (n : ℕ) (x y : ℤ), Integrable ((Ful n x ∩ Ful n y).indicator (fun _ => (1 : ℝ)))
      (PP μ) := fun n x y => (integrable_const 1).indicator ((ful_meas n x).inter (ful_meas n y))
  have i2 : ∀ n, Integrable (fun w => cou (I n) n w ^ 2) (PP μ) := by
    intro n
    simp_rw [esq]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i3 n x y
  have m1 : ∀ n, ∫ w, cou (I n) n w ∂PP μ = (I n).card * rho μ n := by
    intro n
    unfold cou
    rw [integral_finsetSum (I n) (f := fun (x : ℕ) w => (Ful n x).indicator (fun _ => (1 : ℝ)) w)
      fun x _ => i0 n x]
    simp_rw [integral_indicator_const (1 : ℝ) (ful_meas n _), ful_prob]
    simp
  have m2 : ∀ M n, M ≤ n → ∫ w, cou (I n) n w ^ 2 ∂PP μ ≤
      (I n).card ^ 2 * rho μ M ^ 2 + (I n).card * (2 * M + 1) := by
    intro M n hMn
    simp_rw [esq]
    rw [integral_finsetSum (I n) (f := fun (x : ℕ) w => ∑ y ∈ I n,
      (Ful n x ∩ Ful n y).indicator (fun _ => (1 : ℝ)) w)
      fun x _ => integrable_finsetSum _ fun y _ => i3 n x y]
    have hx : ∀ x ∈ I n, ∫ w, ∑ y ∈ I n, (Ful n x ∩ Ful n y).indicator (fun _ => (1 : ℝ)) w ∂PP μ
        ≤ (I n).card * rho μ M ^ 2 + (2 * M + 1) := by
      intro x _
      rw [integral_finsetSum (I n) (f := fun (y : ℕ) w =>
        (Ful n x ∩ Ful n y).indicator (fun _ => (1 : ℝ)) w) fun y _ => i3 n x y]
      simp_rw [integral_indicator_const (1 : ℝ) ((ful_meas n _).inter (ful_meas n _)),
        smul_eq_mul, mul_one]
      have : ∀ y ∈ I n, (PP μ).real (Ful n x ∩ Ful n y) ≤ rho μ M ^ 2 +
          if y ∈ Finset.Icc (x - M) (x + M) then 1 else 0 := by
        intro y _
        split_ifs with h
        · have : (PP μ).real (Ful n x ∩ Ful n y) ≤ 1 := measureReal_le_one
          nlinarith [sq_nonneg (rho μ M)]
        · rw [add_zero]
          refine ful_pair μ hMn ?_
          rw [Finset.mem_Icc] at h; omega
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : ((I n).filter (· ∈ Finset.Icc (x - M) (x + M))).card ≤ 2 * M + 1 := by
        refine (Finset.card_le_card (t := Finset.Icc (x - M) (x + M)) fun y hy =>
          (Finset.mem_filter.1 hy).2).trans ?_
        rw [Nat.card_Icc]; omega
      have : (((I n).filter (· ∈ Finset.Icc (x - M) (x + M))).card : ℝ) ≤ 2 * M + 1 := by
        exact_mod_cast hc
      linarith
    refine (Finset.sum_le_sum hx).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply le_of_eq; ring
  have key : ∀ n, ∫ w, (cou (I n) n w / n - c) ^ 2 ∂PP μ
      = (∫ w, cou (I n) n w ^ 2 ∂PP μ) / (n : ℝ) ^ 2 - 2 * c * (k n * rho μ n) + c ^ 2 := by
    intro n
    have : ∀ w, (cou (I n) n w / n - c) ^ 2 =
        ((n : ℝ) ^ 2)⁻¹ * cou (I n) n w ^ 2 + (-(2 * c * (n : ℝ)⁻¹)) * cou (I n) n w + c ^ 2 := by
      intro w; rw [div_eq_mul_inv]; ring
    simp_rw [this]
    rw [int_lin (i2 n) (i1 n), m1]
    simp only [hk]
    ring
  rw [tendsto_order]
  refine ⟨fun ε hε => Eventually.of_forall fun n =>
    hε.trans_le (integral_nonneg fun w => sq_nonneg _), fun ε hε => ?_⟩
  have hM : Tendsto (fun M => κ ^ 2 * rho μ M ^ 2 - 2 * c * (κ * ρ) + c ^ 2) atTop (𝓝 0) := by
    have := (((hlim.pow 2).const_mul (κ ^ 2)).sub_const (2 * c * (κ * ρ))).add_const (c ^ 2)
    convert this using 2; simp only [c]; ring
  obtain ⟨M, hM⟩ := (hM.eventually (gt_mem_nhds hε)).exists
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hB : Tendsto (fun n : ℕ => (k n ^ 2 * rho μ M ^ 2 + k n * (2 * M + 1) * (n : ℝ)⁻¹)
      - 2 * c * (k n * rho μ n) + c ^ 2) atTop
      (𝓝 ((κ ^ 2 * rho μ M ^ 2 + κ * (2 * M + 1) * 0) - 2 * c * (κ * ρ) + c ^ 2)) :=
    ((((hκ.pow 2).mul_const _).add ((hκ.mul_const _).mul hinv)).sub
      ((hκ.mul hlim).const_mul (2 * c))).add_const _
  rw [mul_zero, add_zero] at hB
  filter_upwards [hB.eventually (gt_mem_nhds hM), eventually_ge_atTop M,
    eventually_gt_atTop 0] with n h1 h2 h3
  refine lt_of_le_of_lt ?_ h1
  rw [key]
  have hn' : (0 : ℝ) < n := by exact_mod_cast h3
  have : (∫ w, cou (I n) n w ^ 2 ∂PP μ) / (n : ℝ) ^ 2 ≤
      k n ^ 2 * rho μ M ^ 2 + k n * (2 * M + 1) * (n : ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    refine (m2 M n h2).trans (le_of_eq ?_)
    simp only [hk]; field_simp
  linarith

/-! ### Combination -/

/-- Indices between two reals. -/
noncomputable def Bt (p q : ℝ) : Finset ℕ := Finset.Icc ⌈p⌉₊ ⌊q⌋₊

lemma mem_Bt {p q : ℝ} (hq : 0 ≤ q) {x : ℕ} : x ∈ Bt p q ↔ p ≤ x ∧ (x : ℝ) ≤ q := by
  rw [Bt, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hq]

lemma card_Bt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |((Bt p q).card : ℝ) - max (q - p) 0| ≤ 2 := by
  rw [Bt, Nat.card_Icc]
  have h1 := Nat.ceil_lt_add_one hp
  have h2 := Nat.le_ceil p
  have h3 := Nat.floor_le hq
  have h4 := Nat.lt_floor_add_one q
  rcases le_or_gt ⌈p⌉₊ (⌊q⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]; push_cast
    have h' : (⌈p⌉₊ : ℝ) ≤ ⌊q⌋₊ + 1 := by exact_mod_cast h
    rcases max_cases (q - p) 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e, abs_le] <;> constructor <;> linarith
  · rw [Nat.sub_eq_zero_of_le h.le]
    have h' : (⌊q⌋₊ : ℝ) + 1 < ⌈p⌉₊ := by exact_mod_cast h
    rcases max_cases (q - p) 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e, abs_le] <;> push_cast <;>
      constructor <;> linarith

lemma card_Bt_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ((Bt (min p q) (max p q)).card : ℝ) ≤ |p - q| + 2 := by
  have h := (abs_le.1 (card_Bt (le_min hp hq) (hp.trans (le_max_left p q)))).2
  have : max (max p q - min p q) 0 = |p - q| := by
    rw [max_sub_min_eq_abs, max_eq_left (abs_nonneg _), abs_sub_comm]
  linarith

lemma card_lim {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => ((Bt (b * n) (a * n)).card : ℝ) / n) atTop (𝓝 (max (a - b) 0)) := by
  have hinv : Tendsto (fun n : ℕ => 2 * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hinv
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := card_Bt (p := b * n) (q := a * n) (by positivity) (by positivity)
  have e : max (a * n - b * n) 0 = max (a - b) 0 * n := by
    rw [max_mul_of_nonneg _ _ hn'.le, zero_mul, sub_mul]
  rw [e] at h
  rw [Real.dist_eq, div_sub' hn'.ne', abs_div, abs_of_pos hn', ← div_eq_mul_inv, mul_comm (n:ℝ)]
  exact div_le_div_of_nonneg_right h hn'.le

open Classical in
/-- Number of sites reached from the origin. -/
noncomputable def num (n : ℕ) (w : ℕ × ℤ → Mk) : ℕ :=
  ((Finset.range (n + 1)).filter (fun x : ℕ => (x : ℤ) ∈ prc {0} n w)).card

lemma num_meas (n : ℕ) : Measurable (num n) := by
  classical
  have : num n = fun w => ∑ x ∈ Finset.range (n + 1), if (x : ℤ) ∈ prc {0} n w then 1 else 0 := by
    funext w; unfold num; rw [Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun x _ =>
    Measurable.ite (sg_le _ _ (prc_meas _ n x)) measurable_const measurable_const

lemma num_le (n : ℕ) (w) : num n w ≤ n + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma num_pathwise {a v : ℝ} (ha : 0 ≤ a) (hv : v ≤ 1) (n : ℕ) (w : ℕ × ℤ → Mk)
    (h : num n w ≠ 0) :
    |(num n w : ℝ) - cou (Bt ((1 - v) * n) (a * n)) n w| ≤
      |(edg n w : ℝ) - a * n| + |(edg n (rfx w) : ℝ) - v * n| + 4 := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set A := (Finset.range (n + 1)).filter (fun x : ℕ => (x : ℤ) ∈ prc {0} n w) with hA
  set B := (Bt ((1 - v) * n) (a * n)).filter (fun x : ℕ => (x : ℤ) ∈ prc Set.univ n w) with hB
  have eB : cou (Bt ((1 - v) * n) (a * n)) n w = B.card := by
    unfold cou
    rw [hB, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x : ℤ) ∈ prc Set.univ n w <;> simp [Set.indicator, Ful, hx]
  have eA : num n w = A.card := by unfold num; rw [hA]
  rw [eB, eA]
  obtain ⟨u, hu⟩ : A.Nonempty := by
    rw [← Finset.card_ne_zero, ← eA]; exact h
  have hu' : (u : ℤ) ∈ prc {0} n w := (Finset.mem_filter.1 hu).2
  have s1 : ({0} : Set ℤ) ⊆ Set.Iic 0 := by simp
  have s2 : ({0} : Set ℤ) ⊆ Set.Ici 0 := by simp
  have hneg : {y : ℤ | -y ∈ Set.Iic (0:ℤ)} = Set.Ici 0 := by ext y; simp
  set R := edg n w
  set W := edg n (rfx w)
  have hW : W ≤ n := edg_le _ _
  have hR : R ≤ n := edg_le _ _
  have bR : ∀ x : ℤ, x ∈ prc {0} n w → x ≤ R := fun x hx => le_edg (prc_mono s1 _ _ hx)
  have hW1 : ∀ x : ℤ, x ∈ prc (Set.Ici 0) n w → (n : ℤ) - x ≤ W := by
    intro x hx
    refine le_edg ?_
    rw [prc_rfx, hneg, sub_sub_cancel]; exact hx
  have bL : ∀ x : ℤ, x ∈ prc {0} n w → (n : ℤ) - W ≤ x := by
    intro x hx; have := hW1 x (prc_mono s2 _ _ hx); omega
  have mR : (R : ℤ) ∈ prc {0} n w :=
    planar_right (edg_mem (prc_mono s1 _ _ hu') (by omega)) hu' (bR _ hu')
  have mL : (n : ℤ) - W ∈ prc {0} n w := by
    have hun := prc_le (prc_mono s1 _ _ hu')
    have : (n : ℤ) - u ∈ prc (Set.Iic 0) n (rfx w) := by
      rw [prc_rfx, hneg, sub_sub_cancel]; exact prc_mono s2 _ _ hu'
    have := edg_mem this (by omega)
    rw [prc_rfx, hneg] at this
    exact planar_left this hu' (bL _ hu')
  have cast_L : (((n - W : ℕ) : ℝ)) = n - W := by rw [Nat.cast_sub hW]
  have p1 : (0 : ℝ) ≤ (n - W : ℕ) := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ (1 - v) * n := mul_nonneg (by linarith) hn0
  have p3 : (0 : ℝ) ≤ a * n := by positivity
  have p4 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  set J1 := Bt (min ((n - W : ℕ) : ℝ) ((1 - v) * n)) (max ((n - W : ℕ) : ℝ) ((1 - v) * n))
  set J2 := Bt (min (R : ℝ) (a * n)) (max (R : ℝ) (a * n))
  have c1 := card_Bt_le p1 p2
  have c2 := card_Bt_le p4 p3
  have mJ1 : ∀ x : ℕ, x ∈ J1 ↔ _ := fun x => mem_Bt (p1.trans (le_max_left _ _))
  have mJ2 : ∀ x : ℕ, x ∈ J2 ↔ _ := fun x => mem_Bt (p4.trans (le_max_left _ _))
  have hAB : A ⊆ B ∪ (J1 ∪ J2) := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    have h1 : (n - W : ℕ) ≤ x := by have := bL _ hx'; omega
    have h2 : x ≤ R := by have := bR _ hx'; omega
    have h1' : ((n - W : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
    have h2' : (x : ℝ) ≤ R := by exact_mod_cast h2
    rw [Finset.mem_union, Finset.mem_union, mJ1, mJ2]
    by_cases k1 : (x : ℝ) ≤ (1 - v) * n
    · exact Or.inr (Or.inl ⟨(min_le_left _ _).trans h1', k1.trans (le_max_right _ _)⟩)
    by_cases k2 : a * n ≤ (x : ℝ)
    · exact Or.inr (Or.inr ⟨(min_le_right _ _).trans k2, h2'.trans (le_max_left _ _)⟩)
    push Not at k1 k2
    exact Or.inl (Finset.mem_filter.2 ⟨(mem_Bt p3).2 ⟨k1.le, k2.le⟩,
      prc_mono (Set.subset_univ _) _ _ hx'⟩)
  have hBA : B ⊆ A ∪ (J1 ∪ J2) := by
    intro x hx
    obtain ⟨hx1, hx'⟩ := Finset.mem_filter.1 hx
    obtain ⟨g1, g2⟩ := (mem_Bt p3).1 hx1
    rw [Finset.mem_union, Finset.mem_union, mJ1, mJ2]
    by_cases k1 : x ≤ n - W
    · have k1' : (x : ℝ) ≤ (n - W : ℕ) := by exact_mod_cast k1
      exact Or.inr (Or.inl ⟨(min_le_right _ _).trans g1, k1'.trans (le_max_left _ _)⟩)
    by_cases k2 : R ≤ x
    · have k2' : (R : ℝ) ≤ x := by exact_mod_cast k2
      exact Or.inr (Or.inr ⟨(min_le_left _ _).trans k2', g2.trans (le_max_right _ _)⟩)
    exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      planar_mid hx' mL mR (by omega) (by omega)⟩)
  have d1 : A.card ≤ B.card + (J1.card + J2.card) := (Finset.card_le_card hAB).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have d2 : B.card ≤ A.card + (J1.card + J2.card) := (Finset.card_le_card hBA).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have d1' : (A.card : ℝ) ≤ B.card + (J1.card + J2.card) := by exact_mod_cast d1
  have d2' : (B.card : ℝ) ≤ A.card + (J1.card + J2.card) := by exact_mod_cast d2
  have e1 : |((n - W : ℕ) : ℝ) - (1 - v) * n| = |(W : ℝ) - v * n| := by
    rw [cast_L, ← abs_neg]; congr 1; ring
  rw [e1] at c1
  rw [abs_le]; constructor <;> linarith

lemma int_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f x y z : Ω → ℝ} (hf : ∀ w, 0 ≤ f w) (hx : Integrable x P) (hy : Integrable y P)
    (hz : Integrable z P) (C : ℝ) (h : ∀ w, f w ≤ 4 * x w + 4 * y w + 4 * z w + C) :
    ∫ w, f w ∂P ≤ 4 * ∫ w, x w ∂P + 4 * ∫ w, y w ∂P + 4 * ∫ w, z w ∂P + C := by
  have h1 : Integrable (fun w => 4 * x w + 4 * y w) P := (hx.const_mul 4).add (hy.const_mul 4)
  have h2 : Integrable (fun w => 4 * x w + 4 * y w + 4 * z w) P := h1.add (hz.const_mul 4)
  have h3 : Integrable (fun w => 4 * x w + 4 * y w + 4 * z w + C) P := h2.add (integrable_const C)
  refine (integral_mono_of_nonneg (Eventually.of_forall hf) h3 (Eventually.of_forall h)).trans ?_
  rw [integral_add h2 (integrable_const C), integral_add h1 (hz.const_mul 4),
    integral_add (hx.const_mul 4) (hy.const_mul 4), integral_const_mul, integral_const_mul,
    integral_const_mul]
  simp

/-- The main estimate: second moment convergence for the graphical model. -/
theorem graph_L2 (μ : Measure Mk) [IsProbabilityMeasure μ] : ∃ c : ℝ,
    Tendsto (fun n : ℕ => ∫ w, ((num n w : ℝ) / n - if num n w = 0 then 0 else c) ^ 2 ∂PP μ)
      atTop (𝓝 0) := by
  have hsw : IsProbabilityMeasure (μ.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  obtain ⟨a, ha, ta⟩ := edge_L2 μ
  obtain ⟨v, hv0, tv⟩ := edge_L2 (μ.map Prod.swap)
  have hv : v ≤ 1 := by
    by_contra hv
    push Not at hv
    have : (v - 1) ^ 2 ≤ 0 := by
      refine ge_of_tendsto' tv fun n => ?_
      have : ∫ _w, (v - 1) ^ 2 ∂PP (μ.map Prod.swap) ≤
          ∫ w, ((edg n w : ℝ) / n - v) ^ 2 ∂PP (μ.map Prod.swap) := by
        refine integral_mono (integrable_const _)
          (edg_int _ n (fun k => ((k : ℝ) / n - v) ^ 2)) fun w => ?_
        have h1 : (edg n w : ℝ) / n ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast edg_le n w) (Nat.cast_nonneg _)
        simp only
        nlinarith
      simpa using this
    nlinarith
  have tv' : Tendsto (fun n : ℕ => ∫ w, ((edg n (rfx w) : ℝ) / n - v) ^ 2 ∂PP μ) atTop (𝓝 0) := by
    refine tv.congr fun n => ?_
    rw [← (mp_rfx μ).map_eq, integral_map (mp_rfx μ).measurable.aemeasurable]
    exact ((measurable_of_countable (fun k : ℕ => ((k : ℝ) / n - v) ^ 2)).comp
      (edg_meas' n)).aestronglyMeasurable
  obtain ⟨ρ, hρ⟩ := density_L2 μ
  have td := hρ _ _ (card_lim (a := a) (b := 1 - v) ha (by linarith))
  set c := ρ * max (a - (1 - v)) 0
  refine ⟨c, ?_⟩
  have hinv : Tendsto (fun n : ℕ => 64 * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul 64
  have tot := (((td.const_mul 4).add (ta.const_mul 4)).add (tv'.const_mul 4)).add hinv
  simp only [mul_zero, add_zero] at tot
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun w => sq_nonneg _) ?_ tot
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set I := Bt ((1 - v) * n) (a * n)
  have j1 : Integrable (fun w => (cou I n w / n - c) ^ 2) (PP μ) := by
    refine Integrable.of_bound (((cou_meas I n).div_const _).sub_const _ |>.pow_const 2
      |>.aestronglyMeasurable) (((I.card : ℝ) / n + |c|) ^ 2) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    rw [abs_of_nonneg (div_nonneg (cou_nonneg I n w) hn'.le)]
    gcongr
    exact cou_le I n w
  have j2 : Integrable (fun w => ((edg n w : ℝ) / n - a) ^ 2) (PP μ) :=
    edg_int μ n (fun k => ((k : ℝ) / n - a) ^ 2)
  have j3 : Integrable (fun w => ((edg n (rfx w) : ℝ) / n - v) ^ 2) (PP μ) :=
    (mp_rfx μ).integrable_comp_of_integrable
      (edg_int (μ.map Prod.swap) n (fun k => ((k : ℝ) / n - v) ^ 2))
  refine int_four (fun w => sq_nonneg _) j1 j2 j3 _ fun w => ?_
  by_cases h : num n w = 0
  · rw [ite_eq_left h, h]; simp; positivity
  rw [ite_eq_right h]
  have hp := num_pathwise ha hv n w h
  have e1 : ((num n w : ℝ) / n - c) =
      ((num n w : ℝ) - cou I n w) * (n : ℝ)⁻¹ + (cou I n w / n - c) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have e2 : |((num n w : ℝ) - cou I n w) * (n : ℝ)⁻¹| ≤
      |(edg n w : ℝ) / n - a| + |(edg n (rfx w) : ℝ) / n - v| + 4 * (n : ℝ)⁻¹ := by
    have k1 : (edg n w : ℝ) / n - a = ((edg n w : ℝ) - a * n) * (n : ℝ)⁻¹ := by field_simp
    have k2 : (edg n (rfx w) : ℝ) / n - v = ((edg n (rfx w) : ℝ) - v * n) * (n : ℝ)⁻¹ := by
      field_simp
    have hi : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    rw [k1, k2, abs_mul, abs_mul, abs_mul, abs_of_pos hi]
    nlinarith
  have e3 : |(num n w : ℝ) / n - c| ≤ |cou I n w / n - c| +
      |(edg n w : ℝ) / n - a| + |(edg n (rfx w) : ℝ) / n - v| + 4 * (n : ℝ)⁻¹ := by
    rw [e1]; refine (abs_add_le _ _).trans ?_; linarith
  rw [← sq_abs ((num n w : ℝ) / n - c), ← sq_abs (cou I n w / n - c),
    ← sq_abs ((edg n w : ℝ) / n - a), ← sq_abs ((edg n (rfx w) : ℝ) / n - v)]
  refine (pow_le_pow_left₀ (abs_nonneg _) e3 2).trans ?_
  generalize |cou I n w / n - c| = x
  generalize |(edg n w : ℝ) / n - a| = y
  generalize |(edg n (rfx w) : ℝ) / n - v| = z
  generalize (n : ℝ)⁻¹ = t
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z), sq_nonneg (x - 4 * t),
    sq_nonneg (y - 4 * t), sq_nonneg (z - 4 * t)]

/-! ### Transfer to an arbitrary forest fire field -/

/-- Extension by `false` of a finite level to all integers. -/
def ext {n : ℕ} (v : Fin n → Bool) (j : ℤ) : Bool :=
  if h : 0 ≤ j ∧ j < n then v ⟨j.toNat, by omega⟩ else false

/-- One-step transition weights between levels. -/
noncomputable def ker (α β γ : ℝ) {n : ℕ} (v : Fin (n + 1) → Bool) (e : Fin (n + 2) → Bool) : ℝ :=
  ∏ j : Fin (n + 2), statusProb α β γ (ext v ((j : ℕ) - 1 : ℤ)) (ext v (j : ℕ)) (e j)

/-- The number of `true` entries. -/
def cnt {n : ℕ} (v : Fin n → Bool) : ℕ := ∑ j, if v j = true then 1 else 0

lemma ext_fin {n : ℕ} (v : Fin n → Bool) (j : Fin n) : ext v ((j : ℕ) : ℤ) = v j := by
  have := j.2
  unfold ext
  rw [dite_eq_left (by omega)]
  simp

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `n`-th antidiagonal of the field as a finite vector. -/
def lev (X : ℤ → ℤ → Ω → Bool) (n : ℕ) (ω : Ω) : Fin (n + 1) → Bool :=
  fun j => X (j : ℕ) (n - (j : ℕ)) ω

lemma ext_lev {P : Measure Ω} {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool} (hX : IsForestFire P α β γ X)
    (n : ℕ) (ω : Ω) (j : ℤ) : ext (lev X n ω) j = X j (n - j) ω := by
  unfold ext
  split_ifs with h
  · simp only [lev]
    rw [show ((j.toNat : ℕ) : ℤ) = j from Int.toNat_of_nonneg h.1]
  · rw [hX.boundary]; push_cast at h; omega

lemma measurable_lev {P : Measure Ω} {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (n : ℕ) : Measurable (lev X n) :=
  Measurable.of_eval fun _ => hX.measurable _ _

lemma pastSigma_le {P : Measure Ω} {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (n : ℕ) : pastSigma X n ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup_le fun j => iSup_le fun k => iSup_le fun _ => (hX.measurable j k).comap_le

lemma cond_ker {P : Measure Ω} [IsProbabilityMeasure P] {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (n : ℕ) (e : Fin (n + 2) → Bool) :
    P[Set.indicator (lev X (n + 1) ⁻¹' {e}) (fun _ => (1 : ℝ)) | pastSigma X n]
      =ᵐ[P] fun ω => ker α β γ (lev X n ω) e := by
  have h := hX.condLaw n (fun j => ext e j)
  have hset : {ω | ∀ j ∈ Finset.range (n + 2), X j (n + 1 - j) ω = ext e j}
      = lev X (n + 1) ⁻¹' {e} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, lev]
    constructor
    · intro h j
      have := h j (Finset.mem_range.2 j.2)
      push_cast
      rw [this]; exact ext_fin e j
    · intro h j hj
      have := h ⟨j, Finset.mem_range.1 hj⟩
      push_cast at this
      rw [this]
      have hj' : j < n + 2 := Finset.mem_range.1 hj
      simp only [ext]
      rw [dite_eq_left (by push_cast; omega)]
      simp
  rw [hset] at h
  refine h.trans (Eventually.of_forall fun ω => ?_)
  simp only [ker, ext_lev hX]
  rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => statusProb α β γ
      (X ((j : ℤ) - 1) (n + 1 - j) ω) (X j (n - j) ω) (ext e j)) (n + 2)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show (n : ℤ) - ((j : ℕ) - 1) = n + 1 - (j : ℕ) by ring]
  rw [ext_fin]

lemma lev_step {P : Measure Ω} [IsProbabilityMeasure P] {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (n : ℕ) (e : Fin (n + 2) → Bool) :
    P.real (lev X (n + 1) ⁻¹' {e}) = ∑ v, P.real (lev X n ⁻¹' {v}) * ker α β γ v e := by
  have h := cond_ker hX n e
  have hm : MeasurableSet (lev X (n + 1) ⁻¹' {e}) :=
    measurable_lev hX (n + 1) (MeasurableSet.singleton e)
  calc P.real (lev X (n + 1) ⁻¹' {e})
      = ∫ ω, Set.indicator (lev X (n + 1) ⁻¹' {e}) (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_indicator_const _ hm]; simp
    _ = ∫ ω, ker α β γ (lev X n ω) e ∂P := by
        rw [← integral_condExp (pastSigma_le hX n), integral_congr_ae h]
    _ = ∑ v, P.real (lev X n ⁻¹' {v}) * ker α β γ v e := by
        have := integral_map (μ := P) (measurable_lev hX n).aemeasurable
          (f := fun v => ker α β γ v e) (measurable_of_countable _).aestronglyMeasurable
        rw [← this, integral_fintype (Integrable.of_finite)]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_measureReal_apply (measurable_lev hX n) (MeasurableSet.singleton v), smul_eq_mul]

end


/-- The law of a mark. -/
noncomputable def mrk (α β γ : ℝ) : Measure Mk :=
  ENNReal.ofReal (α + β - γ) • Measure.dirac (true, true) +
  ENNReal.ofReal (γ - β) • Measure.dirac (true, false) +
  ENNReal.ofReal (γ - α) • Measure.dirac (false, true) +
  ENNReal.ofReal (1 - γ) • Measure.dirac (false, false)

lemma mrk_prob {α β γ : ℝ} (h1 : α ≤ γ) (h2 : β ≤ γ) (h3 : γ ≤ 1) (h4 : γ ≤ α + β) :
    IsProbabilityMeasure (mrk α β γ) := by
  constructor
  simp only [mrk, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith)
    (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [← ENNReal.ofReal_one]; congr 1; ring

/-- The rule of the graphical model for one site. -/
def rul (p : Mk) (l d : Bool) : Bool := (p.1 && l) || (p.2 && d)

lemma mrk_status {α β γ : ℝ} (h1 : α ≤ γ) (h2 : β ≤ γ) (h3 : γ ≤ 1) (h4 : γ ≤ α + β)
    (l d e : Bool) : (mrk α β γ).real {p | rul p l d = e} = statusProb α β γ l d e := by
  have hm : MeasurableSet {p : Mk | rul p l d = e} := (Set.toFinite _).measurableSet
  have a1 : 0 ≤ α + β - γ := by linarith
  have a2 : 0 ≤ γ - β := by linarith
  have a3 : 0 ≤ γ - α := by linarith
  have a4 : 0 ≤ 1 - γ := by linarith
  have key : (mrk α β γ).real {p | rul p l d = e} =
      (α + β - γ) * (if rul (true, true) l d = e then 1 else 0) +
      (γ - β) * (if rul (true, false) l d = e then 1 else 0) +
      (γ - α) * (if rul (false, true) l d = e then 1 else 0) +
      (1 - γ) * (if rul (false, false) l d = e then 1 else 0) := by
    have ht : ∀ (r : ℝ) (p : Mk), ENNReal.ofReal r * (Measure.dirac p) {p | rul p l d = e} ≠ ⊤ :=
      fun r p => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hd : ∀ (r : ℝ) (p : Mk), 0 ≤ r →
        (ENNReal.ofReal r * (Measure.dirac p) {p | rul p l d = e}).toReal =
          r * (if rul p l d = e then 1 else 0) := by
      intro r p hr
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, Measure.dirac_apply' _ hm]
      by_cases h : rul p l d = e <;> simp [Set.indicator, h]
    simp only [measureReal_def, mrk, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ht _ _, ht _ _⟩, ht _ _⟩)
      (ht _ _), ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ht _ _, ht _ _⟩) (ht _ _),
      ENNReal.toReal_add (ht _ _) (ht _ _), hd _ _ a1, hd _ _ a2, hd _ _ a3, hd _ _ a4]
  rw [key]
  cases l <;> cases d <;> cases e <;> simp [rul, statusProb, burnProb]

open Classical in
/-- The `n`-th level of the graphical model as a finite vector. -/
noncomputable def glev (n : ℕ) (w : ℕ × ℤ → Mk) : Fin (n + 1) → Bool :=
  fun j => decide (((j : ℕ) : ℤ) ∈ prc {0} n w)

lemma glev_ext (n : ℕ) (w : ℕ × ℤ → Mk) (x : ℤ) :
    ext (glev n w) x = true ↔ x ∈ prc {0} n w := by
  unfold ext
  split_ifs with h
  · simp only [glev, decide_eq_true_eq]
    rw [Int.toNat_of_nonneg h.1]
  · simp only [Bool.false_eq_true, false_iff]
    intro hx
    have h1 := prc_le (prc_mono (S' := Set.Iic 0) (by simp) _ _ hx)
    have h2 := prc_ge (prc_mono (S' := Set.Ici 0) (by simp) _ _ hx)
    push_cast at h; omega

lemma glev_meas (n : ℕ) : Measurable[sg {i | i.1 < n}] (glev n) := by
  classical
  refine @Measurable.of_eval _ _ _ (sg {i | i.1 < n}) _ _ fun j => ?_
  refine @measurable_to_bool _ (sg {i | i.1 < n}) _ ?_
  have : (fun w => glev n w j) ⁻¹' {true} = {w | ((j : ℕ) : ℤ) ∈ prc {0} n w} := by
    ext w; simp [glev]
  rw [this]
  exact sg_mono (by rintro i ⟨h, _⟩; exact h) _ (prc_meas _ n _)

lemma glev_succ (n : ℕ) (w : ℕ × ℤ → Mk) (j : Fin (n + 2)) :
    glev (n + 1) w j = rul (w (n, ((j : ℕ) : ℤ))) (ext (glev n w) ((j : ℕ) - 1 : ℤ))
      (ext (glev n w) (j : ℕ)) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [glev, decide_eq_true_eq, prc_succ, rul, Bool.or_eq_true, Bool.and_eq_true]
  rw [← glev_ext, ← glev_ext]
  rfl

lemma num_eq (n : ℕ) (w : ℕ × ℤ → Mk) : num n w = cnt (glev n w) := by
  classical
  unfold num cnt
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range
    (fun x : ℕ => if (x : ℤ) ∈ prc {0} n w then 1 else 0) (n + 1)]
  exact Finset.sum_congr rfl fun j _ => by simp [glev]

lemma glev_step {α β γ : ℝ} (h1 : α ≤ γ) (h2 : β ≤ γ) (h3 : γ ≤ 1) (h4 : γ ≤ α + β)
    (n : ℕ) (e : Fin (n + 2) → Bool) :
    (PP (mrk α β γ)).real (glev (n + 1) ⁻¹' {e}) =
      ∑ v, (PP (mrk α β γ)).real (glev n ⁻¹' {v}) * ker α β γ v e := by
  have := mrk_prob h1 h2 h3 h4
  let B : (Fin (n + 1) → Bool) → ℤ → Set Mk := fun v x =>
    {p | rul p (ext v (x - 1)) (ext v x) = ext e x}
  let C : (Fin (n + 1) → Bool) → Set (ℕ × ℤ → Mk) := fun v =>
    {w | ∀ j : Fin (n + 2), w (n, ((j : ℕ) : ℤ)) ∈ B v (j : ℕ)}
  have hBm : ∀ v x, MeasurableSet (B v x) := fun v x => (Set.toFinite _).measurableSet
  have hCm : ∀ v, MeasurableSet[sg {i | i.1 = n}] (C v) := by
    intro v
    have : C v = ⋂ j : Fin (n + 2), (fun u => u (n, ((j : ℕ) : ℤ))) ⁻¹' B v (j : ℕ) := by
      ext u; simp [C]
    rw [this]
    exact MeasurableSet.iInter fun j => sg_eval (by simp) (hBm v _)
  have hCP : ∀ v, (PP (mrk α β γ)).real (C v) = ker α β γ v e := by
    intro v
    let g : Fin (n + 2) ↪ ℕ × ℤ := ⟨fun j => (n, ((j : ℕ) : ℤ)), fun a b h => by
      simp only [Prod.mk.injEq] at h; exact Fin.ext (by omega)⟩
    have hg : ∀ j, g j = (n, ((j : ℕ) : ℤ)) := fun _ => rfl
    have : C v = Set.pi (Finset.univ.map g) (fun i => B v i.2) := by
      ext u; simp [C, Set.mem_pi, hg]
    rw [this, measureReal_def, Measure.infinitePi_pi _ (fun i _ => hBm v _), Finset.prod_map,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := mrk_status h1 h2 h3 h4 (ext v (((j : ℕ) : ℤ) - 1)) (ext v ((j : ℕ) : ℤ)) (e j)
    rw [← this, ← ext_fin e j]
    rfl
  have hset : glev (n + 1) ⁻¹' {e} = ⋃ v ∈ (Finset.univ : Finset (Fin (n + 1) → Bool)),
      (glev n ⁻¹' {v} ∩ C v) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left', C, B, Set.mem_ofPred_eq, ext_fin]
    simp only [funext_iff (f := glev (n + 1) w), glev_succ]
  have hGm : ∀ v, MeasurableSet[sg {i | i.1 < n}] (glev n ⁻¹' {v}) :=
    fun v => glev_meas n (MeasurableSet.singleton v)
  rw [hset, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun v _ => ?_
    have hd : Disjoint {i : ℕ × ℤ | i.1 < n} {i : ℕ × ℤ | i.1 = n} := by
      rw [Set.disjoint_left]; intro i hi hi'; simp at hi hi'; omega
    have h := (Indep_iff _ _ _).1 (ind_sg (mrk α β γ) hd) _ _ (hGm v) (hCm v)
    rw [← hCP, measureReal_def, h, ENNReal.toReal_mul]; rfl
  · intro v _ v' _ hv
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨hw, _⟩ ⟨hw', _⟩
    exact hv (hw.symm.trans hw')
  · exact fun v _ => (sg_le _ _ (hGm v)).inter (sg_le _ _ (hCm v))

section
variable {Ω : Type*} [MeasurableSpace Ω]

lemma law_eq {P : Measure Ω} [IsProbabilityMeasure P] {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (h1 : α ≤ γ) (h2 : β ≤ γ) (h3 : γ ≤ 1) (h4 : γ ≤ α + β)
    (n : ℕ) : ∀ v, P.real (lev X n ⁻¹' {v}) = (PP (mrk α β γ)).real (glev n ⁻¹' {v}) := by
  have := mrk_prob h1 h2 h3 h4
  induction n with
  | zero =>
    intro v
    have e1 : lev X 0 = fun _ _ => true := by
      funext ω j
      have : (j : ℕ) = 0 := by omega
      simp [lev, this, hX.origin ω]
    have e2 : glev 0 = fun _ _ => true := by
      funext w j
      have : (j : ℕ) = 0 := by omega
      simp [glev, this, prc]
    rw [e1, e2]
    by_cases hv : (fun _ => true) = v
    · simp [Set.preimage, hv]
    · simp [Set.preimage, hv]
  | succ n ih =>
    intro e
    rw [lev_step hX, glev_step h1 h2 h3 h4]
    simp_rw [ih]

lemma burnt_eq (X : ℤ → ℤ → Ω → Bool) (n : ℕ) (ω : Ω) : burntCount X n ω = cnt (lev X n ω) :=
  (Fin.sum_univ_eq_sum_range (fun j : ℕ => if X j (n - j) ω = true then 1 else 0) (n + 1)).symm

lemma int_eq {P : Measure Ω} [IsProbabilityMeasure P] {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (h1 : α ≤ γ) (h2 : β ≤ γ) (h3 : γ ≤ 1) (h4 : γ ≤ α + β)
    (n : ℕ) (g : ℕ → ℝ) :
    ∫ ω, g (burntCount X n ω) ∂P = ∫ w, g (num n w) ∂PP (mrk α β γ) := by
  have := mrk_prob h1 h2 h3 h4
  have m1 := measurable_lev hX n
  have m2 : Measurable (glev n) := (glev_meas n).mono (sg_le _) le_rfl
  have k1 := integral_map (μ := P) m1.aemeasurable
    (f := fun v => g (cnt v)) (measurable_of_countable _).aestronglyMeasurable
  have k2 := integral_map (μ := PP (mrk α β γ)) m2.aemeasurable
    (f := fun v => g (cnt v)) (measurable_of_countable _).aestronglyMeasurable
  simp_rw [burnt_eq, num_eq]
  have p1 := (Measure.isProbabilityMeasure_map_iff (μ := P) m1.aemeasurable).2 inferInstance
  have p2 := (Measure.isProbabilityMeasure_map_iff (μ := PP (mrk α β γ)) m2.aemeasurable).2
    inferInstance
  rw [← k1, ← k2, integral_fintype (Integrable.of_finite), integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_measureReal_apply m1 (MeasurableSet.singleton v),
    map_measureReal_apply m2 (MeasurableSet.singleton v), law_eq hX h1 h2 h3 h4]

lemma burnt_meas {P : Measure Ω} {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (n : ℕ) : Measurable (burntCount X n) := by
  have : burntCount X n = fun ω => cnt (lev X n ω) := funext (burnt_eq X n)
  rw [this]
  exact (measurable_of_countable (cnt (n := n + 1))).comp (measurable_lev hX n)

/-- Once the fire is extinct it stays extinct, almost surely. -/
lemma absorb {P : Measure Ω} [IsProbabilityMeasure P] {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) :
    ∀ᵐ ω ∂P, ∀ n, burntCount X n ω = 0 → burntCount X (n + 1) ω = 0 := by
  rw [ae_all_iff]
  intro n
  have hz : ∀ (m : ℕ) ω, burntCount X m ω = 0 ↔ lev X m ω = fun _ => false := by
    intro m ω
    rw [burnt_eq, cnt, Finset.sum_eq_zero_iff]
    simp [funext_iff]
  have hA : MeasurableSet[pastSigma X n] (lev X n ⁻¹' {fun _ => false}) := by
    have hV : Measurable[pastSigma X n] (lev X n) := by
      refine @Measurable.of_eval _ _ _ (pastSigma X n) _ _ fun j => ?_
      have : ((n : ℤ) - ((j : ℕ) : ℤ)) = ((n - (j : ℕ) : ℕ) : ℤ) := by have := j.2; omega
      simp only [lev, this]
      refine Measurable.of_comap_le ?_
      exact le_iSup_of_le (j : ℕ) (le_iSup_of_le (n - (j : ℕ)) (le_iSup_of_le (by omega) le_rfl))
    exact hV (MeasurableSet.singleton _)
  have hj : ∀ e : Fin (n + 2) → Bool, ∀ᵐ ω ∂P, e ≠ (fun _ => false) →
      lev X n ω = (fun _ => false) → lev X (n + 1) ω ≠ e := by
    intro e
    by_cases he : e = fun _ => false
    · exact Eventually.of_forall fun ω h => absurd he h
    have hk : ker α β γ (fun _ : Fin (n + 1) => false) e = 0 := by
      have : ∃ j, e j = true := by
        by_contra hc
        push Not at hc
        exact he (funext fun j => by simpa using hc j)
      obtain ⟨j, hj⟩ := this
      have hx : ∀ x, ext (fun _ : Fin (n + 1) => false) x = false := by
        intro x; unfold ext; split_ifs <;> rfl
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hx, hx, hj]; simp [statusProb, burnProb]
    have hS : MeasurableSet (lev X (n + 1) ⁻¹' {e}) :=
      measurable_lev hX (n + 1) (MeasurableSet.singleton e)
    have h1 := setIntegral_condExp (μ := P) (pastSigma_le hX n)
      (f := Set.indicator (lev X (n + 1) ⁻¹' {e}) (fun _ => (1 : ℝ)))
      ((integrable_const 1).indicator hS) hA
    have hA' := pastSigma_le hX n _ hA
    have h2 : ∫ ω in lev X n ⁻¹' {fun _ => false},
        (P[Set.indicator (lev X (n + 1) ⁻¹' {e}) (fun _ => (1 : ℝ)) | pastSigma X n]) ω ∂P = 0 := by
      rw [setIntegral_congr_ae (g := fun _ => (0 : ℝ)) hA']
      · simp
      · filter_upwards [cond_ker hX n e] with ω hω hmem
        have hmem' : lev X n ω = fun _ => false := hmem
        rw [hω, hmem', hk]
    rw [h2, integral_indicator_const _ hS, smul_eq_mul, mul_one, measureReal_restrict_apply hS]
      at h1
    have h3 := (measureReal_eq_zero_iff).1 h1.symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω _ h0 h4
    exact hω ⟨h4, h0⟩
  filter_upwards [ae_all_iff.2 hj] with ω hω h0
  rw [hz] at h0 ⊢
  by_contra hc
  exact hω _ hc h0 rfl

/-- The main theorem in its strong form: `T_n = Y_n / n` converges in probability, and the limit is
a constant `c` on the event that the fire survives for ever and `0` on extinction. -/
theorem strong {P : Measure Ω} [IsProbabilityMeasure P] {α β γ : ℝ} {X : ℤ → ℤ → Ω → Bool}
    (hX : IsForestFire P α β γ X) (h1 : α ≤ γ) (h2 : β ≤ γ) (h3 : γ ≤ 1) (h4 : γ ≤ α + β) :
    ∃ c : ℝ, TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => (burntCount X n ω : ℝ) / n) atTop
      ({ω | ∀ n, burntCount X n ω ≠ 0}.indicator fun _ => c) := by
  classical
  have := mrk_prob h1 h2 h3 h4
  obtain ⟨c, hc⟩ := graph_L2 (mrk α β γ)
  refine ⟨c, ?_⟩
  set T : Ω → ℝ := {ω | ∀ n, burntCount X n ω ≠ 0}.indicator fun _ => c
  set D : ℕ → Ω → ℝ := fun n ω => if burntCount X n ω = 0 then 0 else c with hD
  have hDT : TendstoInMeasure P D atTop T := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · exact ((measurable_of_countable (fun k : ℕ => if k = 0 then (0:ℝ) else c)).comp
        (burnt_meas hX n)).aestronglyMeasurable
    · filter_upwards [absorb hX] with ω hω
      by_cases h : ∀ n, burntCount X n ω ≠ 0
      · have e1 : T ω = c := Set.indicator_of_mem (s := {ω | ∀ n, burntCount X n ω ≠ 0}) h _
        rw [e1]
        refine tendsto_const_nhds.congr fun n => ?_
        simp [D, h n]
      · have e1 : T ω = 0 := Set.indicator_of_notMem (s := {ω | ∀ n, burntCount X n ω ≠ 0}) h _
        rw [e1]
        push Not at h
        obtain ⟨m, hm⟩ := h
        have : ∀ n, m ≤ n → burntCount X n ω = 0 := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => exact hm
          | succ n _ ih => exact hω n ih
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop m] with n hn
        simp [D, this n hn]
  have hc' : Tendsto (fun n : ℕ => ∫ ω, ((burntCount X n ω : ℝ) / n - D n ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine hc.congr fun n => ?_
    exact (int_eq hX h1 h2 h3 h4 n (fun k => ((k : ℝ) / n - if k = 0 then 0 else c) ^ 2)).symm
  rw [tendstoInMeasure_iff_measureReal_norm] at hDT ⊢
  intro ε hε
  have g1 := hDT (ε / 2) (by linarith)
  have g2 := (hc'.const_mul (((ε / 2) ^ 2)⁻¹)).add g1
  rw [mul_zero, add_zero] at g2
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) g2
  have hsub : {ω | ε ≤ ‖(burntCount X n ω : ℝ) / n - T ω‖} ⊆
      {ω | (ε / 2) ^ 2 ≤ ((burntCount X n ω : ℝ) / n - D n ω) ^ 2} ∪
        {ω | ε / 2 ≤ ‖D n ω - T ω‖} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc hω
    have k1 := abs_lt_of_sq_lt_sq hc.1 (by linarith)
    have k2 := norm_add_le ((burntCount X n ω : ℝ) / n - D n ω) (D n ω - T ω)
    rw [sub_add_sub_cancel] at k2
    rw [Real.norm_eq_abs ((burntCount X n ω : ℝ) / n - D n ω)] at k2
    linarith [hc.2]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  have hi : Integrable (fun ω => ((burntCount X n ω : ℝ) / n - D n ω) ^ 2) P := by
    have hm := (measurable_of_countable
      (fun k : ℕ => ((k : ℝ) / n - if k = 0 then 0 else c) ^ 2)).comp (burnt_meas hX n)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (∑ k ∈ Finset.range (n + 2), ‖((k : ℝ) / n - if k = 0 then 0 else c) ^ 2‖)
      (Eventually.of_forall fun ω => ?_)
    have hb : burntCount X n ω < n + 2 := by
      unfold burntCount
      rw [← Finset.card_filter]
      exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
    exact Finset.single_le_sum (f := fun k : ℕ => ‖((k : ℝ) / n - if k = 0 then 0 else c) ^ 2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hb)
  have mk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hi
    ((ε / 2) ^ 2)
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact mk

end

/-! ### The model exists

The following shows that the hypothesis `IsForestFire` of `Statement` is satisfiable for all
parameters, so that `Statement` is not vacuous. -/

/-- A concrete construction of the levels of the field from independent uniform variables. -/
noncomputable def fld (α β γ : ℝ) : ℕ → (ℕ × ℤ → unitInterval) → ℤ → Bool
  | 0, _, j => decide (j = 0)
  | n + 1, u, j =>
    decide ((u (n + 1, j) : ℝ) < burnProb α β γ (fld α β γ n u (j - 1)) (fld α β γ n u j))

lemma fld_out (α β γ : ℝ) (n : ℕ) (u : ℕ × ℤ → unitInterval) :
    ∀ j : ℤ, j < 0 ∨ (n : ℤ) < j → fld α β γ n u j = false := by
  induction n with
  | zero => intro j hj; simp only [fld, decide_eq_false_iff_not]; push_cast at hj; omega
  | succ n ih =>
    intro j hj
    push_cast at hj
    have h1 := ih (j - 1) (by omega)
    have h2 := ih j (by omega)
    simp only [fld, h1, h2, burnProb, decide_eq_false_iff_not, not_lt]
    exact (u _).2.1

/-- The field `X(j, k)` of the construction. -/
noncomputable def field (α β γ : ℝ) (j k : ℤ) (u : ℕ × ℤ → unitInterval) : Bool :=
  if 0 ≤ j ∧ 0 ≤ k then fld α β γ (j + k).toNat u j else false

lemma field_eq (α β γ : ℝ) (n : ℕ) (j : ℤ) (u : ℕ × ℤ → unitInterval) :
    field α β γ j (n - j) u = fld α β γ n u j := by
  unfold field
  split_ifs with h
  · congr 1; omega
  · rw [fld_out]; omega

/-- The σ-algebra of the uniform variables with index in `S`. -/
@[reducible] def sig (S : Set (ℕ × ℤ)) : MeasurableSpace (ℕ × ℤ → unitInterval) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun u => u i) inferInstance

lemma sig_eval {S : Set (ℕ × ℤ)} {i : ℕ × ℤ} (hi : i ∈ S) :
    Measurable[sig S] (fun u : ℕ × ℤ → unitInterval => u i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

lemma sig_le (S : Set (ℕ × ℤ)) : sig S ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

lemma meas_dec (p : ℝ) : Measurable (fun x : unitInterval => decide ((x : ℝ) < p)) := by
  refine measurable_to_bool ?_
  have : (fun x : unitInterval => decide ((x : ℝ) < p)) ⁻¹' {true}
      = {x : unitInterval | (x : ℝ) < p} := by ext x; simp
  rw [this]
  exact measurableSet_lt measurable_subtype_coe measurable_const

lemma fld_meas (α β γ : ℝ) (n : ℕ) :
    ∀ j, Measurable[sig {i | i.1 ≤ n}] (fun u => fld α β γ n u j) := by
  induction n with
  | zero => intro j; exact measurable_const
  | succ n ih =>
    intro j
    have hle : sig {i | i.1 ≤ n} ≤ sig {i | i.1 ≤ n + 1} :=
      biSup_mono fun i (hi : i.1 ≤ n) => (Nat.le_succ_of_le hi : i.1 ≤ n + 1)
    have a1 := (ih (j - 1)).mono hle le_rfl
    have a2 := (ih j).mono hle le_rfl
    have a3 : Measurable[sig {i | i.1 ≤ n + 1}]
        (fun u : ℕ × ℤ → unitInterval => u (n + 1, j)) := sig_eval (by simp)
    have a4 : Measurable (fun x : unitInterval × Bool × Bool =>
        decide ((x.1 : ℝ) < burnProb α β γ x.2.1 x.2.2)) := by
      refine measurable_from_prod_countable_left fun y => ?_
      exact meas_dec (burnProb α β γ y.1 y.2)
    exact a4.comp (a3.prodMk (a1.prodMk a2))

lemma vol_status {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : Bool) :
    (volume : Measure unitInterval).real {x | decide ((x : ℝ) < p) = e} =
      if e then p else 1 - p := by
  have h : (volume : Measure unitInterval).real {x | (x : ℝ) < p} = p := by
    have : {x : unitInterval | (x : ℝ) < p} = Set.Iio ⟨p, h0, h1⟩ := by
      ext x; simp [← Subtype.coe_lt_coe]
    rw [this, measureReal_def, unitInterval.volume_Iio]
    simp [h0]
  cases e
  · have h2 : {x : unitInterval | decide ((x : ℝ) < p) = false}
        = {x : unitInterval | (x : ℝ) < p}ᶜ := by ext x; simp
    rw [h2, probReal_compl_eq_one_sub (measurableSet_lt measurable_subtype_coe measurable_const), h]
    simp
  · simpa using h

/-- The forest fire model exists for all parameters `0 ≤ α, β, γ ≤ 1`. -/
theorem exists_isForestFire {α β γ : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℤ → ℤ → Ω → Bool), IsForestFire P α β γ X := by
  let P : Measure (ℕ × ℤ → unitInterval) := Measure.infinitePi fun _ => volume
  have hb0 : ∀ l d, 0 ≤ burnProb α β γ l d := by
    intro l d; cases l <;> cases d <;> simp [burnProb, *]
  have hb1 : ∀ l d, burnProb α β γ l d ≤ 1 := by
    intro l d; cases l <;> cases d <;> simp [burnProb, *]
  have hmeas : ∀ (n : ℕ) (j k : ℤ), (j + k).toNat ≤ n →
      Measurable[sig {i | i.1 ≤ n}] (field α β γ j k) := by
    intro n j k h
    unfold field
    split_ifs
    · refine (fld_meas α β γ _ j).mono ?_ le_rfl
      exact biSup_mono fun i (hi : i.1 ≤ _) => (hi.trans h : i.1 ≤ n)
    · exact measurable_const
  refine ⟨_, inferInstance, P, inferInstance, field α β γ, ?_, ?_, ?_, ?_⟩
  · exact fun j k => (hmeas _ j k le_rfl).mono (sig_le _) le_rfl
  · intro u; simp [field, fld]
  · intro j k h u; unfold field; rw [ite_eq_right (by omega)]
  intro n e
  set F := pastSigma (field α β γ) n with hF
  have hFle : F ≤ sig {i | i.1 ≤ n} :=
    iSup_le fun j => iSup_le fun k => iSup_le fun h => (hmeas n j k (by omega)).comap_le
  have hFm : F ≤ MeasurableSpace.pi := hFle.trans (sig_le _)
  -- the finite vector of level `n`
  let V : (ℕ × ℤ → unitInterval) → Fin (n + 1) → Bool := fun u j => field α β γ (j : ℕ) (n - (j : ℕ)) u
  have hV : Measurable[F] V := by
    refine Measurable.of_eval fun j => ?_
    have : ((n : ℤ) - ((j : ℕ) : ℤ)) = ((n - (j : ℕ) : ℕ) : ℤ) := by have := j.2; omega
    simp only [V, this]
    refine Measurable.of_comap_le ?_
    exact le_iSup_of_le (j : ℕ) (le_iSup_of_le (n - (j : ℕ)) (le_iSup_of_le (by omega) le_rfl))
  have hVext : ∀ u (j : ℤ), fld α β γ n u j = ext (V u) j := by
    intro u j
    unfold ext
    split_ifs with h
    · simp only [V, field_eq]
      rw [show ((j.toNat : ℕ) : ℤ) = j from Int.toNat_of_nonneg h.1]
    · rw [fld_out]; push_cast at h; omega
  let B : (Fin (n + 1) → Bool) → ℕ → Set unitInterval := fun v j =>
    {x | decide ((x : ℝ) < burnProb α β γ (ext v ((j : ℤ) - 1)) (ext v j)) = e j}
  have hBm : ∀ v j, MeasurableSet (B v j) := fun v j =>
    (meas_dec _) (MeasurableSet.singleton (e j))
  let C : (Fin (n + 1) → Bool) → Set (ℕ × ℤ → unitInterval) := fun v =>
    {u | ∀ j ∈ Finset.range (n + 2), u (n + 1, (j : ℤ)) ∈ B v j}
  have hCm : ∀ v, MeasurableSet[sig {i | i.1 = n + 1}] (C v) := by
    intro v
    have : C v = ⋂ j ∈ Finset.range (n + 2), (fun u => u (n + 1, (j : ℤ))) ⁻¹' B v j := by
      ext u; simp [C]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ => sig_eval (by simp) (hBm v j)
  have hCP : ∀ v, P.real (C v) = ∏ j ∈ Finset.range (n + 2),
      statusProb α β γ (ext v ((j : ℤ) - 1)) (ext v j) (e j) := by
    intro v
    let g : ℕ ↪ ℕ × ℤ := ⟨fun j => (n + 1, (j : ℤ)), fun a b h => by simpa using h⟩
    have hg : ∀ j, g j = (n + 1, (j : ℤ)) := fun _ => rfl
    have : C v = Set.pi ((Finset.range (n + 2)).map g) (fun i => B v i.2.toNat) := by
      ext u; simp [C, Set.mem_pi, hg]
    rw [this, measureReal_def, Measure.infinitePi_pi _ (fun i _ => hBm v _), Finset.prod_map,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := vol_status (hb0 (ext v ((j : ℤ) - 1)) (ext v j)) (hb1 _ _) (e j)
    simpa [hg, B, statusProb, measureReal_def] using this
  have hindep : Indep (sig {i | i.1 = n + 1}) F P := by
    have h1 : iIndepFun (fun (i : ℕ × ℤ) (u : ℕ × ℤ → unitInterval) => u i) P :=
      iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
    have h2 := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) h1
      (S := {i | i.1 = n + 1}) (T := {i | i.1 ≤ n}) (by
        rw [Set.disjoint_left]; intro i hi hi'; simp at hi hi'; omega)
    exact indep_of_indep_of_le_right h2 hFle
  have hdecomp : Set.indicator {u | ∀ j ∈ Finset.range (n + 2),
      field α β γ j (n + 1 - j) u = e j} (fun _ => (1 : ℝ))
      = ∑ v, (V ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) * (C v).indicator (fun _ => (1 : ℝ)) := by
    funext u
    rw [Finset.sum_apply, Finset.sum_eq_single (V u)]
    · have : u ∈ {u | ∀ j ∈ Finset.range (n + 2), field α β γ j (n + 1 - j) u = e j}
          ↔ u ∈ C (V u) := by
        simp only [C, B, Set.mem_ofPred_eq]
        refine forall₂_congr fun j _ => ?_
        have := field_eq α β γ (n + 1) j u
        push_cast at this
        rw [this, fld, hVext, hVext]
      by_cases h : u ∈ C (V u)
      · rw [Set.indicator_of_mem (this.2 h)]; simp [h]
      · rw [Set.indicator_of_notMem (fun h' => h (this.1 h'))]; simp [h]
    · intro v _ hv
      simp [Set.indicator, Ne.symm hv]
    · simp
  rw [hdecomp]
  have hint1 : ∀ v, Integrable ((C v).indicator (fun _ => (1 : ℝ))) P := fun v =>
    (integrable_const 1).indicator (sig_le _ _ (hCm v))
  have hVs : ∀ v, MeasurableSet[F] (V ⁻¹' {v}) := fun v => hV (MeasurableSet.singleton v)
  have hint2 : ∀ v, Integrable ((V ⁻¹' {v}).indicator (fun _ => (1 : ℝ))
      * (C v).indicator (fun _ => (1 : ℝ))) P := by
    intro v
    have : (V ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) * (C v).indicator (fun _ => (1 : ℝ))
        = (V ⁻¹' {v} ∩ C v).indicator (fun _ => (1 : ℝ)) := by
      funext u
      by_cases h1 : u ∈ V ⁻¹' {v} <;> by_cases h2 : u ∈ C v <;> simp [Set.indicator, h1, h2]
    rw [this]
    exact (integrable_const 1).indicator ((hFm _ (hVs v)).inter (sig_le _ _ (hCm v)))
  refine (condExp_finsetSum (fun v _ => hint2 v) F).trans ?_
  have hterm : ∀ v, P[(V ⁻¹' {v}).indicator (fun _ => (1 : ℝ))
      * (C v).indicator (fun _ => (1 : ℝ)) | F]
      =ᵐ[P] fun u => (V ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) u * P.real (C v) := by
    intro v
    refine (condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_const.indicator (hVs v)) (hint2 v) (hint1 v)).trans ?_
    have := condExp_indep_eq (μ := P) (sig_le _) hFm
      (stronglyMeasurable_const.indicator (hCm v) :
        StronglyMeasurable[sig {i | i.1 = n + 1}] ((C v).indicator (fun _ => (1 : ℝ)))) hindep
    filter_upwards [this] with u hu
    rw [Pi.mul_apply, hu, integral_indicator_const _ (sig_le _ _ (hCm v))]
    simp
  filter_upwards [ae_all_iff.2 hterm] with u hu
  rw [Finset.sum_apply]
  simp only [hu]
  rw [Finset.sum_eq_single (V u)]
  · rw [hCP]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hVext, ← hVext, ← field_eq, ← field_eq]
    rw [show (n : ℤ) - ((j : ℤ) - 1) = n + 1 - j by ring]
  · intro v _ hv
    simp [Set.indicator, Ne.symm hv]
  · simp

/-- The answer to the Open Question is affirmative. -/
theorem solution : Statement := by
  intro α β γ _ _ h1 h2 h3 h4 Ω _ P _ X hX
  obtain ⟨c, hc⟩ := strong hX h1 h2 h3 (by linarith)
  refine ⟨_, hc.tendstoInDistribution fun n => ?_⟩
  exact ((measurable_of_countable (fun k : ℕ => (k : ℝ) / n)).comp (burnt_meas hX n)).aemeasurable

end Swarm
