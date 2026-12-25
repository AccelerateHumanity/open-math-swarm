s=open('a2.lean').read()
def r(a,b):
    global s
    assert s.count(a)>=1,a
    s=s.replace(a,b,1)
r("    simp [Set.indicator, Ful]\n","    by_cases hx : (x : ℤ) ∈ prc Set.univ n w <;> simp [Set.indicator, Ful, hx]\n")
r("    Measure.isProbabilityMeasure_map measurable_swap.aemeasurable","    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance")
r("/-- The main estimate:","""lemma int_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

/-- The main estimate:""")
i=s.index("  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,\n    ← integral_add (j1")
j=s.index("  by_cases h : num n w = 0\n")
s=s[:i]+"  refine int_four (fun w => sq_nonneg _) j1 j2 j3 _ fun w => ?_\n"+s[j:]
# model part
old=open('/home/user/open-math-swarm/work/p10/2510_05914_Remark_7_equality_in_122/solution.lean').read()
defs=old[old.index("/-- The probability that the tree at `(j, k)` is burnt"):old.index("/-- Remark 7 of")]
stmt=r'''/-- Open Question, Section 5.2 of V. G. Papanicolaou, "A Probabilistic Model for Forest Fires"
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

'''
s=s.replace("/-- Marks of the arrows",defs+stmt+"/-- Marks of the arrows",1)
ex=old[old.index("/-- Extension by `false`"):old.index("/-- The entries equal to `true` form")]
ex=ex.replace("ker (α β : ℝ)","ker (α β γ : ℝ)").replace("statusProb α β 1","statusProb α β γ")
extfin=old[old.index("lemma ext_fin "):old.index("lemma cnt_int")]
levs=old[old.index("section\nvariable {Ω : Type*} [MeasurableSpace Ω]\n"):old.index("/-! ### The model exists")]
levs=levs.replace("{α β : ℝ} {X","{α β γ : ℝ} {X").replace("IsForestFire P α β 1 X","IsForestFire P α β γ X").replace("ker α β v e","ker α β γ v e").replace("ker α β (lev","ker α β γ (lev").replace("statusProb α β 1","statusProb α β γ")
exi=old[old.index("/-! ### The model exists"):old.index("theorem solution : Statement")]
p3=r'''
/-! ### Transfer to an arbitrary forest fire field -/

'''+ex+extfin+levs+r'''
/-- The law of a mark. -/
noncomputable def mrk (α β γ : ℝ) : Measure Mk :=
  ENNReal.ofReal (α + β - γ) • Measure.dirac (true, true) +
  ENNReal.ofReal (γ - β) • Measure.dirac (true, false) +
  ENNReal.ofReal (γ - α) • Measure.dirac (false, true) +
  ENNReal.ofReal (1 - γ) • Measure.dirac (false, false)

lemma mrk_prob {α β γ : ℝ} (h1 : α ≤ γ) (h2 : β ≤ γ) (h3 : γ ≤ 1) (h4 : γ ≤ α + β) :
    IsProbabilityMeasure (mrk α β γ) := by
  constructor
  simp only [mrk, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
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
    simp only [measureReal_def, mrk, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ht _ _, ht _ _⟩, ht _ _⟩)
      (ht _ _), ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ht _ _, ht _ _⟩) (ht _ _),
      ENNReal.toReal_add (ht _ _) (ht _ _), hd _ _ a1, hd _ _ a2, hd _ _ a3, hd _ _ a4]
  rw [key]
  cases l <;> cases d <;> cases e <;> simp [rul, statusProb, burnProb] <;> ring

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
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [glev]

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
      Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left', C, B, Set.mem_ofPred_eq, funext_iff,
      glev_succ, ext_fin]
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
  exact (measurable_of_countable _).comp (measurable_lev hX n)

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
  have hj : ∀ k ∈ Finset.range (n + 2), ∀ᵐ ω ∂P, lev X n ω = (fun _ => false) →
      X k (n + 1 - k) ω = false := by
    intro k hk
    sorry
  have hj' := (Finset.eventually_all (Finset.range (n + 2))).2 hj
  filter_upwards [hj'] with ω hω h0
  rw [hz] at h0 ⊢
  funext j
  have := hω j (Finset.mem_range.2 j.2) h0
  simp only [lev]; push_cast; exact this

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

'''+exi+r'''/-- The answer to the Open Question is affirmative. -/
theorem solution : Statement := by
  intro α β γ _ _ h1 h2 h3 h4 Ω _ P _ X hX
  obtain ⟨c, hc⟩ := strong hX h1 h2 h3 (by linarith)
  refine ⟨_, hc.tendstoInDistribution fun n => ?_⟩
  exact ((measurable_of_countable (fun k : ℕ => (k : ℝ) / n)).comp (burnt_meas hX n)).aemeasurable

end Swarm
'''
i=s.rindex("\nend Swarm\n"); s=s[:i]+p3
open('a3.lean','w').write(s)
