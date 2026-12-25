import FormalConjectures.ErdosProblems.«1039»

/-!
# Erdős Problem 1039, with constant `log 2`

Some zero `z i` satisfies `ball (z i) (log 2 / n) ⊆ {|p| < 1}`.  The result is not new: the
argument follows the public proofs of Price, Sothanaphan and Bloom as written up by Geng and Qiu
(arXiv:2609.06461, Section 2); Kitamura gave an earlier Lean formalization.  The kernel inequality
is proved here by induction on the number of points instead of by Blaschke products.
-/

namespace Swarm

open Finset ComplexConjugate

/-- Scalar inequality used in the induction step of `kernel`. -/
lemma scalar_step {d s α τ q r : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (hq : 0 ≤ q) (hr : r ≤ 1) (hdα : d = 1 - α ^ 2) (h : τ ^ 2 ≤ q * (1 - r)) :
    (d * s + α * τ) ^ 2 ≤ (d * s ^ 2 + q) * (1 - α ^ 2 * r) := by
  have h1 : 2 * s * α * τ ≤ s ^ 2 * α ^ 2 * (1 - r) + q := by
    have h0 : 0 ≤ s ^ 2 * α ^ 2 * (1 - r) := by
      have : 0 ≤ 1 - r := by linarith
      positivity
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have h2 : s ^ 2 * α ^ 2 * τ ^ 2 ≤ s ^ 2 * α ^ 2 * (q * (1 - r)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    nlinarith [sq_nonneg (s ^ 2 * α ^ 2 * (1 - r) - q)]
  have h2 : α ^ 2 * τ ^ 2 ≤ α ^ 2 * (q * (1 - r)) := mul_le_mul_of_nonneg_left h (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 hd
  have e : 1 - α ^ 2 * r = d + α ^ 2 * (1 - r) := by rw [hdα]; ring
  rw [e]
  nlinarith

lemma one_sub_ne {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 - a * conj b ≠ 0 := by
  intro h
  have h1 : ‖a * conj b‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- Lower bound for the Szegő kernel form. -/
lemma kernel {ι : Type*} [DecidableEq ι] (v : ι → ℂ) (hv : ∀ i, ‖v i‖ < 1) (s : Finset ι) :
    ∀ x : ι → ℂ,
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, x i * conj (x j) / (1 - v i * conj (v j))).re ∧
      ‖∑ i ∈ s, x i‖ ^ 2 ≤
        (∑ i ∈ s, ∑ j ∈ s, x i * conj (x j) / (1 - v i * conj (v j))).re *
          (1 - ∏ i ∈ s, ‖v i‖ ^ 2) := by
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | @insert a s has ih =>
    intro x
    set k : ι → ℂ := fun i => 1 / (1 - v i * conj (v a)) with hk
    set b : ι → ℂ := fun i => (v i - v a) * k i with hb
    set d : ℝ := 1 - ‖v a‖ ^ 2 with hd
    have hd0 : 0 ≤ d := by have := hv a; have := norm_nonneg (v a); simp only [hd]; nlinarith
    have hdc : (d : ℂ) = 1 - v a * conj (v a) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [hd]
    obtain ⟨hq, hT⟩ := ih (fun i => x i * b i)
    set q := (∑ i ∈ s, ∑ j ∈ s, x i * b i * conj (x j * b j) / (1 - v i * conj (v j))).re with hqdef
    set S : ℂ := ∑ i ∈ insert a s, x i * k i with hS
    have hba : b a = 0 := by simp [hb]
    have hterm : ∀ i j, x i * conj (x j) / (1 - v i * conj (v j)) =
        d * ((x i * k i) * conj (x j * k j)) +
          x i * b i * conj (x j * b j) / (1 - v i * conj (v j)) := by
      intro i j
      have h1 := one_sub_ne (hv i) (hv j)
      have h2 := one_sub_ne (hv i) (hv a)
      have h3 := one_sub_ne (hv a) (hv j)
      have h4 : 1 - conj (v j) * v a ≠ 0 := by rwa [mul_comm] at h3
      simp only [hb, hk, hdc, map_mul, map_sub, map_div₀, map_one, Complex.conj_conj]
      field_simp
      ring
    have hQ : (∑ i ∈ insert a s, ∑ j ∈ insert a s,
        x i * conj (x j) / (1 - v i * conj (v j))).re = d * ‖S‖ ^ 2 + q := by
      have e1 : (∑ i ∈ insert a s, ∑ j ∈ insert a s,
          x i * conj (x j) / (1 - v i * conj (v j))) = d * (S * conj S) +
          ∑ i ∈ s, ∑ j ∈ s, x i * b i * conj (x j * b j) / (1 - v i * conj (v j)) := by
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · rw [hS, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
        · rw [Finset.sum_insert has]
          simp [hba, Finset.sum_insert has]
      rw [e1, Complex.add_re, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hsum : ∑ i ∈ insert a s, x i = d * S - conj (v a) * ∑ i ∈ s, x i * b i := by
      have e2 : ∑ i ∈ s, x i * b i = ∑ i ∈ insert a s, x i * b i := by
        rw [Finset.sum_insert has, hba]; simp
      rw [e2, hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h2 : (1 - v i * conj (v a)) * k i = 1 := by
        simp only [hk]
        exact mul_one_div_cancel (one_sub_ne (hv i) (hv a))
      simp only [hb, hdc]
      linear_combination (-(x i)) * h2
    rw [hQ]
    refine ⟨by positivity, ?_⟩
    rw [hsum, Finset.prod_insert has]
    have hr : ∏ i ∈ s, ‖v i‖ ^ 2 ≤ 1 :=
      by
        apply Finset.prod_induction (fun i => ‖v i‖ ^ 2) (fun y => 0 ≤ y ∧ y ≤ 1)
          (fun p q hp hq => ⟨mul_nonneg hp.1 hq.1, mul_le_one₀ hp.2 hq.1 hq.2⟩)
          ⟨zero_le_one, le_refl 1⟩
          (fun i _ => ⟨by positivity, pow_le_one₀ (norm_nonneg _) (hv i).le⟩) |>.2
    refine le_trans ?_ (scalar_step hd0 (norm_nonneg S) (norm_nonneg (v a))
      (norm_nonneg (∑ i ∈ s, x i * b i)) hq hr hd hT)
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hd0]

lemma hasDerivAt_logNorm (c : ℂ) (hc : ‖c‖ ≤ 1) (a : ℝ) (ha0 : 0 ≤ a) (ha : a < 1) :
    HasDerivAt (fun a : ℝ => Real.log ‖1 - (a : ℂ) * c‖) (-(c / (1 - (a : ℂ) * c)).re) a := by
  have hre : 0 < (1 - (a : ℂ) * c).re := by
    have := (Complex.abs_re_le_norm c).trans hc
    have := abs_le.mp this
    simp
    nlinarith
  have h1 : HasDerivAt (fun a : ℝ => 1 - (a : ℂ) * c) (-c) a := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := a)).mul_const c).const_sub 1
    simpa using this
  have h2 := h1.clog_real (Or.inl hre)
  have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a h2
  have h4 : (Complex.reCLM ∘ fun a : ℝ => Complex.log (1 - (a : ℂ) * c)) =
      fun a : ℝ => Real.log ‖1 - (a : ℂ) * c‖ := by
    ext y; simp [Complex.log_re]
  rw [h4] at h3
  convert h3 using 1
  simp [neg_div]

/-- Product bound on the torus. -/
lemma torus {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) (a : ℝ)
    (ha0 : 0 ≤ a) (ha : a < 1) :
    ∏ i, ∏ j, ‖1 - (a : ℂ) * (u i * conj (u j))‖ ≤ (1 - a ^ n) ^ n := by
  have hc : ∀ i j, ‖u i * conj (u j)‖ ≤ 1 := by intro i j; simp [hu]
  have hne : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ i j, 0 < ‖1 - (t : ℂ) * (u i * conj (u j))‖ := by
    intro t h0 h1 i j
    have : ‖(t : ℂ) * (u i * conj (u j))‖ < 1 := by
      simp [hu, abs_of_nonneg h0, h1]
    rw [norm_pos_iff]
    intro h
    rw [← sub_eq_zero.mp h] at this
    simp at this
  have hpow : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 < 1 - t ^ n := by
    intro t h0 h1
    have := pow_lt_one₀ h0 h1 (by omega : n ≠ 0)
    linarith
  set L : ℝ → ℝ := fun t => (∑ i, ∑ j, Real.log ‖1 - (t : ℂ) * (u i * conj (u j))‖) -
    n * Real.log (1 - t ^ n) with hL
  have hder : ∀ t : ℝ, 0 ≤ t → t < 1 → HasDerivAt L
      ((∑ i, ∑ j, -((u i * conj (u j)) / (1 - (t : ℂ) * (u i * conj (u j)))).re) -
        n * (-(n * t ^ (n - 1)) / (1 - t ^ n))) t := by
    intro t h0 h1
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        hasDerivAt_logNorm (u i * conj (u j)) (hc i j) t h0 h1))
    have h3 := (((hasDerivAt_pow n t).const_sub 1).log (hpow t h0 h1).ne').const_mul (n : ℝ)
    exact h2.sub h3
  have hanti : AntitoneOn L (Set.Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · intro t ht; exact (hder t ht.1 ht.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hder t ht.1.le ht.2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      obtain ⟨h0, h1⟩ := ht
      rw [(hder t h0.le h1).deriv]
      have hsq : ((Real.sqrt t : ℝ) : ℂ) * (Real.sqrt t : ℝ) = t := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
      have hK := (kernel (fun i => (Real.sqrt t : ℂ) * u i) (by
        intro i
        rw [norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]
        rw [Real.sqrt_lt' one_pos]; simpa using h1) Finset.univ (fun _ => 1)).2
      have e1 : ∀ i j, (Real.sqrt t : ℂ) * u i * conj ((Real.sqrt t : ℂ) * u j) =
          t * (u i * conj (u j)) := by
        intro i j
        rw [map_mul, Complex.conj_ofReal, ← hsq]; ring
      simp only [e1] at hK
      have e2 : ∀ i, ‖(Real.sqrt t : ℂ) * u i‖ ^ 2 = t := by
        intro i
        rw [norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one,
          Real.sq_sqrt h0.le]
      simp only [e2] at hK
      simp only [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, map_one, Complex.norm_natCast, Complex.re_sum] at hK
      have e3 : ∀ i j, t * -((u i * conj (u j)) / (1 - (t : ℂ) * (u i * conj (u j)))).re =
          1 - (1 / (1 - (t : ℂ) * (u i * conj (u j)))).re := by
        intro i j
        have hz : 1 - (t : ℂ) * (u i * conj (u j)) ≠ 0 := norm_pos_iff.mp (hne t h0.le h1 i j)
        have : (t : ℂ) * -((u i * conj (u j)) / (1 - (t : ℂ) * (u i * conj (u j)))) =
          1 - 1 / (1 - (t : ℂ) * (u i * conj (u j))) := by
          have hh : ∀ c D : ℂ, D ≠ 0 → D = 1 - t * c → (t : ℂ) * -(c / D) = 1 - 1 / D := by
            intro c D h h'
            field_simp
            rw [h']; ring
          exact hh _ _ hz rfl
        have := congrArg Complex.re this
        rw [Complex.re_ofReal_mul] at this
        simpa using this
      have hp := hpow t h0.le h1
      have e4 : t * ((∑ i, ∑ j, -((u i * conj (u j)) / (1 - (t : ℂ) * (u i * conj (u j)))).re) -
        n * (-(n * t ^ (n - 1)) / (1 - t ^ n))) =
          (n : ℝ) ^ 2 / (1 - t ^ n) -
            ∑ i, ∑ j, (1 / (1 - (t : ℂ) * (u i * conj (u j)))).re := by
        rw [mul_sub, Finset.mul_sum]
        simp_rw [Finset.mul_sum, e3, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have : t ^ n = t * t ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
        have hp' := hp.ne'
        rw [this] at hp' ⊢
        field_simp
        ring
      have h5 : (n : ℝ) ^ 2 / (1 - t ^ n) ≤
          ∑ i, ∑ j, (1 / (1 - (t : ℂ) * (u i * conj (u j)))).re := by
        rw [div_le_iff₀ hp]; exact hK
      by_contra hcon
      push Not at hcon
      have := mul_pos h0 hcon
      rw [e4] at this
      linarith
  have h := hanti ⟨le_refl 0, one_pos⟩ ⟨ha0, ha⟩ ha0
  have hL0 : L 0 = 0 := by
    have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
    simp [hL, h0]
  rw [hL0] at h
  have hp1 : 0 < ∏ i, ∏ j, ‖1 - (a : ℂ) * (u i * conj (u j))‖ :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hne a ha0 ha i j
  rw [← Real.log_le_log_iff hp1 (pow_pos (hpow a ha0 ha) n), Real.log_pow,
    Real.log_prod (fun i _ => (Finset.prod_pos fun j _ => hne a ha0 ha i j).ne')]
  have : ∀ i, Real.log (∏ j, ‖1 - (a : ℂ) * (u i * conj (u j))‖) =
      ∑ j, Real.log ‖1 - (a : ℂ) * (u i * conj (u j))‖ :=
    fun i => Real.log_prod (fun j _ => (hne a ha0 ha i j).ne')
  simp_rw [this]
  simp only [hL] at h
  linarith

lemma prod_split {n : ℕ} (k : Fin n) (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∏ i, ∏ j ∈ univ.erase i, F i j =
      (∏ j ∈ univ.erase k, F k j) ^ 2 *
        ∏ i ∈ univ.erase k, ∏ j ∈ (univ.erase i).erase k, F i j := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ k)]
  have : ∀ i ∈ univ.erase k, ∏ j ∈ univ.erase i, F i j =
      F k i * ∏ j ∈ (univ.erase i).erase k, F i j := by
    intro i hi
    rw [hF k i]
    exact (Finset.mul_prod_erase _ _ (by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢; exact fun h => hi h.symm)).symm
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib]
  ring

/-- Product bound on the closed polydisk, by the maximum modulus principle. -/
lemma polydisk {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (ha0 : 0 ≤ a) (ha : a < 1) (s : Finset (Fin n)) :
    ∀ u : Fin n → ℂ, (∀ i, ‖u i‖ ≤ 1) → (∀ i, i ∉ s → ‖u i‖ = 1) →
    ∏ i, ∏ j ∈ univ.erase i, ‖1 - (a : ℂ) * (u i * conj (u j))‖ ≤
      ((1 - a ^ n) / (1 - a)) ^ n := by
  induction s using Finset.induction_on with
  | empty =>
    intro u _ hu
    have hu : ∀ i, ‖u i‖ = 1 := fun i => hu i (Finset.notMem_empty i)
    have h := torus hn u hu a ha0 ha
    have e : ∀ i, ∏ j, ‖1 - (a : ℂ) * (u i * conj (u j))‖ =
        (1 - a) * ∏ j ∈ univ.erase i, ‖1 - (a : ℂ) * (u i * conj (u j))‖ := by
      intro i
      rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
      congr 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      have : (1 : ℂ) - (a : ℂ) * ((1 ^ 2 : ℝ) : ℂ) = ((1 - a : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp_rw [e, Finset.prod_mul_distrib] at h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [div_pow, le_div_iff₀ (pow_pos (by linarith) n)]
    linarith
  | @insert k s hks ih =>
    intro u hu1 hu2
    set g : ℂ → ℂ := fun z => ∏ j ∈ univ.erase k, (1 - (a : ℂ) * (z * conj (u j))) with hg
    have hgd : Differentiable ℂ g := by
      fun_prop
    obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1))
      ⟨0, by simp⟩ (hgd.diffContOnCl)
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have hle : ‖g (u k)‖ ≤ ‖g z‖ := hmax (by
      rw [Metric.isClosed_closedBall.closure_eq]; simpa using hu1 k)
    have h := ih (Function.update u k z) (by
      intro i
      by_cases hi : i = k
      · subst hi; simp [hz]
      · simp [hi, hu1]) (by
      intro i his
      by_cases hi : i = k
      · subst hi; simp [hz]
      · simp only [Function.update_of_ne hi]; exact hu2 i (by simp [hi, his]))
    refine le_trans ?_ h
    have hsymm : ∀ (w : Fin n → ℂ) (i j : Fin n), ‖1 - (a : ℂ) * (w i * conj (w j))‖ =
        ‖1 - (a : ℂ) * (w j * conj (w i))‖ := by
      intro w i j
      rw [← Complex.norm_conj]
      congr 1
      simp [mul_comm]
    rw [prod_split k _ (hsymm u), prod_split k _ (hsymm (Function.update u k z))]
    have e1 : ∏ i ∈ univ.erase k, ∏ j ∈ (univ.erase i).erase k,
        ‖1 - (a : ℂ) * (Function.update u k z i * conj (Function.update u k z j))‖ =
        ∏ i ∈ univ.erase k, ∏ j ∈ (univ.erase i).erase k, ‖1 - (a : ℂ) * (u i * conj (u j))‖ := by
      apply Finset.prod_congr rfl
      intro i hi
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have e2 : ∏ j ∈ univ.erase k,
        ‖1 - (a : ℂ) * (Function.update u k z k * conj (Function.update u k z j))‖ = ‖g z‖ := by
      rw [hg, norm_prod]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.update_self]
    have e3 : ∏ j ∈ univ.erase k, ‖1 - (a : ℂ) * (u k * conj (u j))‖ = ‖g (u k)‖ := by
      rw [hg, norm_prod]
    rw [e1, e2, e3]
    apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2)
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg _

lemma sep_term (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (A : ℝ) (hA : 1 < A) :
    ‖u - v‖ ^ 2 + (A - 1) ^ 2 / A ≤ A * ‖1 - ((A⁻¹ : ℝ) : ℂ) * (u * conj v)‖ ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hu' : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm u; rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg u]
  have hv' : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm v; rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg v]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  have key : A * ((1 - (A⁻¹ * (u.re * v.re - u.im * -v.im) - 0 * (u.re * -v.im + u.im * v.re))) *
      (1 - (A⁻¹ * (u.re * v.re - u.im * -v.im) - 0 * (u.re * -v.im + u.im * v.re))) +
      (0 - (A⁻¹ * (u.re * -v.im + u.im * v.re) + 0 * (u.re * v.re - u.im * -v.im))) *
      (0 - (A⁻¹ * (u.re * -v.im + u.im * v.re) + 0 * (u.re * v.re - u.im * -v.im)))) -
      ((u.re - v.re) * (u.re - v.re) + (u.im - v.im) * (u.im - v.im) + (A - 1) ^ 2 / A) =
      (1 - A⁻¹) * ((1 - (u.re ^ 2 + u.im ^ 2)) + (1 - (v.re ^ 2 + v.im ^ 2))) +
        A⁻¹ * ((1 - (u.re ^ 2 + u.im ^ 2)) * (1 - (v.re ^ 2 + v.im ^ 2))) := by
    field_simp
    ring
  have h1 : 0 ≤ 1 - A⁻¹ := by
    have := inv_le_one_of_one_le₀ hA.le; linarith
  have h2 : 0 ≤ A⁻¹ := by positivity
  have h3 := mul_nonneg h1 (add_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv'))
  have h4 := mul_nonneg h2 (mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv'))
  linarith

lemma prod_const_erase {n : ℕ} (c : ℝ) :
    ∏ i : Fin n, ∏ _j ∈ univ.erase i, c = c ^ (n * (n - 1)) := by
  simp [Finset.prod_const, Finset.card_erase_of_mem, ← pow_mul, mul_comm]

lemma sep {n : ℕ} (hn : 1 ≤ n) (B A : ℝ) (hB : 0 < B) (hA : 1 < A) (y : Fin n → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ B) :
    ∏ i, ∏ j ∈ univ.erase i, (‖y i - y j‖ ^ 2 + B ^ 2 * ((A - 1) ^ 2 / A)) ≤
      (B ^ 2 * A) ^ (n * (n - 1)) * (((1 - A⁻¹ ^ n) / (1 - A⁻¹)) ^ n) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hu : ∀ i, ‖y i / B‖ ≤ 1 := by
    intro i
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le, div_le_one hB]
    exact hy i
  have h := polydisk hn A⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ hA) univ (fun i => y i / B) hu
    (by simp)
  calc _ ≤ ∏ i, ∏ j ∈ univ.erase i, (B ^ 2 * A) *
        ‖1 - ((A⁻¹ : ℝ) : ℂ) * (y i / B * conj (y j / B))‖ ^ 2 := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Finset.prod_nonneg fun j _ => by positivity
        intro i _
        apply Finset.prod_le_prod₀
        · intro j _; positivity
        intro j _
        have h1 := mul_le_mul_of_nonneg_left (sep_term _ _ (hu i) (hu j) A hA) (sq_nonneg B)
        have h2 : ‖y i / B - y j / B‖ = ‖y i - y j‖ / B := by
          rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le]
        rw [h2, mul_add, div_pow, mul_div_cancel₀ _ (by positivity)] at h1
        linarith
    _ = (B ^ 2 * A) ^ (n * (n - 1)) * (∏ i, ∏ j ∈ univ.erase i,
        ‖1 - ((A⁻¹ : ℝ) : ℂ) * (y i / B * conj (y j / B))‖) ^ 2 := by
        rw [← prod_const_erase]
        simp_rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
          norm_nonneg _) h 2

lemma pair_term (z z' w w' : ℂ) (t : ℝ) (ht : 0 < t) (h : ‖w - z‖ ≤ t) (h' : ‖w' - z'‖ ≤ t) :
    (‖w - z'‖ * ‖w' - z‖) ^ 2 ≤ (‖z - z'‖ ^ 2 + 1 ^ 2 * ((1 + t - 1) ^ 2 / (1 + t))) *
      (‖w - w'‖ ^ 2 + (1 + t) ^ 2 * ((1 + t - 1) ^ 2 / (1 + t))) := by
  have e : (w - z') * (w' - z) = (w - z) * (w' - z') - (z - z') * (w - w') := by ring
  have h1 : ‖w - z'‖ * ‖w' - z‖ ≤ ‖z - z'‖ * ‖w - w'‖ + t ^ 2 := by
    rw [← norm_mul, e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul h h' (norm_nonneg _) ht.le
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
  set X := ‖z - z'‖
  set Y := ‖w - w'‖
  have hA : 0 < 1 + t := by linarith
  have : (X ^ 2 + 1 ^ 2 * ((1 + t - 1) ^ 2 / (1 + t))) *
      (Y ^ 2 + (1 + t) ^ 2 * ((1 + t - 1) ^ 2 / (1 + t))) - (X * Y + t ^ 2) ^ 2 =
      t ^ 2 * ((1 + t) * X - Y) ^ 2 / (1 + t) := by
    field_simp
    ring
  have h2 : 0 ≤ t ^ 2 * ((1 + t) * X - Y) ^ 2 / (1 + t) := by positivity
  linarith

/-- Matched product inequality. -/
lemma matched {n : ℕ} (hn : 1 ≤ n) (z w : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (t : ℝ) (ht : 0 < t)
    (hw : ∀ i, ‖w i - z i‖ ≤ t) :
    ∏ i, ∏ j, ‖w i - z j‖ ≤ ((1 + t) ^ n - 1) ^ n := by
  have hA : 1 < 1 + t := by linarith
  have hA0 : 0 < 1 + t := by linarith
  have hwA : ∀ i, ‖w i‖ ≤ 1 + t := by
    intro i
    have : w i = z i + (w i - z i) := by ring
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (hz i) (hw i))
  set P := ∏ i, ∏ j, ‖w i - z j‖ with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg _
  set J := (1 - (1 + t)⁻¹ ^ n) / (1 - (1 + t)⁻¹) with hJ
  have hR0 : 0 ≤ (1 + t) ^ n - 1 := by
    have := one_le_pow₀ hA.le (n := n); linarith
  have e1 : P ^ 2 = (∏ i, ‖w i - z i‖ ^ 2) *
      ∏ i, ∏ j ∈ univ.erase i, ‖w i - z j‖ * ‖w j - z i‖ := by
    have : P ^ 2 = ∏ i, ∏ j, ‖w i - z j‖ * ‖w j - z i‖ := by
      simp_rw [Finset.prod_mul_distrib]
      rw [Finset.prod_comm (f := fun i j => ‖w j - z i‖), ← hP, sq]
    rw [this, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), sq]
  have h4 : P ^ 4 ≤ (((1 + t) ^ n - 1) ^ n) ^ 4 := by
    have e2 : P ^ 4 = (∏ i, ‖w i - z i‖ ^ 2) ^ 2 *
        ∏ i, ∏ j ∈ univ.erase i, (‖w i - z j‖ * ‖w j - z i‖) ^ 2 := by
      have : P ^ 4 = (P ^ 2) ^ 2 := by ring
      rw [this, e1, mul_pow]
      simp_rw [Finset.prod_pow]
    have h5 : ∏ i, ‖w i - z i‖ ^ 2 ≤ (t ^ 2) ^ n := by
      calc _ ≤ ∏ _i : Fin n, t ^ 2 := Finset.prod_le_prod₀ (fun i _ => by positivity)
            (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw i) 2)
        _ = _ := by simp
    have h6 : ∏ i, ∏ j ∈ univ.erase i, (‖w i - z j‖ * ‖w j - z i‖) ^ 2 ≤
        ((1 ^ 2 * (1 + t)) ^ (n * (n - 1)) * (J ^ n) ^ 2) *
          (((1 + t) ^ 2 * (1 + t)) ^ (n * (n - 1)) * (J ^ n) ^ 2) := by
      refine le_trans ?_ (mul_le_mul (sep hn 1 (1 + t) one_pos hA z hz)
        (sep hn (1 + t) (1 + t) hA0 hA w hwA)
        (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by positivity)
        (by positivity))
      rw [← Finset.prod_mul_distrib]
      simp_rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀
      · intro i _; exact Finset.prod_nonneg fun j _ => by positivity
      intro i _
      apply Finset.prod_le_prod₀
      · intro j _; positivity
      intro j _
      exact pair_term _ _ _ _ t ht (hw i) (hw j)
    have e3 : (1 + t) ^ n - 1 = t * (1 + t) ^ (n - 1) * J := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h7 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
      rw [hJ, h7, Nat.add_sub_cancel, inv_pow]
      field_simp
      ring
    rw [e2]
    refine (mul_le_mul (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => by positivity) h5 2) h6
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by positivity)
      (by positivity)).trans (le_of_eq ?_)
    rw [e3]
    simp only [mul_pow, one_pow, one_mul, ← pow_mul]
    ring_nf
  exact le_of_pow_le_pow_left₀ (by norm_num) (pow_nonneg hR0 n) h4

/-- Some disc of radius `log 2 / n` centred at a zero lies in the sublevel set. -/
lemma exists_ball {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ i, Metric.ball (z i) (Real.log 2 / n) ⊆ {w : ℂ | ‖∏ j, (w - z j)‖ < 1} := by
  by_contra hcon
  push Not at hcon
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : 0 < Real.log 2 / n := div_pos (Real.log_pos one_lt_two) hn0
  have : ∀ i, ∃ w : ℂ, ‖w - z i‖ < Real.log 2 / n ∧ 1 ≤ ‖∏ j, (w - z j)‖ := by
    intro i
    obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp (hcon i)
    exact ⟨w, by simpa [dist_eq_norm] using hw1, by simpa using hw2⟩
  choose w hw1 hw2 using this
  obtain ⟨t, ht0, htT, htw⟩ : ∃ t, 0 < t ∧ t < Real.log 2 / n ∧ ∀ i, ‖w i - z i‖ ≤ t := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖w i - z i‖)
    exact ⟨max ‖w i0 - z i0‖ (Real.log 2 / n / 2), lt_max_of_lt_right (by positivity),
      max_lt (hw1 i0) (by linarith), fun i => (hi0 i).trans (le_max_left _ _)⟩
  have h1 := matched hn z w hz t ht0 htw
  have h2 : 1 ≤ ∏ i, ∏ j, ‖w i - z j‖ := by
    calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => by
        have := hw2 i; rwa [norm_prod] at this)
  have h3 : (1 + t) ^ n < 2 := by
    calc (1 + t) ^ n ≤ (Real.exp t) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
      _ = Real.exp (n * t) := (Real.exp_nat_mul t n).symm
      _ < Real.exp (Real.log 2) := by
          apply Real.exp_lt_exp.mpr
          rw [lt_div_iff₀ hn0] at htT
          linarith
      _ = 2 := Real.exp_log two_pos
  have h4 : 0 ≤ (1 + t) ^ n - 1 := by
    have := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + t) (n := n); linarith
  have h5 : ((1 + t) ^ n - 1) ^ n < 1 := pow_lt_one₀ h4 (by linarith) (by omega)
  linarith

lemma bdd {n : ℕ} (z : Fin n → ℂ) (hn : 1 ≤ n) (hz : ∀ i, ‖z i‖ ≤ 1) :
    BddAbove {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}} := by
  refine ⟨3, ?_⟩
  rintro r ⟨c, hc⟩
  by_contra hr
  push Not at hr
  have hsub : ∀ w ∈ Metric.ball c r, ‖w‖ < 2 := by
    intro w hw
    by_contra h
    push Not at h
    have h1 := hc hw
    simp only [Set.mem_ofPred_eq, norm_prod] at h1
    have : (1 : ℝ) ≤ ∏ i, ‖w - z i‖ := by
      calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => by
          have := norm_sub_norm_le w (z i); linarith [hz i])
    linarith
  have h1 := hsub (c + 2.5) (by simp [dist_eq_norm]; norm_num; linarith)
  have h2 := hsub (c - 2.5) (by simp [dist_eq_norm]; norm_num; linarith)
  have h3 : ‖(5 : ℂ)‖ ≤ ‖c + 2.5‖ + ‖c - 2.5‖ := by
    have : (5 : ℂ) = (c + 2.5) - (c - 2.5) := by ring
    rw [this]; exact norm_sub_le _ _
  norm_num at h3 h1 h2
  linarith

theorem solution : type_of% @Erdos1039.erdos_1039 := by
  refine ⟨Real.log 2, Real.log_pos one_lt_two, ?_⟩
  intro n hn z hz
  obtain ⟨i, hi⟩ := exists_ball hn z hz
  exact le_csSup (bdd z hn hz) ⟨z i, hi⟩

end Swarm
