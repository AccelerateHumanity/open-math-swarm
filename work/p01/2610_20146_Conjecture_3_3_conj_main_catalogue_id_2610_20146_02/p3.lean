/-! ### Normal forms -/

section Gam

variable {R B ι : Type} [CommRing R] [Ring B] [Fintype ι] [DecidableEq ι] (κ : R →+* B) (y : ι → B)
  (hy : ∀ i j, y i * y j = y j * y i)

/-- Ordered monomials in commuting elements. -/
def monHom (hy : ∀ i j, y i * y j = y j * y i) : (ι → Multiplicative ℕ) →* B :=
  MonoidHom.noncommPiCoprod (fun i => powersHom B (y i)) (by
    intro i j _ a b
    simp only [powersHom_apply]
    exact (show Commute (y i) (y j) from hy i j).pow_pow _ _)

/-- The monomial `y^m`. -/
def mon (m : ι →₀ ℕ) : B := monHom y hy (fun i => Multiplicative.ofAdd (m i))

theorem mon_zero : mon y hy 0 = 1 := (monHom y hy).map_one

theorem mon_add (m m' : ι →₀ ℕ) : mon y hy (m + m') = mon y hy m * mon y hy m' := by
  unfold mon
  rw [← map_mul]
  rfl

theorem mon_single (i : ι) : mon y hy (Finsupp.single i 1) = y i := by
  have h : (fun j => Multiplicative.ofAdd ((Finsupp.single i 1 : ι →₀ ℕ) j)) =
      Pi.mulSingle i (Multiplicative.ofAdd 1) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.mulSingle_eq_of_ne h, Finsupp.single_eq_of_ne h]
  unfold mon
  rw [h]
  refine (MonoidHom.noncommPiCoprod_mulSingle (N := fun _ => Multiplicative ℕ)
    (fun i => powersHom B (y i)) i (Multiplicative.ofAdd 1)).trans ?_
  simp [powersHom_apply]

/-- `∑ r_m Y^m ↦ ∑ κ(r_m) y^m`. -/
def gam : MvPolynomial ι R →+ B where
  toFun q := q.coeff.sum fun m r => κ r * mon y hy m
  map_zero' := by simp
  map_add' p q := by
    change (p.coeff + q.coeff).sum _ = _
    rw [Finsupp.sum_add_index']
    · intro m; simp
    · intro m r s; rw [map_add, add_mul]

theorem gam_monomial (m : ι →₀ ℕ) (r : R) :
    gam κ y hy (MvPolynomial.monomial m r) = κ r * mon y hy m := by
  change (Finsupp.single m r).sum (fun m r => κ r * mon y hy m) = _
  rw [Finsupp.sum_single_index]
  simp

theorem gam_C (r : R) : gam κ y hy (MvPolynomial.C r) = κ r := by
  rw [MvPolynomial.C_apply, gam_monomial, mon_zero, mul_one]

theorem gam_C_mul (r : R) (q : MvPolynomial ι R) :
    gam κ y hy (MvPolynomial.C r * q) = κ r * gam κ y hy q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a => rw [MvPolynomial.C_mul_monomial, gam_monomial, gam_monomial, map_mul, mul_assoc]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]

theorem gam_mul_X (i : ι) (q : MvPolynomial ι R) :
    gam κ y hy (q * MvPolynomial.X i) = gam κ y hy q * y i := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, gam_monomial, gam_monomial, mon_add,
      mon_single, mul_one, mul_assoc]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

theorem y_mul_gam (hR : ∀ i r, ∃ r', y i * κ r = κ r * y i + κ r') (i : ι) (q : MvPolynomial ι R) :
    ∃ q', y i * gam κ y hy q = gam κ y hy q' := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    obtain ⟨r', hr⟩ := hR i a
    refine ⟨MvPolynomial.monomial (Finsupp.single i 1 + m) a + MvPolynomial.monomial m r', ?_⟩
    rw [map_add, gam_monomial, gam_monomial, gam_monomial, ← mul_assoc, hr, add_mul, mon_add,
      mon_single, mul_assoc]
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by rw [map_add, map_add, mul_add, hp, hq]⟩

theorem gam_map {B' : Type} [Ring B'] (f : B →+* B') (hy' : ∀ i j, f (y i) * f (y j) = f (y j) * f (y i))
    (q : MvPolynomial ι R) :
    f (gam κ y hy q) = gam (f.comp κ) (fun i => f (y i)) hy' q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [gam_C, gam_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [gam_mul_X, gam_mul_X, map_mul, hp]

end Gam

/-! ### Linear independence of the operators `f ∂^m w` -/

section Free

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Index set for a basis of `V^*`. -/
abbrev Idx (V : Type) [AddCommGroup V] [Module ℂ V] : Type :=
  Fin (Module.finrank ℂ (Module.Dual ℂ V))

/-- A basis of `V^*`. -/
def bas : Module.Basis (Idx V) ℂ (Module.Dual ℂ V) := Module.finBasis ℂ (Module.Dual ℂ V)

theorem exists_par (i : Idx V) : ∃ v : VF V, ∀ β, v (lin β) = algebraMap ℂ _ (bas.repr β i) := by
  obtain ⟨v, hv⟩ := exists_vf ((Algebra.linearMap ℂ (RatFun V)) ∘ₗ (bas (V := V)).coord i)
  exact ⟨v, fun β => by rw [hv]; rfl⟩

/-- The partial derivatives with respect to the coordinates `bas`. -/
def par (i : Idx V) : VF V := (exists_par i).choose

theorem par_lin (i : Idx V) (β : Module.Dual ℂ V) :
    par i (lin β) = algebraMap ℂ _ (bas.repr β i) := (exists_par i).choose_spec β

theorem vf_eq_sum (v : VF V) : v = ∑ i, v (lin (bas i)) • par i := by
  apply vf_ext_lin
  intro β
  have e : ∀ s : Finset (Idx V), (∑ i ∈ s, v (lin (bas i)) • par i) (lin β) =
      ∑ i ∈ s, v (lin (bas i)) * algebraMap ℂ _ (bas.repr β i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, par_lin, smul_eq_mul]
  rw [e]
  conv_lhs => rw [← bas.sum_repr β]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Derivation.map_smul, Algebra.smul_def, mul_comm]

theorem par_comm (i j : Idx V) (f : RatFun V) : par i (par j f) = par j (par i f) := by
  have : ⁅par i, par j⁆ = (0 : VF V) := by
    apply vf_ext_lin
    intro β
    rw [Derivation.commutator_apply, par_lin, par_lin]
    simp
  have h := DFunLike.congr_fun this f
  rw [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem hv_par_comm (i j : Idx V) : hv (par i) * hv (par j) = hv (par (V := V) j) * hv (par i) := by
  unfold hv
  have e : ∀ a b : Op V, hbar * emb a * (hbar * emb b) = hbar * (hbar * emb (a * b)) := by
    intro a b
    rw [mul_assoc, ← mul_assoc (emb a), ← hbar_comm, map_mul, mul_assoc]
  rw [e, e]
  exact congrArg (fun z => hbar * (hbar * emb z)) (op_ext fun f => par_comm i j f)

/-- Coefficients `ℂ(V)[c][ℏ]`. -/
abbrev Coef (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Type :=
  (RatFun V)[X][X]

/-- `ℂ(V)[c][ℏ]` inside the ambient algebra. -/
def coef : Coef V →+* Amb V :=
  (mapRingHom (mapRingHom mulOp) : (RatFun V)[X][X] →+* (Op V)[X][X])

theorem coef_CC (f : RatFun V) : coef (C (C f)) = fn f := by
  change (Polynomial.map (mapRingHom mulOp) (C (C f)) : (Op V)[X][X]) = C (C (mulOp f))
  simp

theorem coef_C (f : (RatFun V)[X]) : coef (C f) = scal f := by
  change (Polynomial.map (mapRingHom mulOp) (C f) : (Op V)[X][X]) = C (mapRingHom mulOp f)
  simp

theorem coef_X : coef (X : Coef V) = hbar := by
  change (Polynomial.map (mapRingHom mulOp) X : (Op V)[X][X]) = X
  simp

theorem coef_CX : coef (C X : Coef V) = cc := by
  change (Polynomial.map (mapRingHom mulOp) (C X) : (Op V)[X][X]) = C X
  simp

theorem mulOp_injective : Function.Injective (mulOp : RatFun V → Op V) := by
  intro f g h
  have : (show RatFun V →ₗ[ℂ] RatFun V from mulOp f) 1 =
      (show RatFun V →ₗ[ℂ] RatFun V from mulOp g) 1 := by rw [h]
  change f * 1 = g * 1 at this
  simpa using this

theorem coef_injective : Function.Injective (coef : Coef V → Amb V) :=
  Polynomial.map_injective _ (Polynomial.map_injective _ mulOp_injective)

instance : CharZero (RatFun V) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (RatFun V)).injective

/-- `∑ r_m Y^m ↦ ∑ r_m (ℏ∂)^m`. -/
def al : MvPolynomial (Idx V) (Coef V) →+ Amb V := gam coef (fun i => hv (par i)) hv_par_comm

/-- The commutator with a linear form, on symbols. -/
def Nop (β : Module.Dual ℂ V) (q : MvPolynomial (Idx V) (Coef V)) : MvPolynomial (Idx V) (Coef V) :=
  ∑ i, MvPolynomial.C (X * C (C (par i (lin β)))) * MvPolynomial.pderiv i q

theorem Nop_add (β : Module.Dual ℂ V) (p q : MvPolynomial (Idx V) (Coef V)) :
    Nop β (p + q) = Nop β p + Nop β q := by
  simp only [Nop, map_add, mul_add, Finset.sum_add_distrib]

theorem fn_algebraMap (r : ℂ) : fn (algebraMap ℂ (RatFun V) r) = algebraMap ℂ (Amb V) r := by
  unfold fn emb
  change (C (C (mulOp (algebraMap ℂ (RatFun V) r))) : (Op V)[X][X]) = algebraMap ℂ (Op V)[X][X] r
  rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
  congr 2
  refine op_ext fun f => ?_
  change algebraMap ℂ (RatFun V) r * f = r • f
  rw [Algebra.smul_def]

theorem fn_const_comm (r : ℂ) (x : Amb V) :
    fn (algebraMap ℂ _ r) * x = x * fn (algebraMap ℂ _ r) := by
  rw [fn_algebraMap, Algebra.commutes]

set_option maxHeartbeats 1000000 in
theorem al_mul_fn (β : Module.Dual ℂ V) (q : MvPolynomial (Idx V) (Coef V)) :
    al q * fn (lin β) = al (MvPolynomial.C (C (C (lin β))) * q + Nop β q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have : Nop β (MvPolynomial.C a : MvPolynomial (Idx V) (Coef V)) = 0 := by simp [Nop]
    rw [this, add_zero, ← MvPolynomial.C_mul]
    unfold al
    rw [gam_C, gam_C, ← coef_CC, ← map_mul, mul_comm]
  | add p q hp hq =>
    rw [map_add, add_mul, hp, hq, Nop_add, ← map_add]
    exact congrArg al (by ring)
  | mul_X p i hp =>
    have ra : ∀ a p n x d : MvPolynomial (Idx V) (Coef V), (a * p + n) * x + d = a * (p * x) + (n * x + d) := by
      intros; ring
    have h1 : ∀ p : MvPolynomial (Idx V) (Coef V), al (p * MvPolynomial.X i) = al p * hv (par i) :=
      fun p => gam_mul_X _ _ _ _ _
    have h2 : Nop β (p * MvPolynomial.X i) = Nop β p * MvPolynomial.X i +
        MvPolynomial.C (X * C (C (par i (lin β)))) * p := by
      unfold Nop
      simp only [MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm) ?_
      · rw [Finset.sum_eq_single i]
        · rw [MvPolynomial.pderiv_X_self, mul_one]
        · intro j _ hj
          rw [MvPolynomial.pderiv_X_of_ne hj.symm, mul_zero, mul_zero]
        · simp
    have h3 : al (MvPolynomial.C (X * C (C (par i (lin β)))) * p) =
        al p * (hbar * fn (par i (lin β))) := by
      have : al (MvPolynomial.C (X * C (C (par i (lin β)))) * p) =
          coef (X * C (C (par i (lin β)))) * al p := gam_C_mul _ _ _ _ _
      rw [this, map_mul, coef_X, coef_CC, par_lin, mul_assoc, fn_const_comm, ← mul_assoc,
        hbar_comm, mul_assoc]
    rw [h1, mul_assoc, hv_fn, mul_add, ← mul_assoc, hp, h2, ← h3, ← h1, ← map_add]
    exact congrArg al (ra _ _ _ _ _)

/-- `q` has degree `< D`. -/
def LowDeg (D : ℕ) (q : MvPolynomial (Idx V) (Coef V)) : Prop :=
  ∀ m : Idx V →₀ ℕ, D ≤ m.degree → q.coeff m = 0

theorem coeff_Nop (β : Module.Dual ℂ V) (q : MvPolynomial (Idx V) (Coef V)) (m : Idx V →₀ ℕ) :
    (Nop β q).coeff m = ∑ i, X * C (C (par i (lin β))) *
      (q.coeff (m + Finsupp.single i 1) * ((m i : Coef V) + 1)) := by
  unfold Nop
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]

theorem lowDeg_Nop {D : ℕ} (β : Module.Dual ℂ V) {q : MvPolynomial (Idx V) (Coef V)}
    (h : LowDeg (D + 1) q) : LowDeg D (Nop β q) := by
  intro m hm
  rw [coeff_Nop]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul, mul_zero]

theorem lowDeg_zero {q : MvPolynomial (Idx V) (Coef V)} (h : LowDeg 0 q) : q = 0 :=
  MvPolynomial.ext _ _ fun m => by rw [h m (Nat.zero_le _)]; rfl

theorem exists_lowDeg (q : MvPolynomial (Idx V) (Coef V)) : ∃ D, LowDeg D q := by
  refine ⟨q.support.sup Finsupp.degree + 1, fun m hm => ?_⟩
  by_contra h
  have := Finset.le_sup (f := Finsupp.degree) (MvPolynomial.mem_support_iff.mpr h)
  omega

/-- `a + N` is injective for a nonzero constant `a`. -/
theorem scalar_add_Nop_injective (β : Module.Dual ℂ V) (a : RatFun V) (ha : a ≠ 0)
    (q : MvPolynomial (Idx V) (Coef V)) (h : MvPolynomial.C (C (C a)) * q + Nop β q = 0) : q = 0 := by
  have key : ∀ D, LowDeg D q → q = 0 := by
    intro D
    induction D with
    | zero => exact lowDeg_zero
    | succ D ih =>
      intro hD
      apply ih
      intro m hm
      have h0 := congrArg (fun p : MvPolynomial (Idx V) (Coef V) => p.coeff m) h
      have h1 : (MvPolynomial.C (C (C a)) * q).coeff m + (Nop β q).coeff m = 0 := h0
      rw [lowDeg_Nop β hD m hm, add_zero, MvPolynomial.coeff_C_mul] at h1
      rcases mul_eq_zero.mp (h1.trans rfl : C (C a) * q.coeff m = 0) with h2 | h2
      · exact absurd (by simpa using h2) ha
      · exact h2
  obtain ⟨D, hD⟩ := exists_lowDeg q
  exact key D hD

theorem al_injective (q : MvPolynomial (Idx V) (Coef V)) (h : al q = 0) : q = 0 := by
  have key : ∀ D, ∀ q : MvPolynomial (Idx V) (Coef V), LowDeg D q → al q = 0 → q = 0 := by
    intro D
    induction D with
    | zero => exact fun q h _ => lowDeg_zero h
    | succ D ih =>
      intro q hD h
      have h1 : ∀ i, Nop (bas i) q = 0 := by
        intro i
        apply ih _ (lowDeg_Nop _ hD)
        have h2 := al_mul_fn (bas i) q
        have h3 : al (MvPolynomial.C (C (C (lin (bas i)))) * q) = coef _ * al q :=
          gam_C_mul _ _ _ _ _
        rw [map_add, h3, h, zero_mul, mul_zero, zero_add] at h2
        exact h2.symm
      have h2 : q = MvPolynomial.C (q.coeff 0) := by
        refine MvPolynomial.ext _ _ fun m => ?_
        by_cases hm : m = 0
        · subst hm; rw [MvPolynomial.coeff_zero_C]
        · rw [MvPolynomial.coeff_C_of_ne_zero hm]
          obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hm (Finsupp.ext hcon)
          have h3 := coeff_Nop (bas i) q (m - Finsupp.single i 1)
          rw [h1 i, Finset.sum_eq_single i] at h3
          · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)),
              par_lin] at h3
            have h4 := h3.symm.trans (rfl : _ = (0 : Coef V))
            rcases mul_eq_zero.mp h4 with h5 | h5
            · simp at h5
            · rcases mul_eq_zero.mp h5 with h6 | h6
              · exact h6
              · exfalso
                have : (((m - Finsupp.single i 1 : Idx V →₀ ℕ) i + 1 : ℕ) : Coef V) = 0 := by
                  push_cast; exact h6
                exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp this)
          · intro j _ hj
            rw [par_lin]
            simp [Finsupp.single_eq_of_ne hj]
          · simp
      rw [h2] at h
      have h5 : coef (q.coeff 0) = 0 := (gam_C _ _ _ _).symm.trans h
      rw [h2, coef_injective (h5.trans (map_zero coef).symm), map_zero]
  obtain ⟨D, hD⟩ := exists_lowDeg q
  exact key D q hD h

theorem dualAct_injective (w w' : V ≃ₗ[ℂ] V) (h : ∀ β, dualAct w β = dualAct w' β) : w = w' := by
  rw [← inv_inj]
  ext x
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro β
  have := DFunLike.congr_fun (h β) x
  simp only [dualAct, LinearMap.dualMap_apply, LinearEquiv.coe_coe] at this
  rw [map_sub, this, sub_self]

theorem free (W : Subgroup (V ≃ₗ[ℂ] V)) (T : Finset W) :
    ∀ q : W → MvPolynomial (Idx V) (Coef V), ∑ w ∈ T, al (q w) * gr (w : V ≃ₗ[ℂ] V) = 0 →
      ∀ w ∈ T, q w = 0 := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  intro q hq w1 hw1
  by_cases hT : ∃ w0 ∈ T, w0 ≠ w1
  · obtain ⟨w0, hw0, hne⟩ := hT
    obtain ⟨β, hβ⟩ : ∃ β, dualAct (w1 : V ≃ₗ[ℂ] V) β ≠ dualAct (w0 : V ≃ₗ[ℂ] V) β := by
      by_contra hcon
      push Not at hcon
      exact hne (Subtype.ext (dualAct_injective _ _ hcon)).symm
    let lam : W → Module.Dual ℂ V := fun w => dualAct (w : V ≃ₗ[ℂ] V) β
    let M : W → MvPolynomial (Idx V) (Coef V) → MvPolynomial (Idx V) (Coef V) := fun w p =>
      MvPolynomial.C (C (C (lin (lam w) - lin (lam w0)))) * p + Nop (lam w) p
    have step : ∀ q : W → MvPolynomial (Idx V) (Coef V),
        ∑ w ∈ T, al (q w) * gr (w : V ≃ₗ[ℂ] V) = 0 →
        ∑ w ∈ T, al (M w (q w)) * gr (w : V ≃ₗ[ℂ] V) = 0 := by
      intro q hq
      have e : ∀ w ∈ T, al (M w (q w)) * gr (w : V ≃ₗ[ℂ] V) =
          al (q w) * gr (w : V ≃ₗ[ℂ] V) * fn (lin β) -
            fn (lin (lam w0)) * (al (q w) * gr (w : V ≃ₗ[ℂ] V)) := by
        intro w _
        rw [mul_assoc, gr_fn, funAct_lin, ← mul_assoc, al_mul_fn, ← mul_assoc, ← sub_mul]
        congr 1
        have : fn (lin (lam w0)) * al (q w) =
            al (MvPolynomial.C (C (C (lin (lam w0)))) * q w) := by
          rw [← coef_CC]; exact (gam_C_mul _ _ _ _ _).symm
        rw [this, ← map_sub]
        refine congrArg al ?_
        simp only [M, map_sub, sub_mul]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq,
        zero_mul, mul_zero, sub_zero]
    have iter : ∀ n, ∑ w ∈ T, al ((M w)^[n] (q w)) * gr (w : V ≃ₗ[ℂ] V) = 0 := by
      intro n
      induction n with
      | zero => simpa using hq
      | succ n ihn =>
        have := step _ ihn
        simpa only [Function.iterate_succ_apply'] using this
    obtain ⟨D, hD⟩ := exists_lowDeg (q w0)
    have hz : (M w0)^[D] (q w0) = 0 := by
      have : ∀ n ≤ D, LowDeg (D - n) ((M w0)^[n] (q w0)) := by
        intro n
        induction n with
        | zero => intro _; simpa using hD
        | succ n ihn =>
          intro hn
          rw [Function.iterate_succ_apply']
          have e : ∀ p, M w0 p = Nop (lam w0) p := fun p => by simp [M]
          rw [e]
          apply lowDeg_Nop
          have := ihn (by omega)
          rwa [show D - n = D - (n + 1) + 1 by omega] at this
      have := this D le_rfl
      rw [Nat.sub_self] at this
      exact lowDeg_zero this
    have h1 : (M w1)^[D] (q w1) = 0 := by
      apply ih (T.erase w0) (Finset.erase_ssubset hw0) (fun w => (M w)^[D] (q w)) _ w1
        (Finset.mem_erase.mpr ⟨hne.symm, hw1⟩)
      have := iter D
      rw [← Finset.add_sum_erase _ _ hw0, hz, map_zero, zero_mul, zero_add] at this
      exact this
    have ha : lin (lam w1) - lin (lam w0) ≠ (0 : RatFun V) := by
      rw [sub_ne_zero]
      exact fun h => hβ (lin_injective h)
    have : ∀ n, (M w1)^[n] (q w1) = 0 → q w1 = 0 := by
      intro n
      induction n with
      | zero => exact id
      | succ n ihn =>
        intro h
        rw [Function.iterate_succ_apply'] at h
        exact ihn (scalar_add_Nop_injective _ _ ha _ h)
    exact this D h1
  · push Not at hT
    have : T = {w1} := by
      ext w; constructor
      · intro h; simpa using hT w h
      · intro h; rw [Finset.mem_singleton.mp h]; exact hw1
    rw [this, Finset.sum_singleton] at hq
    apply al_injective
    have h2 := congrArg (fun z => z * gr ((w1 : V ≃ₗ[ℂ] V)⁻¹)) hq
    simp only [mul_assoc, ← gr_mul, mul_inv_cancel, gr_one, mul_one, zero_mul] at h2
    exact h2

end Free
