import Mathlib

namespace Swarm

/-- The eleven vertices `w, u_0, …, u_4, v_0, …, v_4` of the Grötzsch graph
(indices are taken modulo 5). -/
inductive V : Type
  | w : V
  | u : Fin 5 → V
  | v : Fin 5 → V

/-- The four families of edges of the Grötzsch graph, each listed in one direction:
`v_i v_{i+1}`, `u_i v_{i-1}`, `u_i v_{i+1}`, `u_i w`, with `i` modulo 5
(addition and subtraction in `Fin 5` are modulo 5). -/
inductive Arc : V → V → Prop
  | vv (i : Fin 5) : Arc (.v i) (.v (i + 1))
  | uvm (i : Fin 5) : Arc (.u i) (.v (i - 1))
  | uvp (i : Fin 5) : Arc (.u i) (.v (i + 1))
  | uw (i : Fin 5) : Arc (.u i) .w

/-- The Grötzsch graph, a simple graph with 11 vertices and 20 edges. -/
def groetzsch : SimpleGraph V := SimpleGraph.fromRel Arc

/-- A realization `p` of the Grötzsch graph on the line is generic if its eleven coordinates
are algebraically independent over `ℚ`. -/
def Generic (p : V → ℝ) : Prop := AlgebraicIndependent ℚ p

/-- A realization `p` of the Grötzsch graph on the line is universally rigid if every
realization `q` in any Euclidean space `ℝ^D`, `D ≥ 1`, with the same edge lengths
(an equivalent framework) has the same distance between every pair of vertices
(is congruent to `p`). -/
def UniversallyRigid (p : V → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ q : V → EuclideanSpace ℝ (Fin D),
    (∀ x y, groetzsch.Adj x y → dist (q x) (q y) = |p x - p y|) →
      ∀ x y, dist (q x) (q y) = |p x - p y|

/-- The question of Jordán and Nguyen, left open by Dantas e Moura, Jordán and Silverman,
"On generic universal rigidity on the line", arXiv:2305.14027, Section 2: is the Grötzsch graph
generically universally rigid in `ℝ^1`, that is, is every generic realization of it on the line
universally rigid? Below, this statement is disproved. -/
def Statement : Prop := ∀ p : V → ℝ, Generic p → UniversallyRigid p

theorem swap {n : ℕ} {a b : Fin n → ℝ} {c d : ℝ} (h : ∑ k, (a k - b k)^2 = (c - d)^2) :
    ∑ k, (b k - a k)^2 = (d - c)^2 := by
  rw [← neg_sub c d, neg_sq, ← h]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `V` as a finite type. -/
def vEquiv : V ≃ Option (Fin 5 ⊕ Fin 5) where
  toFun | .w => none | .u i => some (.inl i) | .v i => some (.inr i)
  invFun | none => .w | some (.inl i) => .u i | some (.inr i) => .v i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance : Finite V := Finite.of_equiv _ vEquiv.symm

/-- There is some generic realization. -/
theorem exists_generic : ∃ t : V → ℝ, AlgebraicIndependent ℚ t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hc := hs.isAlgebraic
    have h1 : Cardinal.mk (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ≤ Cardinal.aleph0 := by
      have : Countable (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        have : Countable (MvPolynomial s ℚ) := by
          rw [← Cardinal.mk_le_aleph0_iff]
          exact (MvPolynomial.cardinalMk_le_max).trans (by simp)
        exact (AlgHom.rangeRestrict_surjective _).countable
      exact Cardinal.mk_le_aleph0_iff.mpr this
    have h2 := Algebra.IsAlgebraic.cardinalMk_le_max
      (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
    rw [Cardinal.mk_real] at h2
    exact absurd (h2.trans (max_le h1 le_rfl)) (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨e⟩ : Nonempty (V ↪ s) := by
    cases nonempty_fintype V
    exact ⟨(Fintype.equivFin V).toEmbedding.trans
      ((Fin.valEmbedding).trans (Infinite.natEmbedding s))⟩
  exact ⟨fun x => e x, hs.1.comp e e.injective⟩

/-- Rational affine changes of the coordinates keep algebraic independence. -/
theorem generic_affine {t : V → ℝ} (ht : AlgebraicIndependent ℚ t) (r : V → ℚ) {c : ℚ}
    (hc : c ≠ 0) : AlgebraicIndependent ℚ (fun x => (r x : ℝ) + c * t x) := by
  let φ : MvPolynomial V ℚ →ₐ[ℚ] MvPolynomial V ℚ :=
    MvPolynomial.aeval fun x => MvPolynomial.C (r x) + MvPolynomial.C c * MvPolynomial.X x
  let ψ : MvPolynomial V ℚ →ₐ[ℚ] MvPolynomial V ℚ :=
    MvPolynomial.aeval fun x => MvPolynomial.C c⁻¹ * (MvPolynomial.X x - MvPolynomial.C (r x))
  have h1 : ψ.comp φ = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro x
    have : (MvPolynomial.C c * MvPolynomial.C c⁻¹ : MvPolynomial V ℚ) = 1 := by
      rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1]
    simp only [φ, ψ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    linear_combination (MvPolynomial.X x - MvPolynomial.C (r x)) * this
  have h2 : MvPolynomial.aeval (R := ℚ) (fun x => (r x : ℝ) + c * t x)
      = (MvPolynomial.aeval t).comp φ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [φ]
  rw [AlgebraicIndependent, h2, AlgHom.coe_comp]
  refine Function.Injective.comp ht ?_
  intro a b hab
  have := congrArg ψ hab
  simpa only [← AlgHom.comp_apply, h1, AlgHom.id_apply] using this

/-- Generic realizations are dense: there is one in every neighbourhood of a rational point. -/
theorem exists_generic_near (r : V → ℚ) {P : (V → ℝ) → Prop}
    (hP : ∀ᶠ p in nhds (fun x => (r x : ℝ)), P p) : ∃ p, Generic p ∧ P p := by
  obtain ⟨t, ht⟩ := exists_generic
  have h1 : Filter.Tendsto (fun n : ℕ => fun x => (r x : ℝ) + ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) * t x)
      Filter.atTop (nhds (fun x => (r x : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro x
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (t x)
    have h' := h.const_add (r x : ℝ)
    simpa using h'
  obtain ⟨n, hn⟩ := (h1.eventually hP).exists
  exact ⟨_, generic_affine ht r (by positivity), hn⟩

/-- The rational position near which the counterexamples lie. -/
def p0 : V → ℚ
  | .w => -1
  | .u 0 => -3
  | .u 1 => 1
  | .u 2 => -3
  | .u 3 => 5
  | .u 4 => 0
  | .v 0 => -5
  | .v 1 => 3
  | .v 2 => -5
  | .v 3 => 3
  | .v 4 => 0

set_option maxHeartbeats 4000000 in
/-- The explicit second realization in `ℝ^17`, valid for every `p` satisfying seven strict
inequalities; the vertices `w, u_2, u_4, v_3` stay on the line and the others leave it. -/
theorem second_realization (p : V → ℝ)
    (ru0 : 0 < ((p (.u 0) - p .w)^2 - ((0) - p .w)^2) - (1/10)^2 - (1/10)^2)
    (ru1 : 0 < ((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) - (1/10)^2 - (1/10)^2)
    (ru3 : 0 < ((p (.u 3) - p .w)^2 - ((4) - p .w)^2) - (2)^2 - (1/10)^2)
    (rv0 : 0 < ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (1/10)^2 - (((((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) + ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (p (.u 1) - p (.v 0))^2 + ((-1) - (3))^2)/2)/(1/10))^2 - (((((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) + ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (p (.v 4) - p (.v 0))^2 + ((1) - (3))^2)/2)/(1/10))^2)
    (rv1 : 0 < ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (1/10)^2 - (((((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) + ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (p (.v 0) - p (.v 1))^2 + ((3) - (-1))^2)/2)/(1/10))^2 - (((((p (.u 0) - p .w)^2 - ((0) - p .w)^2) + ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (p (.u 0) - p (.v 1))^2 + ((0) - (-1))^2)/2)/(1/10))^2)
    (rv2 : 0 < ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (((((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.v 1) - p (.v 2))^2 + ((-1) - (-3))^2)/2)/(1/10))^2 - (((((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.u 1) - p (.v 2))^2 + ((-1) - (-3))^2)/2)/(1/10))^2 - (((((p (.u 3) - p .w)^2 - ((4) - p .w)^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.u 3) - p (.v 2))^2 + ((4) - (-3))^2)/2)/(2))^2)
    (rv4 : 0 < ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (1/10)^2 - (((((p (.u 0) - p .w)^2 - ((0) - p .w)^2) + ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (p (.u 0) - p (.v 4))^2 + ((0) - (1))^2)/2)/(1/10))^2 - (((((p (.u 3) - p .w)^2 - ((4) - p .w)^2) + ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (p (.u 3) - p (.v 4))^2 + ((4) - (1))^2)/2)/(1/10))^2)
    (hne : (0 - p (.v 3))^2 + ((p (.u 0) - p .w)^2 - ((0) - p .w)^2) ≠ (p (.u 0) - p (.v 3))^2) :
    ¬ UniversallyRigid p := by
  obtain ⟨hu0, ehu0⟩ : ∃ t, t = ((p (.u 0) - p .w)^2 - ((0) - p .w)^2) := ⟨_, rfl⟩
  obtain ⟨hu1, ehu1⟩ : ∃ t, t = ((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) := ⟨_, rfl⟩
  obtain ⟨hu3, ehu3⟩ : ∃ t, t = ((p (.u 3) - p .w)^2 - ((4) - p .w)^2) := ⟨_, rfl⟩
  obtain ⟨hv0, ehv0⟩ : ∃ t, t = ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) := ⟨_, rfl⟩
  obtain ⟨hv1, ehv1⟩ : ∃ t, t = ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) := ⟨_, rfl⟩
  obtain ⟨hv2, ehv2⟩ : ∃ t, t = ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) := ⟨_, rfl⟩
  obtain ⟨hv4, ehv4⟩ : ∃ t, t = ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) := ⟨_, rfl⟩
  obtain ⟨g0, eg0⟩ : ∃ t, t = ((hv0 + hv1 - (p (.v 0) - p (.v 1))^2 + ((3) - (-1))^2)/2) := ⟨_, rfl⟩
  obtain ⟨g1, eg1⟩ : ∃ t, t = ((hu0 + hv4 - (p (.u 0) - p (.v 4))^2 + ((0) - (1))^2)/2) := ⟨_, rfl⟩
  obtain ⟨g2, eg2⟩ : ∃ t, t = ((hu0 + hv1 - (p (.u 0) - p (.v 1))^2 + ((0) - (-1))^2)/2) := ⟨_, rfl⟩
  obtain ⟨g3, eg3⟩ : ∃ t, t = ((hv1 + hv2 - (p (.v 1) - p (.v 2))^2 + ((-1) - (-3))^2)/2) := ⟨_, rfl⟩
  obtain ⟨g4, eg4⟩ : ∃ t, t = ((hu1 + hv0 - (p (.u 1) - p (.v 0))^2 + ((-1) - (3))^2)/2) := ⟨_, rfl⟩
  obtain ⟨g5, eg5⟩ : ∃ t, t = ((hu1 + hv2 - (p (.u 1) - p (.v 2))^2 + ((-1) - (-3))^2)/2) := ⟨_, rfl⟩
  obtain ⟨g6, eg6⟩ : ∃ t, t = ((hu3 + hv2 - (p (.u 3) - p (.v 2))^2 + ((4) - (-3))^2)/2) := ⟨_, rfl⟩
  obtain ⟨g7, eg7⟩ : ∃ t, t = ((hu3 + hv4 - (p (.u 3) - p (.v 4))^2 + ((4) - (1))^2)/2) := ⟨_, rfl⟩
  obtain ⟨g8, eg8⟩ : ∃ t, t = ((hv4 + hv0 - (p (.v 4) - p (.v 0))^2 + ((1) - (3))^2)/2) := ⟨_, rfl⟩
  rw [← ehu0] at ru0
  rw [← ehu1] at ru1
  rw [← ehu3] at ru3
  rw [← ehu1, ← ehv0, ← ehv4] at rv0
  rw [← ehu0, ← ehv0, ← ehv1] at rv1
  rw [← ehu1, ← ehu3, ← ehv1, ← ehv2] at rv2
  rw [← ehu0, ← ehu3, ← ehv4] at rv4
  rw [← eg4, ← eg8] at rv0
  rw [← eg0, ← eg2] at rv1
  rw [← eg3, ← eg5, ← eg6] at rv2
  rw [← eg1, ← eg7] at rv4
  rw [← ehu0] at hne
  obtain ⟨su0, esu0⟩ : ∃ t : ℝ, t^2 = hu0 - (1/10)^2 - (1/10)^2 := ⟨_, Real.sq_sqrt ru0.le⟩
  obtain ⟨su1, esu1⟩ : ∃ t : ℝ, t^2 = hu1 - (1/10)^2 - (1/10)^2 := ⟨_, Real.sq_sqrt ru1.le⟩
  obtain ⟨su3, esu3⟩ : ∃ t : ℝ, t^2 = hu3 - (2)^2 - (1/10)^2 := ⟨_, Real.sq_sqrt ru3.le⟩
  obtain ⟨sv0, esv0⟩ : ∃ t : ℝ, t^2 = hv0 - (1/10)^2 - (g4/(1/10))^2 - (g8/(1/10))^2 := ⟨_, Real.sq_sqrt rv0.le⟩
  obtain ⟨sv1, esv1⟩ : ∃ t : ℝ, t^2 = hv1 - (1/10)^2 - (g0/(1/10))^2 - (g2/(1/10))^2 := ⟨_, Real.sq_sqrt rv1.le⟩
  obtain ⟨sv2, esv2⟩ : ∃ t : ℝ, t^2 = hv2 - (g3/(1/10))^2 - (g5/(1/10))^2 - (g6/(2))^2 := ⟨_, Real.sq_sqrt rv2.le⟩
  obtain ⟨sv4, esv4⟩ : ∃ t : ℝ, t^2 = hv4 - (1/10)^2 - (g1/(1/10))^2 - (g7/(1/10))^2 := ⟨_, Real.sq_sqrt rv4.le⟩
  intro hU
  let f : V → Fin 17 → ℝ := fun x => match x with
    | .w => ![p .w, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | .u 0 => ![0, 0, 1/10, 1/10, 0, 0, 0, 0, 0, 0, su0, 0, 0, 0, 0, 0, 0]
    | .u 1 => ![-1, 0, 0, 0, 0, 1/10, 1/10, 0, 0, 0, 0, su1, 0, 0, 0, 0, 0]
    | .u 2 => ![p (.u 2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | .u 3 => ![4, 0, 0, 0, 0, 0, 0, 2, 1/10, 0, 0, 0, su3, 0, 0, 0, 0]
    | .u 4 => ![p (.u 4), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | .v 0 => ![3, 1/10, 0, 0, 0, g4/(1/10), 0, 0, 0, g8/(1/10), 0, 0, 0, sv0, 0, 0, 0]
    | .v 1 => ![-1, g0/(1/10), 0, g2/(1/10), 1/10, 0, 0, 0, 0, 0, 0, 0, 0, 0, sv1, 0, 0]
    | .v 2 => ![-3, 0, 0, 0, g3/(1/10), 0, g5/(1/10), g6/(2), 0, 0, 0, 0, 0, 0, 0, sv2, 0]
    | .v 3 => ![p (.v 3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | .v 4 => ![1, 0, g1/(1/10), 0, 0, 0, 0, 0, g7/(1/10), 1/10, 0, 0, 0, 0, 0, 0, sv4]
  have key : ∀ x y, (∑ k, (f x k - f y k)^2 = (p x - p y)^2) →
      dist (WithLp.toLp 2 (f x) : EuclideanSpace ℝ (Fin 17)) (WithLp.toLp 2 (f y)) = |p x - p y| := by
    intro x y h
    rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs, ← h]
    simp [Real.dist_eq, sq_abs]
  have e0 : ∑ k, (f (.v 0) k - f (.v 1) k)^2 = (p (.v 0) - p (.v 1))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esv0 + esv1 - 2 * eg0
  have e1 : ∑ k, (f (.u 0) k - f (.v 4) k)^2 = (p (.u 0) - p (.v 4))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu0 + esv4 - 2 * eg1
  have e2 : ∑ k, (f (.u 0) k - f (.v 1) k)^2 = (p (.u 0) - p (.v 1))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu0 + esv1 - 2 * eg2
  have e3 : ∑ k, (f (.u 0) k - f (.w) k)^2 = (p (.u 0) - p .w)^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu0 + ehu0
  have e4 : ∑ k, (f (.v 1) k - f (.v 2) k)^2 = (p (.v 1) - p (.v 2))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esv1 + esv2 - 2 * eg3
  have e5 : ∑ k, (f (.u 1) k - f (.v 0) k)^2 = (p (.u 1) - p (.v 0))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu1 + esv0 - 2 * eg4
  have e6 : ∑ k, (f (.u 1) k - f (.v 2) k)^2 = (p (.u 1) - p (.v 2))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu1 + esv2 - 2 * eg5
  have e7 : ∑ k, (f (.u 1) k - f (.w) k)^2 = (p (.u 1) - p .w)^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu1 + ehu1
  have e8 : ∑ k, (f (.v 2) k - f (.v 3) k)^2 = (p (.v 2) - p (.v 3))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esv2 + ehv2
  have e9 : ∑ k, (f (.u 2) k - f (.v 1) k)^2 = (p (.u 2) - p (.v 1))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esv1 + ehv1
  have e10 : ∑ k, (f (.u 2) k - f (.v 3) k)^2 = (p (.u 2) - p (.v 3))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    ring
  have e11 : ∑ k, (f (.u 2) k - f (.w) k)^2 = (p (.u 2) - p .w)^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    ring
  have e12 : ∑ k, (f (.v 3) k - f (.v 4) k)^2 = (p (.v 3) - p (.v 4))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esv4 + ehv4
  have e13 : ∑ k, (f (.u 3) k - f (.v 2) k)^2 = (p (.u 3) - p (.v 2))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu3 + esv2 - 2 * eg6
  have e14 : ∑ k, (f (.u 3) k - f (.v 4) k)^2 = (p (.u 3) - p (.v 4))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu3 + esv4 - 2 * eg7
  have e15 : ∑ k, (f (.u 3) k - f (.w) k)^2 = (p (.u 3) - p .w)^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esu3 + ehu3
  have e16 : ∑ k, (f (.v 4) k - f (.v 0) k)^2 = (p (.v 4) - p (.v 0))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esv4 + esv0 - 2 * eg8
  have e17 : ∑ k, (f (.u 4) k - f (.v 3) k)^2 = (p (.u 4) - p (.v 3))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    ring
  have e18 : ∑ k, (f (.u 4) k - f (.v 0) k)^2 = (p (.u 4) - p (.v 0))^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    linear_combination esv0 + ehv0
  have e19 : ∑ k, (f (.u 4) k - f (.w) k)^2 = (p (.u 4) - p .w)^2 := by
    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
    ring
  have hq := hU 17 (by norm_num) (fun x => WithLp.toLp 2 (f x)) (by
    intro x y hxy
    apply key
    rcases hxy with ⟨-, h | h⟩
    · cases h
      case vv i => fin_cases i <;> first | exact e0 | exact e4 | exact e8 | exact e12 | exact e16
      case uvm i => fin_cases i <;> first | exact e1 | exact e5 | exact e9 | exact e13 | exact e17
      case uvp i => fin_cases i <;> first | exact e2 | exact e6 | exact e10 | exact e14 | exact e18
      case uw i => fin_cases i <;> first | exact e3 | exact e7 | exact e11 | exact e15 | exact e19
    · cases h
      case vv i => fin_cases i <;> first | exact swap e0 | exact swap e4 | exact swap e8 | exact swap e12 | exact swap e16
      case uvm i => fin_cases i <;> first | exact swap e1 | exact swap e5 | exact swap e9 | exact swap e13 | exact swap e17
      case uvp i => fin_cases i <;> first | exact swap e2 | exact swap e6 | exact swap e10 | exact swap e14 | exact swap e18
      case uw i => fin_cases i <;> first | exact swap e3 | exact swap e7 | exact swap e11 | exact swap e15 | exact swap e19)
  apply hne
  have h1 := hq (.u 0) (.v 3)
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs, Real.sqrt_inj (by positivity) (by positivity)] at h1
  simp only [Real.dist_eq, sq_abs, f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty] at h1
  linear_combination h1 - esu0

theorem solution : ¬ Statement := by
  intro hS
  have hP : ∀ᶠ p in nhds (fun x => (p0 x : ℝ)), ¬ UniversallyRigid p := by
    have ru0 : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), 0 < ((p (.u 0) - p .w)^2 - ((0) - p .w)^2) - (1/10)^2 - (1/10)^2 := by
      have hc : Continuous fun p : V → ℝ => ((p (.u 0) - p .w)^2 - ((0) - p .w)^2) - (1/10)^2 - (1/10)^2 := by fun_prop
      refine hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
      norm_num [p0]
    have ru1 : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), 0 < ((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) - (1/10)^2 - (1/10)^2 := by
      have hc : Continuous fun p : V → ℝ => ((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) - (1/10)^2 - (1/10)^2 := by fun_prop
      refine hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
      norm_num [p0]
    have ru3 : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), 0 < ((p (.u 3) - p .w)^2 - ((4) - p .w)^2) - (2)^2 - (1/10)^2 := by
      have hc : Continuous fun p : V → ℝ => ((p (.u 3) - p .w)^2 - ((4) - p .w)^2) - (2)^2 - (1/10)^2 := by fun_prop
      refine hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
      norm_num [p0]
    have rv0 : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), 0 < ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (1/10)^2 - (((((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) + ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (p (.u 1) - p (.v 0))^2 + ((-1) - (3))^2)/2)/(1/10))^2 - (((((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) + ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (p (.v 4) - p (.v 0))^2 + ((1) - (3))^2)/2)/(1/10))^2 := by
      have hc : Continuous fun p : V → ℝ => ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (1/10)^2 - (((((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) + ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (p (.u 1) - p (.v 0))^2 + ((-1) - (3))^2)/2)/(1/10))^2 - (((((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) + ((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) - (p (.v 4) - p (.v 0))^2 + ((1) - (3))^2)/2)/(1/10))^2 := by fun_prop
      refine hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
      norm_num [p0]
    have rv1 : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), 0 < ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (1/10)^2 - (((((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) + ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (p (.v 0) - p (.v 1))^2 + ((3) - (-1))^2)/2)/(1/10))^2 - (((((p (.u 0) - p .w)^2 - ((0) - p .w)^2) + ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (p (.u 0) - p (.v 1))^2 + ((0) - (-1))^2)/2)/(1/10))^2 := by
      have hc : Continuous fun p : V → ℝ => ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (1/10)^2 - (((((p (.v 0) - p (.u 4))^2 - ((3) - p (.u 4))^2) + ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (p (.v 0) - p (.v 1))^2 + ((3) - (-1))^2)/2)/(1/10))^2 - (((((p (.u 0) - p .w)^2 - ((0) - p .w)^2) + ((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) - (p (.u 0) - p (.v 1))^2 + ((0) - (-1))^2)/2)/(1/10))^2 := by fun_prop
      refine hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
      norm_num [p0]
    have rv2 : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), 0 < ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (((((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.v 1) - p (.v 2))^2 + ((-1) - (-3))^2)/2)/(1/10))^2 - (((((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.u 1) - p (.v 2))^2 + ((-1) - (-3))^2)/2)/(1/10))^2 - (((((p (.u 3) - p .w)^2 - ((4) - p .w)^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.u 3) - p (.v 2))^2 + ((4) - (-3))^2)/2)/(2))^2 := by
      have hc : Continuous fun p : V → ℝ => ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (((((p (.v 1) - p (.u 2))^2 - ((-1) - p (.u 2))^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.v 1) - p (.v 2))^2 + ((-1) - (-3))^2)/2)/(1/10))^2 - (((((p (.u 1) - p .w)^2 - ((-1) - p .w)^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.u 1) - p (.v 2))^2 + ((-1) - (-3))^2)/2)/(1/10))^2 - (((((p (.u 3) - p .w)^2 - ((4) - p .w)^2) + ((p (.v 2) - p (.v 3))^2 - ((-3) - p (.v 3))^2) - (p (.u 3) - p (.v 2))^2 + ((4) - (-3))^2)/2)/(2))^2 := by fun_prop
      refine hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
      norm_num [p0]
    have rv4 : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), 0 < ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (1/10)^2 - (((((p (.u 0) - p .w)^2 - ((0) - p .w)^2) + ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (p (.u 0) - p (.v 4))^2 + ((0) - (1))^2)/2)/(1/10))^2 - (((((p (.u 3) - p .w)^2 - ((4) - p .w)^2) + ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (p (.u 3) - p (.v 4))^2 + ((4) - (1))^2)/2)/(1/10))^2 := by
      have hc : Continuous fun p : V → ℝ => ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (1/10)^2 - (((((p (.u 0) - p .w)^2 - ((0) - p .w)^2) + ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (p (.u 0) - p (.v 4))^2 + ((0) - (1))^2)/2)/(1/10))^2 - (((((p (.u 3) - p .w)^2 - ((4) - p .w)^2) + ((p (.v 4) - p (.v 3))^2 - ((1) - p (.v 3))^2) - (p (.u 3) - p (.v 4))^2 + ((4) - (1))^2)/2)/(1/10))^2 := by fun_prop
      refine hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
      norm_num [p0]
    have hne : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), (0 - p (.v 3))^2 + ((p (.u 0) - p .w)^2 - ((0) - p .w)^2) - (p (.u 0) - p (.v 3))^2 < 0 := by
      have hc : Continuous fun p : V → ℝ => (0 - p (.v 3))^2 + ((p (.u 0) - p .w)^2 - ((0) - p .w)^2) - (p (.u 0) - p (.v 3))^2 := by fun_prop
      refine hc.continuousAt.tendsto.eventually (gt_mem_nhds ?_)
      norm_num [p0]
    filter_upwards [ru0, ru1, ru3, rv0, rv1, rv2, rv4, hne] with p ru0 ru1 ru3 rv0 rv1 rv2 rv4 hne
    exact second_realization p ru0 ru1 ru3 rv0 rv1 rv2 rv4 (fun h => by linarith)
  obtain ⟨p, hg, hp⟩ := exists_generic_near p0 hP
  exact hp (hS p hg)

end Swarm
