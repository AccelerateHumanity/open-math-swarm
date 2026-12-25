
/-- Attainment of the distance to the ball, by a linear map. -/
lemma attain {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    (hi : (interior K).Nonempty) {d : ℝ}
    (hd : d = sInf {l : ℝ | 0 < l ∧ ∃ T : E →L[ℝ] E, (∀ b, ‖b‖ ≤ 1 → T b ∈ K) ∧
      ∀ k ∈ K, ∃ b, ‖b‖ ≤ l ∧ T b = k}) :
    0 < d ∧ ∃ S : E ≃ₗ[ℝ] E, Metric.closedBall (0:E) 1 ⊆ S '' K ∧
      S '' K ⊆ Metric.closedBall (0:E) d := by
  set Λ := {l : ℝ | 0 < l ∧ ∃ T : E →L[ℝ] E, (∀ b, ‖b‖ ≤ 1 → T b ∈ K) ∧
      ∀ k ∈ K, ∃ b, ‖b‖ ≤ l ∧ T b = k} with hΛ
  have h0i : (0:E) ∈ interior K := by
    obtain ⟨x, hx⟩ := hi
    have hx' : -x ∈ K := hs x (interior_subset hx)
    have := hc.combo_interior_self_mem_interior hx hx' (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0:E)
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0i
  have hne : Λ.Nonempty := by
    refine ⟨max 1 ((ρ/2)⁻¹ * R), by positivity, (ρ/2) • ContinuousLinearMap.id ℝ E, ?_, ?_⟩
    · intro b hb
      apply interior_subset
      apply hρK
      simp only [smul_apply, ContinuousLinearMap.id_apply, mem_ball_zero_iff,
        norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
      nlinarith
    · intro k hk
      refine ⟨(ρ/2)⁻¹ • k, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ‖k‖ ≤ R := by simpa using hR hk
        exact le_max_of_le_right (by gcongr)
      · simp only [smul_apply, ContinuousLinearMap.id_apply]
        rw [smul_inv_smul₀ (by positivity)]
  obtain ⟨l, -, hl, hlΛ⟩ := exists_seq_tendsto_sInf hne ⟨0, by rintro x ⟨hx, _⟩; exact hx.le⟩
  rw [← hd] at hl
  choose hlpos T hT1 hT2 using hlΛ
  have hRnn : 0 ≤ R := by
    have := hR (interior_subset h0i)
    simpa using this
  have hcomp : IsCompact {T : E →L[ℝ] E | ∀ b, ‖b‖ ≤ 1 → T b ∈ K} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : {T : E →L[ℝ] E | ∀ b, ‖b‖ ≤ 1 → T b ∈ K} =
          ⋂ b ∈ {b : E | ‖b‖ ≤ 1}, {T : E →L[ℝ] E | T b ∈ K} := by ext; simp
      rw [this]
      exact isClosed_biInter fun b _ => hK.isClosed.preimage (by fun_prop)
    · refine (Metric.isBounded_closedBall (x := (0:E →L[ℝ] E)) (r := R)).subset ?_
      intro T hT
      rw [mem_closedBall_zero_iff]
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hRnn
      intro x hx
      simpa using hR (hT x hx.le)
  obtain ⟨T0, hT0, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := T) hT1
  have hl' := hl.comp hφ.tendsto_atTop
  have hd0 : 0 ≤ d := ge_of_tendsto' hl fun n => (hlpos n).le
  have hsurjK : ∀ k ∈ K, ∃ b, ‖b‖ ≤ d ∧ T0 b = k := by
    intro k hk
    choose b hb1 hb2 using fun n => hT2 n k hk
    obtain ⟨M, hM⟩ := hl'.bddAbove_range
    have hbm : ∀ n, b (φ n) ∈ Metric.closedBall (0:E) M := fun n => by
      rw [mem_closedBall_zero_iff]
      exact (hb1 _).trans (hM ⟨n, rfl⟩)
    obtain ⟨b0, -, ψ, hψ, hb⟩ := (isCompact_closedBall (0:E) M).tendsto_subseq hbm
    refine ⟨b0, le_of_tendsto_of_tendsto' hb.norm (hl'.comp hψ.tendsto_atTop)
      fun n => hb1 _, ?_⟩
    have h1 : Tendsto (fun n => T (φ (ψ n)) (b (φ (ψ n)))) atTop (𝓝 (T0 b0)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto (T0, b0)).comp
        (Filter.Tendsto.prodMk_nhds (hlim.comp hψ.tendsto_atTop) hb)
    have h2 : (fun n => T (φ (ψ n)) (b (φ (ψ n)))) = fun _ => k := by ext1 n; rw [hb2]
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hsurj : Function.Surjective (T0 : E →ₗ[ℝ] E) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨0, interior_mono ?_ h0i⟩
    intro k hk
    obtain ⟨b, -, hb⟩ := hsurjK k hk
    exact ⟨b, hb⟩
  have hinj := LinearMap.injective_iff_surjective.2 hsurj
  let S := LinearEquiv.ofBijective (T0 : E →ₗ[ℝ] E) ⟨hinj, hsurj⟩
  have hS : ∀ x, S x = T0 x := fun x => rfl
  refine ⟨?_, S.symm, ?_, ?_⟩
  · rcases hd0.lt_or_eq with h | h
    · exact h
    exfalso
    have hx : (ρ/2) • (EuclideanSpace.single 0 1 : E) ∈ K := by
      apply interior_subset; apply hρK
      simp [norm_smul, abs_of_pos hρ]; linarith
    obtain ⟨b, hb, hb2⟩ := hsurjK _ hx
    rw [← h] at hb
    have : b = 0 := by simpa using hb
    rw [this, map_zero] at hb2
    have := congrArg (fun v : E => v 0) hb2
    simp at this
    linarith
  · intro b hb
    exact ⟨T0 b, hT0 b (by simpa using hb), by rw [← hS]; simp⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨b, hb, rfl⟩ := hsurjK k hk
    rw [← hS]; simpa using hb

/-- Caratheodory with a fixed number of points. -/
lemma cara {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (hn : Module.finrank ℝ V + 1 ≤ n) {s : Set V} {m : V} (hm : m ∈ convexHull ℝ s) :
    ∃ (w : Fin n → ℝ) (z : Fin n → V), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ s) ∧
      ∑ i, w i • z i = m := by
  classical
  have hne : s.Nonempty := convexHull_nonempty_iff.1 ⟨m, hm⟩
  obtain ⟨s0, hs0⟩ := hne
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have hcard : Fintype.card ι ≤ Fintype.card (Fin n) := by
    simpa using hai.card_le_finrank_succ.trans ((Nat.succ_le_succ (Submodule.finrank_le _)).trans hn)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have key : ∀ {W : Type} [AddCommMonoid W] (f : ι → W) (g : Fin n → W),
      (∀ i, g (e i) = f i) → (∀ j, j ∉ Set.range e → g j = 0) → ∑ j, g j = ∑ i, f i := by
    intro W _ f g h1 h2
    exact (Finset.sum_of_injOn e e.injective.injOn (by simp) (by
      intro j _ hj; exact h2 j (by simpa using hj)) (fun i _ => (h1 i).symm)).symm
  have he := e.injective
  refine ⟨Function.extend e w 0, Function.extend e z (fun _ => s0), ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h; rw [he.extend_apply]; exact (hw i).le
    · rw [Function.extend_apply' _ _ _ h]; simp
  · rw [← hw1]
    apply key
    · intro i; rw [he.extend_apply]
    · intro j hj; rw [Function.extend_apply' _ _ _ hj]; rfl
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h; rw [he.extend_apply]; exact hz ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ h]; exact hs0
  · rw [← hwz]
    apply key
    · intro i; rw [he.extend_apply, he.extend_apply]
    · intro j hj; rw [Function.extend_apply' _ _ _ hj]; simp

lemma hull_compact {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {s : Set V} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  set n := Module.finrank ℝ V + 1 with hn
  have h1 : IsCompact ((stdSimplex ℝ (Fin n)) ×ˢ (Set.univ.pi fun _ : Fin n => s)) :=
    (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hs)
  have h2 : convexHull ℝ s = (fun p : (Fin n → ℝ) × (Fin n → V) => ∑ i, p.1 i • p.2 i) ''
      ((stdSimplex ℝ (Fin n)) ×ˢ (Set.univ.pi fun _ : Fin n => s)) := by
    ext m
    constructor
    · intro hm
      obtain ⟨w, z, hw, hw1, hz, h⟩ := cara hn.ge hm
      exact ⟨(w, z), ⟨⟨hw, hw1⟩, fun i _ => hz i⟩, h⟩
    · rintro ⟨⟨w, z⟩, ⟨⟨hw, hw1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw i) hw1
        fun i _ => subset_convexHull ℝ s (hz i trivial)
  rw [h2]
  exact h1.image (by fun_prop)

/-- the rank one matrix `x xᵀ` -/
def q (x : E) : Fin 3 → Fin 3 → ℝ := fun i j => x i * x j

lemma q_cont : Continuous q := by unfold q; fun_prop

/-- Optimality certificate (Ader): weights and contact points. -/
structure Cert (r : ℝ) (lam : Fin 10 → ℝ) (u : Fin 10 → E) (mu : Fin 10 → ℝ) (x : Fin 10 → E) :
    Prop where
  lam0 : ∀ i, 0 ≤ lam i
  mu0 : ∀ i, 0 ≤ mu i
  lam1 : ∑ i, lam i = 1
  mu1 : ∑ i, mu i = 1
  hu : ∀ i, ‖u i‖ = 1
  hx : ∀ i, ‖x i‖ = r
  hux : ∀ i j, |⟪x j, u i⟫| ≤ 1
  dec : ∀ a b, ∑ j, mu j * (x j a * x j b) = r^2 * ∑ i, lam i * (u i a * u i b)

lemma exists_cert {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall (0:E) 1 ⊆ K) (hR : K ⊆ Metric.closedBall (0:E) r)
    (hopt : ∀ (S : E ≃ₗ[ℝ] E) (ρ : ℝ), 0 < ρ → Metric.closedBall (0:E) 1 ⊆ S '' K →
      S '' K ⊆ Metric.closedBall (0:E) ρ → r ≤ ρ) :
    ∃ lam u mu x, Cert r lam u mu x ∧ (∀ j, x j ∈ K) ∧ ∀ i, ∀ k ∈ K, ⟪k, u i⟫ ≤ 1 := by
  set X := {x ∈ K | ‖x‖ = r} with hX
  set U := {u : E | (∀ k ∈ K, ⟪k, u⟫ ≤ 1) ∧ ‖u‖ = 1} with hU
  have hXc : IsCompact X := hK.inter_right (isClosed_eq continuous_norm continuous_const)
  have hUc : IsCompact U := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : U = (⋂ k ∈ K, {u | ⟪k, u⟫ ≤ 1}) ∩ {u | ‖u‖ = 1} := by ext; simp [hU]
      rw [this]
      exact (isClosed_biInter fun k _ => isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_eq continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0:E)) (r := 1)).subset
        fun u hu => by simpa using hu.2.le
  set C1 := convexHull ℝ ((fun x => (r^2)⁻¹ • q x) '' X)
  set C2 := convexHull ℝ (q '' U)
  by_cases hdis : Disjoint C1 C2
  · exfalso
    have c1 : IsCompact C1 := hull_compact (hXc.image (q_cont.const_smul (r^2)⁻¹))
    have c2 : IsCompact C2 := hull_compact (hUc.image q_cont)
    obtain ⟨f, a, b, h1, hab, h2⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull _ _) c1 (convex_convexHull _ _) c2.isClosed hdis
    let e : Fin 3 → Fin 3 → (Fin 3 → Fin 3 → ℝ) := fun i j => Pi.single i (Pi.single j 1)
    have hf : ∀ x, f (q x) = ∑ i, ∑ j, x i * x j * f (e i j) := by
      intro x
      have : q x = ∑ i, ∑ j, (x i * x j) • e i j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [q, e, Fin.sum_univ_three]
      rw [this]; simp
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => (f (e i j) + f (e j i)) / 2 - if i = j then a else 0
    have hAs : ∀ i j, A i j = A j i := fun i j => by
      simp only [A, eq_comm (a := i) (b := j)]; ring
    let F : E →L[ℝ] E := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
    have hFa : ∀ x i, F x i = ∑ j, A i j * x j := by
      intro x i; simp [F, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hFq : ∀ x, ⟪x, F x⟫ = f (q x) - a * ‖x‖^2 := by
      intro x
      rw [← real_inner_self_eq_norm_sq, inner3, inner3, hf]
      simp only [hFa, Fin.sum_univ_three, A]
      simp; ring
    refine no_improve hK hc hr hB hR hopt F ?_ ?_ ?_
    · intro x y
      rw [inner3, inner3]
      simp only [hFa, Fin.sum_univ_three]
      rw [hAs 1 0, hAs 2 0, hAs 2 1]; ring
    · intro x hx hxr
      have := h1 _ (subset_convexHull ℝ _ ⟨x, ⟨hx, hxr⟩, rfl⟩)
      simp only [map_smul, smul_eq_mul] at this
      rw [inv_mul_lt_iff₀ (by positivity)] at this
      rw [hFq, hxr]; linarith
    · intro u hu hu1
      have := h2 _ (subset_convexHull ℝ _ ⟨u, ⟨hu, hu1⟩, rfl⟩)
      rw [hFq, hu1]; linarith
  · obtain ⟨m, hm1, hm2⟩ := Set.not_disjoint_iff.1 hdis
    have hfr : Module.finrank ℝ (Fin 3 → Fin 3 → ℝ) + 1 ≤ 10 := by
      simp [Module.finrank_pi_fintype]
    obtain ⟨mu, z, hmu0, hmu1, hz, hmz⟩ := cara hfr hm1
    obtain ⟨lam, y, hlam0, hlam1, hy, hly⟩ := cara hfr hm2
    choose x hx hxz using hz
    choose u hu huy using hy
    refine ⟨lam, u, mu, x, ⟨hlam0, hmu0, hlam1, hmu1, fun i => (hu i).2, fun i => (hx i).2,
      ?_, ?_⟩, fun j => (hx j).1, fun i => (hu i).1⟩
    · intro i j
      rw [abs_le]
      have := (hu i).1 _ (hs _ (hx j).1)
      rw [inner_neg_left] at this
      exact ⟨by linarith, (hu i).1 _ (hx j).1⟩
    · intro a b
      have e1 := congrFun (congrFun hmz a) b
      have e2 := congrFun (congrFun hly a) b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hxz, ← huy, q] at e1 e2
      rw [e2, ← e1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp

end Swarm
