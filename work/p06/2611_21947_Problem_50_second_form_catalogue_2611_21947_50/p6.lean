
/-- determinant bounds near the identity: `a` diagonal entry, `b c` the others in the row -/
lemma row_bound {p0 p1 p2 q0 q1 q2 r0 r1 r2 : ℝ} (hp : |p0| + |p1| + |p2| ≤ 1 + 1 / 2000)
    (hq : |q0| + |q1| + |q2| ≤ 1 + 1 / 2000) (hr : |r0| + |r1| + |r2| ≤ 1 + 1 / 2000)
    (p3 : 3 / 4 ≤ p0) (q3 : 3 / 4 ≤ q1) (r3 : 3 / 4 ≤ r2)
    (hD : 1 ≤ p0 * (q1 * r2 - q2 * r1) + p1 * (q2 * r0 - q0 * r2) + p2 * (q0 * r1 - q1 * r0)) :
    |p1| + |p2| ≤ 1 / 400 ∧ |p0 - 1| ≤ 1 / 400 := by
  have aq0 := abs_nonneg q0
  have aq2 := abs_nonneg q2
  have ar0 := abs_nonneg r0
  have ar1 := abs_nonneg r1
  have ap1 := abs_nonneg p1
  have ap2 := abs_nonneg p2
  rw [abs_of_nonneg (by linarith : 0 ≤ p0)] at hp
  rw [abs_of_nonneg (by linarith : 0 ≤ q1)] at hq
  rw [abs_of_nonneg (by linarith : 0 ≤ r2)] at hr
  have m1 : q1 * r2 - q2 * r1 ≤ 1.0011 := by
    have h1 : -(q2 * r1) ≤ |q2| * |r1| := by rw [← abs_mul]; exact neg_le_abs _
    have h2 : q1 * r2 + |q2| * |r1| ≤ (q1 + |q2|) * (r2 + |r1|) := by nlinarith [mul_nonneg aq2 (by linarith : 0 ≤ r2), mul_nonneg (by linarith : 0 ≤ q1) ar1]
    have h3 : (q1 + |q2|) * (r2 + |r1|) ≤ (1 + 1/2000) * (1 + 1/2000) := by
      apply mul_le_mul <;> first | linarith | positivity
    norm_num at h3 ⊢; linarith
  have m2 : |q2 * r0 - q0 * r2| ≤ 0.26 := by
    have h1 : |q2 * r0 - q0 * r2| ≤ |q2| * |r0| + |q0| * r2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ r2)]
    have h2 : |q2| * |r0| + |q0| * r2 ≤ (|q2| + |q0|) * (|r0| + r2) := by nlinarith [mul_nonneg aq2 (by linarith : 0 ≤ r2), mul_nonneg aq0 ar0]
    have h3 : (|q2| + |q0|) * (|r0| + r2) ≤ (1/4 + 1/2000) * (1 + 1/2000) := by
      apply mul_le_mul <;> first | linarith | positivity
    norm_num at h3 ⊢; linarith
  have m3 : |q0 * r1 - q1 * r0| ≤ 0.26 := by
    have h1 : |q0 * r1 - q1 * r0| ≤ |q0| * |r1| + q1 * |r0| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q1)]
    have h2 : |q0| * |r1| + q1 * |r0| ≤ (|q0| + q1) * (|r1| + |r0|) := by nlinarith [mul_nonneg aq0 ar0, mul_nonneg (by linarith : 0 ≤ q1) ar1]
    have h3 : (|q0| + q1) * (|r1| + |r0|) ≤ (1 + 1/2000) * (1/4 + 1/2000) := by
      apply mul_le_mul <;> first | linarith | positivity
    norm_num at h3 ⊢; linarith
  have t1 : p0 * (q1 * r2 - q2 * r1) ≤ p0 * 1.0011 := mul_le_mul_of_nonneg_left m1 (by linarith)
  have t2 : p1 * (q2 * r0 - q0 * r2) ≤ |p1| * 0.26 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left m2 ap1
  have t3 : p2 * (q0 * r1 - q1 * r0) ≤ |p2| * 0.26 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left m3 ap2
  norm_num at t1 t2 t3
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma n1_near {L : Set V} (hL : Body L) (hO : Oct ⊆ L) (hn : ∀ x ∈ L, n1 x ≤ 1 + 1 / 2000) :
    ∃ T : V ≃ₗ[ℝ] V, Oct ⊆ T '' L ∧ T '' L ⊆ Cub ∧ ∀ x ∈ T '' L, n1 x ≤ 1 + 1 / 100 := by
  let Z : Set (V × V × V) := (L ×ˢ (L ×ˢ L)) ∩ {p | 3/4 ≤ p.1 0 ∧ 3/4 ≤ p.2.1 1 ∧ 3/4 ≤ p.2.2 2}
  have hZ : IsCompact Z := by
    apply (hL.comp.prod (hL.comp.prod hL.comp)).inter_right
    have c0 : Continuous fun p : V × V × V => p.1 0 := by fun_prop
    have c1 : Continuous fun p : V × V × V => p.2.1 1 := by fun_prop
    have c2 : Continuous fun p : V × V × V => p.2.2 2 := by fun_prop
    exact (isClosed_le continuous_const c0).inter
      ((isClosed_le continuous_const c1).inter (isClosed_le continuous_const c2))
  have hmem : ((![1,0,0], ![0,1,0], ![0,0,1]) : V × V × V) ∈ Z := by
    refine ⟨⟨hO oct_mem0.1, hO oct_mem0.2.1, hO oct_mem0.2.2⟩, ?_, ?_, ?_⟩ <;> simp <;> norm_num
  obtain ⟨⟨p, q, r⟩, ⟨⟨hp, hq, hr⟩, p3, q3, r3⟩, hmax⟩ := hZ.exists_isMaxOn ⟨_, hmem⟩ cont_tp.continuousOn
  simp only at hp hq hr p3 q3 r3
  have hm : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, 3/4 ≤ a 0 → 3/4 ≤ b 1 → 3/4 ≤ c 2 → tp a b c ≤ tp p q r :=
    fun a ha b hb c hc h1 h2 h3 => hmax (a := (a, b, c)) ⟨⟨ha, hb, hc⟩, h1, h2, h3⟩
  have hD : 1 ≤ tp p q r := by
    rw [← tp_e]
    exact hm _ (hO oct_mem0.1) _ (hO oct_mem0.2.1) _ (hO oct_mem0.2.2) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  have np := hn p hp
  have nq := hn q hq
  have nr := hn r hr
  simp only [n1] at np nq nr
  have bp := row_bound np nq nr p3 q3 r3 (by rw [tp_eq] at hD; linarith)
  have bq := row_bound (p0 := q 1) (p1 := q 2) (p2 := q 0) (q0 := r 1) (q1 := r 2) (q2 := r 0) (r0 := p 1) (r1 := p 2) (r2 := p 0)
    (by linarith) (by linarith) (by linarith) q3 r3 p3 (by rw [tp_eq] at hD; linarith)
  have br := row_bound (p0 := r 2) (p1 := r 0) (p2 := r 1) (q0 := p 2) (q1 := p 0) (q2 := p 1) (r0 := q 2) (r1 := q 0) (r2 := q 1)
    (by linarith) (by linarith) (by linarith) r3 p3 q3 (by rw [tp_eq] at hD; linarith)
  have bd : ∀ y ∈ L, ∀ i, |y i| ≤ 2 := by
    intro y hy i
    have := hn y hy
    simp only [n1] at this
    have h0 := abs_nonneg (y 0)
    have h1 := abs_nonneg (y 1)
    have h2 := abs_nonneg (y 2)
    fin_cases i <;> simp <;> linarith
  -- moving slightly from the maximizer
  have mv : ∀ u ∈ L, ∀ y ∈ L, ∀ i, |u i - 1| ≤ 1 / 400 → (19/20 : ℝ) • u + (1/20 : ℝ) • y ∈ L ∧
      3/4 ≤ ((19/20 : ℝ) • u + (1/20 : ℝ) • y) i := by
    intro u hu y hy i hi
    refine ⟨hL.conv hu hy (by norm_num) (by norm_num) (by norm_num), ?_⟩
    have h1 := abs_le.1 (bd y hy i)
    have h2 := abs_le.1 hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have lin : ∀ u y b c : V, tp ((19/20 : ℝ) • u + (1/20 : ℝ) • y) b c = 19/20 * tp u b c + 1/20 * tp y b c := by
    intro u y b c; simp only [tp_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨T, h1, h2, Tp, Tq, Tr⟩ := normalize hL hp hq hr (by linarith)
    (fun y hy => by
      obtain ⟨a, b⟩ := mv p hp y hy 0 bp.2
      have := hm _ a q hq r hr b q3 r3
      rw [lin] at this; linarith)
    (fun y hy => by
      obtain ⟨a, b⟩ := mv q hq y hy 1 bq.2
      have := hm p hp _ a r hr p3 b r3
      rw [tp_cyc p, lin, ← tp_cyc p q r] at this; linarith)
    (fun y hy => by
      obtain ⟨a, b⟩ := mv r hr y hy 2 br.2
      have := hm p hp q hq _ a p3 q3 b
      rw [← tp_cyc _ p q, lin, tp_cyc r p q] at this; linarith)
  refine ⟨T, h1, h2, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  set z := T y with hz
  have hy' : y = z 0 • p + z 1 • q + z 2 • r := by
    apply T.injective
    simp only [map_add, map_smul, Tp, Tq, Tr, ← hz]
    ext i; fin_cases i <;> simp
  have e0 : z 0 = y 0 - (z 0 * (p 0 - 1) + z 1 * q 0 + z 2 * r 0) := by
    have := congrFun hy' 0; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have e1 : z 1 = y 1 - (z 0 * p 1 + z 1 * (q 1 - 1) + z 2 * r 1) := by
    have := congrFun hy' 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have e2 : z 2 = y 2 - (z 0 * p 2 + z 1 * q 2 + z 2 * (r 2 - 1)) := by
    have := congrFun hy' 2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have tri : ∀ a b c d : ℝ, |a - (b + c + d)| ≤ |a| + (|b| + |c| + |d|) := by
    intro a b c d
    exact (abs_sub _ _).trans (by linarith [abs_add_le (b + c) d, abs_add_le b c])
  have f0 : |z 0| ≤ |y 0| + (|z 0| * |p 0 - 1| + |z 1| * |q 0| + |z 2| * |r 0|) := by
    simp only [← abs_mul]; conv_lhs => rw [e0]
    exact tri _ _ _ _
  have f1 : |z 1| ≤ |y 1| + (|z 0| * |p 1| + |z 1| * |q 1 - 1| + |z 2| * |r 1|) := by
    simp only [← abs_mul]; conv_lhs => rw [e1]
    exact tri _ _ _ _
  have f2 : |z 2| ≤ |y 2| + (|z 0| * |p 2| + |z 1| * |q 2| + |z 2| * |r 2 - 1|) := by
    simp only [← abs_mul]; conv_lhs => rw [e2]
    exact tri _ _ _ _
  have g0 := mul_le_mul_of_nonneg_left (by linarith [bp.1, bp.2] : |p 0 - 1| + |p 1| + |p 2| ≤ 1 / 200) (abs_nonneg (z 0))
  have g1 := mul_le_mul_of_nonneg_left (by linarith [bq.1, bq.2] : |q 0| + |q 1 - 1| + |q 2| ≤ 1 / 200) (abs_nonneg (z 1))
  have g2 := mul_le_mul_of_nonneg_left (by linarith [br.1, br.2] : |r 0| + |r 1| + |r 2 - 1| ≤ 1 / 200) (abs_nonneg (z 2))
  have ny := hn y hy
  simp only [n1] at ny ⊢
  nlinarith

lemma local_oct {L : Set V} (hL : Body L) (h : Adm L Oct (1 + 1 / 2000)) :
    ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / 100 ∧ Adm L Oct (1 + δ) ∧ Adm L Ball (√(3 - δ / 10)) := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨S, a, b, c⟩ := n1_near (hL.image T) (fun x hx => h1 x hx) (by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, e⟩ := h2 y hy
    rw [e, n1_smul, abs_of_nonneg (by norm_num)]
    simp only [Oct, mem_ofPred_eq] at hx
    nlinarith)
  obtain ⟨δ, d0, d1, d2, d3⟩ := local_norm ((hL.image T).image S) a b c
  exact ⟨δ, d0, d1, adm_image T (adm_image S d2), adm_image T (adm_image S d3)⟩

lemma local_cub {K : Set V} (hK : Body K) (h : Adm K Cub (1 + 1 / 2000)) :
    ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / 100 ∧ Adm K Cub (1 + δ) ∧ Adm K Ball (√(3 - δ / 10)) := by
  have h' := adm_pol (by norm_num) h
  rw [pol_cub] at h'
  obtain ⟨δ, d0, d1, d2, d3⟩ := local_oct (pol_body hK) h'
  refine ⟨δ, d0, d1, ?_, ?_⟩
  · have := adm_pol (by linarith) d2
    rwa [pol_pol hK, pol_oct] at this
  · have := adm_pol (Real.sqrt_pos.2 (by linarith)) d3
    rwa [pol_pol hK, pol_ball] at this

lemma core : ∃ C > 0, ∀ K : Set V, Body K → ∀ ε : ℝ, 0 ≤ ε → (∀ l, 0 < l → Adm K Ball l → √3 - ε ≤ l) →
    Adm K Oct (1 + C * ε) ∨ Adm K Cub (1 + C * ε) := by
  obtain ⟨ε0, he0, hext⟩ := near_ext (η := 1 / 2000) (by norm_num)
  refine ⟨40 + 2 / ε0, by positivity, fun K hK ε hε h => ?_⟩
  have hp : 0 ≤ 2 / ε0 * ε := by positivity
  rcases le_or_gt ε0 ε with hc | hc
  · left
    have : 2 ≤ 2 / ε0 * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he0]; linarith
    exact Adm.mono Oct_star (by norm_num) (by linarith) (by linarith) (adm_oct3 hK)
  · have s3 : (0:ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    have s3' : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
    have s2 : √3 ≤ 2 := by nlinarith
    have key : ∀ δ, 0 ≤ δ → δ ≤ 1 / 100 → Adm K Ball (√(3 - δ / 10)) → 1 + δ ≤ 1 + (40 + 2 / ε0) * ε := by
      intro δ d0 d1 hd
      have h1 := h _ (Real.sqrt_pos.2 (by linarith)) hd
      have h15 : (3/2 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
      have h2 : √(3 - δ / 10) ≤ √3 - δ / 40 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      nlinarith
    rcases hext K hK (fun l hl ha => by linarith [h l hl ha]) with h' | h'
    · obtain ⟨δ, d0, d1, d2, d3⟩ := local_oct hK h'
      left
      have := key δ d0 d1 d3
      exact Adm.mono Oct_star (by linarith) this (by linarith) d2
    · obtain ⟨δ, d0, d1, d2, d3⟩ := local_cub hK h'
      right
      have := key δ d0 d1 d3
      exact Adm.mono Cub_star (by linarith) this (by linarith) d2

/-! ### transfer to the statement -/

lemma dBM_le {K : Set (E 3)} (c : E 3) {D : Set V} {l : ℝ} (hl : 0 < l)
    (h : Adm ((fun x => WithLp.ofLp (x - c)) '' K) D l) : dBM K (WithLp.ofLp ⁻¹' D) ≤ l := by
  obtain ⟨T, h1, h2⟩ := h
  refine csInf_le ⟨0, fun l hl => ?_⟩ ?_
  · exact (show 0 < l ∧ _ from hl).1.le
  let e : E 3 ≃ₗ[ℝ] V := WithLp.linearEquiv 2 ℝ V
  let a : E 3 ≃ᵃ[ℝ] E 3 := (AffineEquiv.constVAdd ℝ (E 3) (-c)).trans ((e.trans T).trans e.symm).toAffineEquiv
  have ha : ∀ x, a x = WithLp.toLp 2 (T (WithLp.ofLp (x - c))) := by
    intro x
    have : -c + x = x - c := by abel
    simp only [a, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, this]
    rfl
  refine ⟨hl, a, 0, fun x hx => ?_, ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := h1 _ hx
    exact ⟨y, hy, by rw [ha, hy']⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hx'⟩ := h2 _ ⟨y, hy, rfl⟩
    refine ⟨WithLp.toLp 2 x, hx, ?_⟩
    rw [ha, hx']
    simp [AffineMap.homothety_apply]

theorem solution : Statement := by
  obtain ⟨C, hC, hcore⟩ := core
  refine ⟨C, hC, fun ε hε K hconv hcomp hint hsymm hd => ?_⟩
  obtain ⟨c, hc⟩ := hsymm
  have hball : Metric.closedBall (0 : E 3) 1 = WithLp.ofLp ⁻¹' Ball := by
    ext x
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    simp [Ball, ip, Fin.sum_univ_three, sq]
  have hoct : octahedron 3 = WithLp.ofLp ⁻¹' Oct := by
    ext x; simp [octahedron, Oct, n1, Fin.sum_univ_three]
  have hcub : cube 3 = WithLp.ofLp ⁻¹' Cub := by
    ext x; simp [cube, Cub]
  have hKe : (fun x => WithLp.ofLp (x - c)) '' K = (EuclideanSpace.equiv (Fin 3) ℝ) '' ((Homeomorph.addRight (-c)) '' K) := by
    rw [image_image]
    apply image_congr
    intro x _
    simp [sub_eq_add_neg]
    rfl
  have hcv : Convex ℝ ((fun x => WithLp.ofLp (x - c)) '' K) := by
    rw [hKe]
    refine Convex.linear_image ?_ (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap
    have := hconv.translate (-c)
    convert this using 1
    ext x; simp [add_comm]
  have hcp : IsCompact ((fun x => WithLp.ofLp (x - c)) '' K) := by
    apply hcomp.image
    exact (PiLp.continuous_ofLp 2 _).comp (by fun_prop)
  have hsy : ∀ x ∈ (fun x => WithLp.ofLp (x - c)) '' K, -x ∈ (fun x => WithLp.ofLp (x - c)) '' K := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, hc x hx, ?_⟩
    ext i; simp; ring
  have hin : (interior ((fun x => WithLp.ofLp (x - c)) '' K)).Nonempty := by
    rw [hKe]
    have h1 := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.image_interior ((Homeomorph.addRight (-c)) '' K)
    have h2 := (Homeomorph.addRight (-c)).image_interior K
    have : (EuclideanSpace.equiv (Fin 3) ℝ) '' ((Homeomorph.addRight (-c)) '' K) =
      (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph '' ((Homeomorph.addRight (-c)) '' K) := rfl
    rw [this, ← h1, ← h2]
    exact (hint.image _).image _
  have hbody : Body ((fun x => WithLp.ofLp (x - c)) '' K) := by
    refine ⟨hcv, hcp, hsy, ?_⟩
    obtain ⟨x, hx⟩ := hin
    have hnx : -x ∈ interior ((fun x => WithLp.ofLp (x - c)) '' K) := by
      have h3 : (Homeomorph.neg V) '' ((fun x => WithLp.ofLp (x - c)) '' K) = (fun x => WithLp.ofLp (x - c)) '' K := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; exact hsy z hz
        · intro hy; exact ⟨-y, hsy y hy, by simp⟩
      rw [← h3, ← (Homeomorph.neg V).image_interior]
      exact ⟨x, hx, rfl⟩
    have := hcv.interior hx hnx (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa using this
  have h1 := hcore _ hbody ε hε (fun l hl h => by
    have := dBM_le c hl h
    rw [← hball] at this; linarith)
  have hpos : 0 < 1 + C * ε := by positivity
  rw [hoct, hcub]
  rcases h1 with h | h
  · have := dBM_le c hpos h
    linarith [min_le_left (dBM K (WithLp.ofLp ⁻¹' Oct)) (dBM K (WithLp.ofLp ⁻¹' Cub))]
  · have := dBM_le c hpos h
    linarith [min_le_right (dBM K (WithLp.ofLp ⁻¹' Oct)) (dBM K (WithLp.ofLp ⁻¹' Cub))]
