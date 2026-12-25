
lemma sg_abs (t : ℝ) : ∃ b, sg b * t = |t| := by
  rcases le_total 0 t with h | h
  · exact ⟨true, by simp [sg, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sg, abs_of_nonpos h]⟩

lemma sg_mul_abs {b : Bool} {t : ℝ} (h : sg b * t = |t|) : t = |t| * sg b := by
  rw [← h]; linear_combination (-t) * sg_sq b

lemma cube_fin {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (h0 : (0:E) ∈ K) (u : Fin 3 → E)
    (hu : ∀ k ∈ K, ∀ l, |⟪k, u l⟫| ≤ 1) {η : ℝ} (h1 : η < 1)
    (hp : ∀ p : Fin 3 → Bool, ∃ x ∈ K, ∀ k, 1 - η ≤ sg (p k) * ⟪x, u k⟫) :
    ∃ S : E ≃ₗ[ℝ] E, cube ⊆ S '' K ∧ ∀ x ∈ K, ∃ d ∈ cube, S x = (1 - η)⁻¹ • d := by
  have hη : 0 < 1 - η := by linarith
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 fun l => ⟪x, u l⟫
      map_add' := by intro x y; ext l; simp [inner_add_left]
      map_smul' := by intro c x; ext l; simp [inner_smul_left] }
  have hT : ∀ x l, T x l = ⟪x, u l⟫ := fun x l => rfl
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hsub : ∀ y ∈ cube, (1 - η) • y ∈ T '' K := by
    intro y hy
    by_contra hne
    obtain ⟨a, ha, ha1⟩ := sep (hc.linear_image T) (hK.image hTc).isClosed ⟨0, h0, by simp⟩ hne
    choose p hpa using fun l => sg_abs (a l)
    obtain ⟨x, hx, hxp⟩ := hp p
    have h2 := ha _ ⟨x, hx, rfl⟩
    rw [inner3] at h2 ha1
    simp only [hT] at h2
    have e : ∀ l, (1 - η) * |a l| ≤ ⟪x, u l⟫ * a l := by
      intro l
      have h3 := mul_le_mul_of_nonneg_left (hxp l) (abs_nonneg (a l))
      have h4 := sg_mul_abs (hpa l)
      calc _ = |a l| * (1 - η) := mul_comm _ _
        _ ≤ _ := h3
        _ = ⟪x, u l⟫ * (|a l| * sg (p l)) := by ring
        _ = _ := by rw [← h4]
    have e' : ∀ l, ((1 - η) • y) l * a l ≤ (1 - η) * |a l| := by
      intro l
      have h5 : y l * a l ≤ |a l| := by
        calc _ ≤ |y l * a l| := le_abs_self _
          _ = |y l| * |a l| := abs_mul _ _
          _ ≤ 1 * |a l| := by gcongr; exact hy l
          _ = _ := one_mul _
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith
    linarith [e 0, e 1, e 2, e' 0, e' 1, e' 2]
  have hsurj : Function.Surjective T := by
    intro y
    set s := 1 + ∑ l, |y l| with hs
    have hs0 : 0 < s := by positivity
    have hy : s⁻¹ • y ∈ cube := by
      intro l
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs0]
      rw [inv_mul_le_iff₀ hs0]
      have := Finset.single_le_sum (f := fun l => |y l|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ l)
      simp only at this
      linarith
    obtain ⟨x, -, hx⟩ := hsub _ hy
    refine ⟨(s * (1 - η)⁻¹) • x, ?_⟩
    rw [map_smul, hx, smul_smul, smul_smul]
    have : s * (1 - η)⁻¹ * ((1 - η) * s⁻¹) = 1 := by field_simp
    rw [← mul_assoc] at this
    rw [← mul_assoc, this, one_smul]
  let S0 := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let S := S0.trans (LinearEquiv.smulOfNeZero ℝ E (1 - η)⁻¹ (inv_ne_zero hη.ne'))
  have hS : ∀ x, S x = (1 - η)⁻¹ • T x := fun x => rfl
  refine ⟨S, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, h⟩ := hsub y hy
    exact ⟨x, hx, by rw [hS, h, inv_smul_smul₀ hη.ne']⟩
  · intro x hx
    exact ⟨T x, fun l => by rw [hT]; exact hu x hx l, hS x⟩

lemma octa_fin {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (h0 : (0:E) ∈ K)
    (hs : ∀ x ∈ K, -x ∈ K) (x : Fin 3 → E) (hx : ∀ l, x l ∈ K) {η : ℝ} (h1 : η < 1)
    (hp : ∀ p : Fin 3 → Bool, ∃ u : E, (∀ k ∈ K, ⟪k, u⟫ ≤ 1) ∧
      ∀ k, 1 - η ≤ sg (p k) * ⟪x k, u⟫) :
    ∃ S : E ≃ₗ[ℝ] E, octahedron ⊆ S '' K ∧ ∀ y ∈ K, ∃ d ∈ octahedron, S y = (1 - η)⁻¹ • d := by
  have hη : 0 < 1 - η := by linarith
  let T : E →ₗ[ℝ] E :=
    { toFun := fun a => a 0 • x 0 + a 1 • x 1 + a 2 • x 2
      map_add' := by intro a b; simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := by intro c a; simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add,
        RingHom.id_apply] }
  have hT : ∀ a w, ⟪T a, w⟫ = a 0 * ⟪x 0, w⟫ + a 1 * ⟪x 1, w⟫ + a 2 * ⟪x 2, w⟫ := by
    intro a w
    change ⟪a 0 • x 0 + a 1 • x 1 + a 2 • x 2, w⟫ = _
    simp only [inner_add_left, inner_smul_left, conj_trivial]
  have hin : ∀ a ∈ octahedron, T a ∈ K := by
    intro a ha
    by_contra hne
    obtain ⟨w, hw, hw1⟩ := sep hc hK.isClosed h0 hne
    rw [hT] at hw1
    have e : ∀ l, a l * ⟪x l, w⟫ ≤ |a l| := by
      intro l
      have h2 : |⟪x l, w⟫| ≤ 1 := by
        rw [abs_le]
        have := hw _ (hs _ (hx l))
        rw [inner_neg_left] at this
        exact ⟨by linarith, hw _ (hx l)⟩
      calc _ ≤ |a l * ⟪x l, w⟫| := le_abs_self _
        _ = |a l| * |⟪x l, w⟫| := abs_mul _ _
        _ ≤ |a l| * 1 := by gcongr
        _ = _ := mul_one _
    have ha' : ∑ i, |a i| ≤ 1 := ha
    rw [Fin.sum_univ_three] at ha'
    linarith [e 0, e 1, e 2]
  have hlow : ∀ a, ∃ w : E, (∀ k ∈ K, ⟪k, w⟫ ≤ 1) ∧ (1 - η) * ∑ i, |a i| ≤ ⟪T a, w⟫ := by
    intro a
    choose p hpa using fun l => sg_abs (a l)
    obtain ⟨w, hw, hwp⟩ := hp p
    refine ⟨w, hw, ?_⟩
    have e : ∀ l, (1 - η) * |a l| ≤ a l * ⟪x l, w⟫ := by
      intro l
      have h3 := mul_le_mul_of_nonneg_left (hwp l) (abs_nonneg (a l))
      have h4 := sg_mul_abs (hpa l)
      calc _ = |a l| * (1 - η) := mul_comm _ _
        _ ≤ _ := h3
        _ = (|a l| * sg (p l)) * ⟪x l, w⟫ := by ring
        _ = _ := by rw [← h4]
    rw [hT, Fin.sum_univ_three]
    linarith [e 0, e 1, e 2]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨w, -, hw⟩ := hlow a
    rw [ha, inner_zero_left] at hw
    have h2 : ∑ i, |a i| ≤ 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos hη h]
    ext l
    have := Finset.single_le_sum (f := fun l => |a l|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ l)
    have h3 : |a l| ≤ 0 := le_trans this h2
    simpa using h3
  let S0 := LinearEquiv.ofInjectiveEndo T hinj
  have hS0 : ∀ a, S0 a = T a := fun a => rfl
  refine ⟨S0.symm, ?_, ?_⟩
  · intro a ha
    exact ⟨T a, hin a ha, by rw [← hS0]; simp⟩
  · intro y hy
    refine ⟨(1 - η) • S0.symm y, ?_, by rw [inv_smul_smul₀ hη.ne']⟩
    obtain ⟨w, hw, hw2⟩ := hlow (S0.symm y)
    have e : T (S0.symm y) = y := by rw [← hS0]; simp
    rw [e] at hw2
    have h3 := hw y hy
    change ∑ i, |((1 - η) • S0.symm y) i| ≤ 1
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hη, ← Finset.mul_sum]
    linarith

lemma heavy {c ε r l m s : ℝ} (hc : 0 < c) (hl : c < l) (hm : c < m)
    (h : l * (m * (1 - s^2)) ≤ 1 - r^2/3) (hr : 1 - r^2/3 ≤ 2 * ε) (hs : 0 < s) (hs1 : s^2 ≤ 1) :
    1 - 2 * ε / c^2 ≤ s := by
  have h1 : c^2 * (1 - s^2) ≤ 2 * ε := by
    have a : 0 ≤ 1 - s^2 := by linarith
    have b : c * c ≤ l * m := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right b a]
  have h2 : 1 - s^2 ≤ 2 * ε / c^2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : s ≤ 1 := by nlinarith
  nlinarith

/-- The answer to the question is yes, with a linear rate. -/
theorem solution : Statement := by
  obtain ⟨c, hc, hnear⟩ := near_pat
  set e0 := min c (c^2/4) with he0
  have he0p : 0 < e0 := by positivity
  refine ⟨4 / c^2 + 2 / e0, by positivity, ?_⟩
  intro ε hε K ⟨hKc, hKk, hKi⟩ ⟨z, hz⟩ hd
  set K0 : Set E := (fun x => x - z) '' K with hK0
  have k1 : IsCompact K0 := hKk.image (by fun_prop)
  have k2 : Convex ℝ K0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    refine ⟨s • a + t • b, hKc ha hb hs ht hst, ?_⟩
    have : z = s • z + t • z := by rw [← add_smul, hst, one_smul]
    simp only [smul_sub]
    nth_rewrite 1 [this]
    abel
  have k3 : ∀ x ∈ K0, -x ∈ K0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hz x hx, by simp only [two_smul]; abel⟩
  have k4 : (interior K0).Nonempty := by
    have : K0 = (Homeomorph.subRight z) '' K := rfl
    rw [this, ← Homeomorph.image_interior]
    exact hKi.image _
  obtain ⟨hr0, S, hS1, hS2⟩ := attain k1 k2 k3 k4 rfl
  set r := sInf {l : ℝ | 0 < l ∧ ∃ T : E →L[ℝ] E, (∀ b, ‖b‖ ≤ 1 → T b ∈ K0) ∧
      ∀ k ∈ K0, ∃ b, ‖b‖ ≤ l ∧ T b = k} with hrdef
  have hrε : √3 - ε ≤ r := by
    refine hd.trans (bmDist_le S z hr0 hS1 ?_)
    intro x hx
    have := hS2 ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨r⁻¹ • S (x - z), ?_, by rw [smul_inv_smul₀ hr0.ne']⟩
    rw [mem_closedBall_zero_iff] at this ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0]
    simpa using this
  set K1 := S '' K0 with hK1
  have m1 : IsCompact K1 := k1.image (S : E →ₗ[ℝ] E).continuous_of_finiteDimensional
  have m2 : Convex ℝ K1 := k2.linear_image (S : E →ₗ[ℝ] E)
  have m3 : ∀ x ∈ K1, -x ∈ K1 := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, k3 x hx, by simp⟩
  have m0 : (0:E) ∈ K1 := hS1 (by simp)
  have hopt : ∀ (S' : E ≃ₗ[ℝ] E) (ρ : ℝ), 0 < ρ → Metric.closedBall (0:E) 1 ⊆ S' '' K1 →
      S' '' K1 ⊆ Metric.closedBall (0:E) ρ → r ≤ ρ := by
    intro S' ρ hρ h1 h2
    apply csInf_le ⟨0, by rintro x ⟨hx, _⟩; exact hx.le⟩
    refine ⟨hρ, LinearMap.toContinuousLinearMap ((S.trans S').symm : E →ₗ[ℝ] E), ?_, ?_⟩
    · intro b hb
      obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := h1 (mem_closedBall_zero_iff.2 hb)
      rw [← h]; simpa using hk
    · intro k hk
      refine ⟨S' (S k), mem_closedBall_zero_iff.1 (h2 ⟨_, ⟨k, hk, rfl⟩, rfl⟩), by simp⟩
  obtain ⟨lam, u, mu, x, hC, hxK, huK⟩ := exists_cert m1 m2 m3 hr0 hS1 hS2 hopt
  have hr3 := rad_sq_le hC
  have hrs : r ≤ √3 := Real.le_sqrt_of_sq_le hr3
  -- transfer of a linear position of `K1` to `K`
  have trans : ∀ (D : Set E) (l : ℝ), 0 < l → (∃ S' : E ≃ₗ[ℝ] E, D ⊆ S' '' K1 ∧
      ∀ y ∈ K1, ∃ d ∈ D, S' y = l • d) → bmDist K D ≤ l := by
    rintro D l hl ⟨S', h1, h2⟩
    refine bmDist_le (S.trans S') z hl ?_ ?_
    · intro d hd
      obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := h1 hd
      exact ⟨k, hk, h⟩
    · intro x hx
      exact h2 _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  by_cases hsmall : ε < e0
  · have hεc : ε < c := hsmall.trans_le (min_le_left _ _)
    have hεc2 : ε < c^2/4 := hsmall.trans_le (min_le_right _ _)
    have hs3 : √3 ^ 2 = 3 := by norm_num
    have hr2 : 1 - r^2/3 ≤ 2 * ε := by
      have : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    set η := 2 * ε / c^2 with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1/2 := by rw [hη, div_lt_iff₀ (by positivity)]; linarith
    have hinv : (1 - η)⁻¹ ≤ 1 + 4 / c^2 * ε := by
      have : 4 / c^2 * ε = 2 * η := by rw [hη]; ring
      rw [this, inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    have hpos : 0 < (1 - η)⁻¹ := by apply inv_pos.2; linarith
    have hfin : min (bmDist K octahedron) (bmDist K cube) ≤ (1 - η)⁻¹ := by
      rcases hnear r lam u mu x hC (by linarith) with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
      · refine (min_le_right _ _).trans (trans _ _ hpos ?_)
        refine cube_fin m1 m2 m0 (fun k => u (i k)) ?_ (by linarith) ?_
        · intro k hk l
          rw [abs_le]
          have := huK (i l) _ (m3 k hk)
          rw [inner_neg_left] at this
          exact ⟨by linarith, huK _ k hk⟩
        · intro p
          obtain ⟨j, hj, h | h⟩ := hp p
          · refine ⟨x j, hxK j, fun k => ?_⟩
            have e : (sg (p k) * ⟪x j, u (i k)⟫)^2 = ⟪x j, u (i k)⟫^2 := by
              rw [mul_pow, sq (sg _), sg_sq, one_mul]
            exact heavy hc (hi k) hj (by rw [e]; exact pair_le hC _ _) hr2 (h k)
              (by rw [e]; exact sq_le hC _ _)
          · refine ⟨-x j, m3 _ (hxK j), fun k => ?_⟩
            have e : (-(sg (p k) * ⟪x j, u (i k)⟫))^2 = ⟪x j, u (i k)⟫^2 := by
              rw [neg_sq, mul_pow, sq (sg _), sg_sq, one_mul]
            rw [inner_neg_left, mul_neg]
            exact heavy hc (hi k) hj (by rw [e]; exact pair_le hC _ _) hr2 (h k)
              (by rw [e]; exact sq_le hC _ _)
      · refine (min_le_left _ _).trans (trans _ _ hpos ?_)
        refine octa_fin m1 m2 m0 m3 (fun k => x (i k)) (fun k => hxK _) (by linarith) ?_
        intro p
        have sw : ∀ j k, mu (i k) * (lam j * (1 - ⟪x (i k), u j⟫^2)) ≤ 1 - r^2/3 := by
          intro j k
          have := pair_le hC j (i k)
          linarith [show mu (i k) * (lam j * (1 - ⟪x (i k), u j⟫^2)) =
            lam j * (mu (i k) * (1 - ⟪x (i k), u j⟫^2)) by ring]
        obtain ⟨j, hj, h | h⟩ := hp p
        · refine ⟨u j, huK j, fun k => ?_⟩
          have h' := h k
          rw [real_inner_comm] at h'
          have e : (sg (p k) * ⟪x (i k), u j⟫)^2 = ⟪x (i k), u j⟫^2 := by
            rw [mul_pow, sq (sg _), sg_sq, one_mul]
          exact heavy hc (hi k) hj (by rw [e]; exact sw _ _) hr2 h'
            (by rw [e]; exact sq_le hC _ _)
        · refine ⟨-u j, fun k hk => ?_, fun k => ?_⟩
          · have := huK j _ (m3 k hk)
            rwa [inner_neg_left, ← inner_neg_right] at this
          · have h' := h k
            rw [real_inner_comm] at h'
            have e : (-(sg (p k) * ⟪x (i k), u j⟫))^2 = ⟪x (i k), u j⟫^2 := by
              rw [neg_sq, mul_pow, sq (sg _), sg_sq, one_mul]
            rw [inner_neg_right, mul_neg]
            exact heavy hc (hi k) hj (by rw [e]; exact sw _ _) hr2 h'
              (by rw [e]; exact sq_le hC _ _)
    have : 0 ≤ 2 / e0 * ε := by positivity
    rw [add_mul]; linarith
  · push Not at hsmall
    have h3 : bmDist K octahedron ≤ 3 := by
      refine trans _ _ (by norm_num) ⟨LinearEquiv.refl ℝ E, ?_, ?_⟩
      · intro a ha
        have ha' : ∑ i, |a i| ≤ 1 := ha
        have : a ∈ Metric.closedBall (0:E) 1 := by
          rw [mem_closedBall_zero_iff]
          have h2 : ‖a‖^2 ≤ 1 := by
            rw [← real_inner_self_eq_norm_sq, inner3]
            rw [Fin.sum_univ_three] at ha'
            have q0 := abs_nonneg (a 0)
            have q1 := abs_nonneg (a 1)
            have q2 := abs_nonneg (a 2)
            rw [← abs_mul_abs_self (a 0), ← abs_mul_abs_self (a 1), ← abs_mul_abs_self (a 2)]
            nlinarith [mul_nonneg q0 q1, mul_nonneg q0 q2, mul_nonneg q1 q2]
          nlinarith [norm_nonneg a]
        exact ⟨a, hS1 this, rfl⟩
      · intro y hy
        refine ⟨(3:ℝ)⁻¹ • y, ?_, by simp⟩
        have hy1 : ‖y‖ ≤ r := by simpa using hS2 hy
        have hy2 : ‖y‖^2 ≤ 3 := by
          have := norm_nonneg y
          nlinarith
        rw [← real_inner_self_eq_norm_sq, inner3, ← abs_mul_abs_self (y 0),
          ← abs_mul_abs_self (y 1), ← abs_mul_abs_self (y 2)] at hy2
        change ∑ i, |((3:ℝ)⁻¹ • y) i| ≤ 1
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, Fin.sum_univ_three]
        rw [abs_of_pos (by norm_num : (0:ℝ) < 3⁻¹)]
        nlinarith [sq_nonneg (|y 0| - 1), sq_nonneg (|y 1| - 1), sq_nonneg (|y 2| - 1)]
    have h4 : 2 ≤ 2 / e0 * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he0p]; linarith
    have : 0 ≤ 4 / c^2 * ε := by positivity
    rw [add_mul]
    linarith [min_le_left (bmDist K octahedron) (bmDist K cube)]

end Swarm
