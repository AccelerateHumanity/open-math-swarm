
lemma absorb {K : Set V} (hc : Convex ℝ K) (h1 : ∀ x, ip x x ≤ 1 → x ∈ K) {x y : V} {θ : ℝ} (hθ : 0 < θ)
    (hy : y ∈ K) (hd : dist x y < θ / 2) : ∃ z ∈ K, x = (1 + θ) • z := by
  have hb : θ⁻¹ • (x - y) ∈ K := by
    apply h1
    have hi : ∀ i, |(x - y) i| ≤ θ / 2 := by
      intro i
      have h1 := norm_le_pi_norm (x - y) i
      rw [← dist_eq_norm, Real.norm_eq_abs] at h1
      linarith
    have hsq : ∀ i, (x - y) i * (x - y) i ≤ θ ^ 2 / 4 := by
      intro i; have := abs_le.1 (hi i); nlinarith
    rw [ip_smul, smul_ip]
    have : ip (x - y) (x - y) ≤ θ ^ 2 := by
      simp only [ip]; nlinarith [hsq 0, hsq 1, hsq 2]
    rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)]; linarith
  have h := hc hy hb (by positivity : 0 ≤ 1 / (1 + θ)) (by positivity : 0 ≤ θ / (1 + θ)) (by field_simp)
  refine ⟨_, h, ?_⟩
  rw [smul_add, smul_smul, smul_smul, smul_smul]
  have e1 : (1 + θ) * (1 / (1 + θ)) = 1 := by field_simp
  have e2 : (1 + θ) * (θ / (1 + θ)) * θ⁻¹ = 1 := by field_simp
  rw [e1, e2]; simp

lemma int_of_ball {K : Set V} (h1 : ∀ x, ip x x ≤ 1 → x ∈ K) : (0 : V) ∈ interior K :=
  ball_int h1 (by simp [ip])

/-- compactness -/
lemma limit (K : ℕ → Set V) (hK : ∀ n, Body (K n)) (hB : ∀ n x, ip x x ≤ 1 → x ∈ K n) (ρ : ℕ → ℝ) (R : ℝ)
    (hρ : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ R) (h2 : ∀ n, ∀ x ∈ K n, ip x x ≤ ρ n ^ 2) :
    ∃ (K0 : Set V) (r : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Filter.Tendsto (ρ ∘ φ) Filter.atTop (nhds r) ∧ Body K0 ∧
      (∀ x, ip x x ≤ 1 → x ∈ K0) ∧ (∀ x ∈ K0, ip x x ≤ r ^ 2) ∧
      ∀ θ : ℝ, θ > 0 → ∀ᶠ n in Filter.atTop, (∀ x ∈ K (φ n), ∃ y ∈ K0, x = (1 + θ) • y) ∧
        ∀ x ∈ K0, ∃ y ∈ K (φ n), x = (1 + θ) • y := by
  have hne : ∀ n, (K n).Nonempty := fun n => ⟨0, interior_subset (hK n).int⟩
  let L : ℕ → TopologicalSpace.NonemptyCompacts V := fun n => ⟨⟨K n, (hK n).comp⟩, hne n⟩
  have hcomp : IsCompact ({M : TopologicalSpace.NonemptyCompacts V | (M : Set V) ⊆ {x : V | ip x x ≤ R ^ 2}} ×ˢ Icc 0 R) :=
    (TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_ip_le (R ^ 2))).prod isCompact_Icc
  obtain ⟨⟨M, r⟩, hM, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun n => (L n, ρ n)) (fun n => by
    refine ⟨fun x hx => ?_, hρ n⟩
    have := h2 n x hx
    have := hρ n
    simp only [mem_ofPred_eq]
    nlinarith)
  rw [nhds_prod_eq] at hlim
  have l1 : Filter.Tendsto (fun n => L (φ n)) Filter.atTop (nhds M) := Filter.tendsto_fst.comp hlim
  have l2 : Filter.Tendsto (ρ ∘ φ) Filter.atTop (nhds r) := Filter.tendsto_snd.comp hlim
  have app : ∀ δ > 0, ∀ᶠ n in Filter.atTop, (∀ x ∈ K (φ n), ∃ y ∈ (M : Set V), dist x y < δ) ∧
      ∀ y ∈ (M : Set V), ∃ x ∈ K (φ n), dist x y < δ := by
    intro δ hδ
    filter_upwards [(Metric.tendsto_nhds.1 l1) δ hδ] with n hn
    rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hn
    have fin : Metric.hausdorffEDist ((L (φ n)) : Set V) (M : Set V) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (L (φ n)).nonempty M.nonempty
        (L (φ n)).isCompact.isBounded M.isCompact.isBounded
    exact ⟨fun x hx => Metric.exists_dist_lt_of_hausdorffDist_lt hx hn fin,
      fun y hy => Metric.exists_dist_lt_of_hausdorffDist_lt' hy hn fin⟩
  have memM : ∀ x, (∀ δ > 0, ∃ y ∈ (M : Set V), dist x y < δ) → x ∈ (M : Set V) := by
    intro x hx
    rw [← M.isCompact.isClosed.closure_eq]
    exact Metric.mem_closure_iff.2 hx
  have mball : ∀ x, ip x x ≤ 1 → x ∈ (M : Set V) := by
    intro x hx
    apply memM
    intro δ hδ
    obtain ⟨n, hn, -⟩ := (app δ hδ).exists
    exact hn x (hB _ x hx)
  have mconv : Convex ℝ (M : Set V) := by
    intro x hx y hy a b ha hb hab
    apply memM
    intro δ hδ
    obtain ⟨n, h1, h2⟩ := (app (δ/2) (by positivity)).exists
    obtain ⟨x', hx', dx⟩ := h2 x hx
    obtain ⟨y', hy', dy⟩ := h2 y hy
    obtain ⟨z, hz, dz⟩ := h1 _ ((hK _).conv hx' hy' ha hb hab)
    refine ⟨z, hz, ?_⟩
    have : dist (a • x + b • y) (a • x' + b • y') ≤ a * dist x x' + b * dist y y' := by
      refine (dist_add_add_le _ _ _ _).trans ?_
      rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    rw [dist_comm] at dx dy
    have t := dist_triangle (a • x + b • y) (a • x' + b • y') z
    have : a * dist x x' + b * dist y y' ≤ δ / 2 := by nlinarith
    linarith
  have msymm : ∀ x ∈ (M : Set V), -x ∈ (M : Set V) := by
    intro x hx
    apply memM
    intro δ hδ
    obtain ⟨n, h1, h2⟩ := (app (δ/2) (by positivity)).exists
    obtain ⟨x', hx', dx⟩ := h2 x hx
    obtain ⟨z, hz, dz⟩ := h1 _ ((hK _).symm _ hx')
    refine ⟨z, hz, ?_⟩
    have t := dist_triangle (-x) (-x') z
    rw [dist_neg_neg] at t
    have t2 := dist_comm x x'
    linarith
  have scal : ∀ θ : ℝ, θ > 0 → ∀ᶠ n in Filter.atTop, (∀ x ∈ K (φ n), ∃ y ∈ (M : Set V), x = (1 + θ) • y) ∧
        ∀ x ∈ (M : Set V), ∃ y ∈ K (φ n), x = (1 + θ) • y := by
    intro θ hθ
    filter_upwards [app (θ/2) (by positivity)] with n hn
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, d⟩ := hn.1 x hx
      exact absorb mconv mball hθ hy d
    · obtain ⟨y, hy, d⟩ := hn.2 x hx
      exact absorb (hK _).conv (hB _) hθ hy (by rwa [dist_comm])
  refine ⟨M, r, φ, hφ, l2, ⟨mconv, M.isCompact, msymm, int_of_ball mball⟩, mball, fun x hx => ?_, scal⟩
  have A : ∀ θ : ℝ, θ > 0 → ip x x ≤ (1 + θ) ^ 2 * r ^ 2 := by
    intro θ hθ
    have l3 : Filter.Tendsto (fun n => (1 + θ) ^ 2 * (ρ ∘ φ) n ^ 2) Filter.atTop (nhds ((1 + θ) ^ 2 * r ^ 2)) :=
      (l2.pow 2).const_mul _
    refine ge_of_tendsto l3 ?_
    filter_upwards [scal θ hθ] with n hn
    obtain ⟨y, hy, rfl⟩ := hn.2 x hx
    rw [ip_smul, smul_ip]
    have := h2 _ y hy
    simp only [Function.comp]
    nlinarith [sq_nonneg (1 + θ)]
  have l4 : Filter.Tendsto (fun θ : ℝ => (1 + θ) ^ 2 * r ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds ((1 + 0) ^ 2 * r ^ 2)) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  have := ge_of_tendsto l4 (by filter_upwards [self_mem_nhdsWithin] with θ hθ using A θ hθ)
  simpa using this

lemma adm_close {K M : Set V} {θ : ℝ} (hθ : 0 < θ) (h1 : ∀ x ∈ K, ∃ y ∈ M, x = (1 + θ) • y)
    (h2 : ∀ x ∈ M, ∃ y ∈ K, x = (1 + θ) • y) : Adm K M ((1 + θ) ^ 2) := by
  have h : (1 + θ) ≠ 0 := by positivity
  refine ⟨LinearEquiv.smulOfNeZero ℝ V (1 + θ) h, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, e⟩ := h2 x hx
    exact ⟨y, hy, by simp [e]⟩
  · obtain ⟨x, hx, e⟩ := h1 y hy
    exact ⟨x, hx, by simp [e, smul_smul, sq]⟩

lemma tp_cyc (a b c : V) : tp a b c = tp b c a := by simp only [tp_eq]; ring

lemma cont_tp : Continuous fun p : V × V × V => tp p.1 p.2.1 p.2.2 := by
  simp only [tp_eq]; fun_prop

lemma tp_neg (a b c : V) : tp (-a) b c = - tp a b c := by simp only [tp_eq, Pi.neg_apply]; ring

/-- coordinates with respect to a triple which is maximal in each slot -/
lemma normalize {K : Set V} (hK : Body K) {p q r : V} (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K) (hD : 0 < tp p q r)
    (h1 : ∀ y ∈ K, tp y q r ≤ tp p q r) (h2 : ∀ y ∈ K, tp y r p ≤ tp p q r) (h3 : ∀ y ∈ K, tp y p q ≤ tp p q r) :
    ∃ T : V ≃ₗ[ℝ] V, Oct ⊆ T '' K ∧ T '' K ⊆ Cub ∧ T p = ![1,0,0] ∧ T q = ![0,1,0] ∧ T r = ![0,0,1] := by
  set d := tp p q r with hd
  let T0 := rows (d⁻¹ • cr q r) (d⁻¹ • cr r p) (d⁻¹ • cr p q)
  have hT : ∀ x, T0 x = ![d⁻¹ * tp x q r, d⁻¹ * tp x r p, d⁻¹ * tp x p q] := by
    intro x; simp only [T0, rows, LinearMap.coe_mk, AddHom.coe_mk, smul_ip, tp, ip_comm x]
  have z : ∀ a b : V, tp a a b = 0 := fun a b => by simp only [tp_eq]; ring
  have z' : ∀ a b : V, tp a b a = 0 := fun a b => by simp only [tp_eq]; ring
  have c1 : tp q r p = d := (tp_cyc p q r).symm
  have c2 : tp r p q = d := by rw [hd, tp_cyc p q r, tp_cyc q r p]
  have Tp : T0 p = ![1,0,0] := by rw [hT, z', z, ← hd, inv_mul_cancel₀ hD.ne']; simp
  have Tq : T0 q = ![0,1,0] := by rw [hT, z', z, c1, inv_mul_cancel₀ hD.ne']; simp
  have Tr : T0 r = ![0,0,1] := by rw [hT, z', z, c2, inv_mul_cancel₀ hD.ne']; simp
  have hs : Function.Surjective T0 := by
    intro x
    refine ⟨x 0 • p + x 1 • q + x 2 • r, ?_⟩
    simp only [map_add, map_smul, Tp, Tq, Tr]
    ext i; fin_cases i <;> simp
  refine ⟨LinearEquiv.ofBijective T0 ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩, ?_, ?_, Tp, Tq, Tr⟩
  · apply oct_sub (hK.conv.linear_image T0)
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hK.symm x hx, by simp⟩
    · exact ⟨p, hp, Tp⟩
    · exact ⟨q, hq, Tq⟩
    · exact ⟨r, hr, Tr⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hb : ∀ t : ℝ, t ≤ d → -t ≤ d → |d⁻¹ * t| ≤ 1 := by
      intro t h h'
      rw [abs_mul, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD, mul_one]
      exact abs_le.2 ⟨by linarith, h⟩
    have hy' := hK.symm y hy
    intro i
    change |T0 y i| ≤ 1
    rw [hT]
    fin_cases i
    · exact hb _ (h1 y hy) (by rw [← tp_neg]; exact h1 _ hy')
    · exact hb _ (h2 y hy) (by rw [← tp_neg]; exact h2 _ hy')
    · exact hb _ (h3 y hy) (by rw [← tp_neg]; exact h3 _ hy')

lemma tp_e : tp ![1,0,0] ![0,1,0] ![0,0,1] = 1 := by simp [tp_eq]

lemma small_mem {K : Set V} (h : (0 : V) ∈ interior K) : ∃ s > 0, ∀ x, ip x x ≤ s ^ 2 → x ∈ K := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
  refine ⟨ε / 2, by positivity, fun x hx => h ?_⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro i
  rw [Real.norm_eq_abs]
  have hi : x i ^ 2 ≤ ip x x := by
    simp only [ip]
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  have := abs_le_of_sq_le_sq (hi.trans hx) (by positivity)
  linarith

/-- Auerbach's lemma -/
lemma auerbach {K : Set V} (hK : Body K) : ∃ T : V ≃ₗ[ℝ] V, Oct ⊆ T '' K ∧ T '' K ⊆ Cub := by
  obtain ⟨s, hs, hsK⟩ := small_mem hK.int
  have h0 : s • (![1,0,0] : V) ∈ K := hsK _ (by simp [ip, sq])
  have h1 : s • (![0,1,0] : V) ∈ K := hsK _ (by simp [ip, sq])
  have h2 : s • (![0,0,1] : V) ∈ K := hsK _ (by simp [ip, sq])
  obtain ⟨⟨p, q, r⟩, ⟨hp, hq, hr⟩, hmax⟩ := (hK.comp.prod (hK.comp.prod hK.comp)).exists_isMaxOn
    ⟨(_, _, _), h0, h1, h2⟩ cont_tp.continuousOn
  have hm : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, tp a b c ≤ tp p q r := fun a ha b hb c hc => hmax (a := (a, b, c)) ⟨ha, hb, hc⟩
  have hD : 0 < tp p q r := by
    refine lt_of_lt_of_le ?_ (hm _ h0 _ h1 _ h2)
    simp [tp_eq]; positivity
  obtain ⟨T, a, b, -⟩ := normalize hK hp hq hr hD (fun y hy => hm y hy q hq r hr)
    (fun y hy => by rw [← tp_cyc p y r]; exact hm p hp y hy r hr)
    (fun y hy => by rw [tp_cyc y p q]; exact hm p hp q hq y hy)
  exact ⟨T, a, b⟩

lemma adm_oct3 {K : Set V} (hK : Body K) : Adm K Oct 3 := by
  obtain ⟨T, h1, h2⟩ := auerbach hK
  refine ⟨T, fun x hx => h1 hx, fun y hy => ⟨(3:ℝ)⁻¹ • T y, ?_, by simp [smul_smul]⟩⟩
  have := h2 ⟨y, hy, rfl⟩
  simp only [Oct, mem_ofPred_eq, n1_smul]
  have h0 := this 0
  have h1 := this 1
  have h2 := this 2
  simp only [n1]; rw [abs_of_pos (by norm_num : (0:ℝ) < 3⁻¹)]; linarith

lemma adm_oct_ball : Adm Oct Ball 2 := by
  refine ⟨LinearEquiv.smulOfNeZero ℝ V 2 (by norm_num), fun x hx => ⟨(2:ℝ)⁻¹ • x, ?_, by simp [smul_smul]⟩,
    fun y hy => ⟨y, ?_, by simp⟩⟩
  · simp only [Ball, Oct, mem_ofPred_eq, n1_smul] at *
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    have h3 : n1 x ^ 2 ≤ 4 := by
      have e : |x 0| * |x 0| + |x 1| * |x 1| + |x 2| * |x 2| = ip x x := by simp only [abs_mul_abs_self, ip]
      simp only [n1]
      nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|), sq_nonneg (|x 1| - |x 2|)]
    nlinarith [n1_nonneg x]
  · simp only [Ball, Oct, mem_ofPred_eq] at *
    have e : |y 0| * |y 0| + |y 1| * |y 1| + |y 2| * |y 2| = ip y y := by simp only [abs_mul_abs_self, ip]
    rw [← e]
    simp only [n1] at hy
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2), mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1)),
      mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 2)), mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 2))]

lemma near_ext {η : ℝ} (hη : 0 < η) : ∃ ε0 > 0, ∀ K : Set V, Body K →
    (∀ l, 0 < l → Adm K Ball l → √3 - ε0 ≤ l) → Adm K Oct (1 + η) ∨ Adm K Cub (1 + η) := by
  by_contra hcon
  push Not at hcon
  have hn : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  choose K hK hK1 hK2 using fun n : ℕ => hcon _ (hn n)
  let S : ℕ → Set ℝ := fun n => {l | 0 < l ∧ Adm (K n) Ball l}
  have hS6 : ∀ n, (3 * 2 : ℝ) ∈ S n := fun n => ⟨by norm_num, (adm_oct3 (hK n)).trans adm_oct_ball⟩
  have hSb : ∀ n, BddBelow (S n) := fun n => ⟨0, fun l hl => hl.1.le⟩
  have hex : ∀ n, ∃ l ∈ S n, l < sInf (S n) + 1 / ((n:ℝ) + 1) := fun n =>
    exists_lt_of_csInf_lt ⟨_, hS6 n⟩ (by linarith [hn n])
  choose ρ hρS hρ using hex
  have hle : ∀ n, sInf (S n) ≤ 6 := fun n => (csInf_le (hSb n) (hS6 n)).trans (by norm_num)
  have h1n : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose hρ0 T hT1 hT2 using hρS
  have opt : ∀ n, ∀ l, 0 < l → Adm (T n '' K n) Ball l → ρ n - 1 / ((n:ℝ) + 1) ≤ l := by
    intro n l hl h
    have := csInf_le (hSb n) (show l ∈ S n from ⟨hl, adm_image _ h⟩)
    linarith [hρ n]
  obtain ⟨M, r, φ, hφ, hr, hM, hMB, hMr, hscal⟩ := limit (fun n => T n '' K n) (fun n => (hK n).image _)
    (fun n x hx => hT1 n x hx) ρ 7 (fun n => ⟨(hρ0 n).le, by linarith [hle n, h1n n, hρ n]⟩)
    (fun n x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨x, hx, e⟩ := hT2 n y hy
      rw [e, ip_smul, smul_ip]
      simp only [Ball, mem_ofPred_eq] at hx
      nlinarith [mul_pos (hρ0 n) (hρ0 n)])
  have h0 : Filter.Tendsto (fun n => 1 / (((φ n : ℕ):ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hr3 : √3 ≤ r := by
    have l : Filter.Tendsto (fun n => (ρ ∘ φ) n + 1 / (((φ n : ℕ):ℝ) + 1)) Filter.atTop (nhds (r + 0)) := hr.add h0
    rw [add_zero] at l
    refine ge_of_tendsto l (Filter.Eventually.of_forall fun n => ?_)
    have := hK1 (φ n) (ρ (φ n)) (hρ0 _) ⟨T _, hT1 _, hT2 _⟩
    simp only [Function.comp]; linarith
  have s3 : (0:ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have s3' : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hopt : ∀ l, 0 < l → Adm M Ball l → r ≤ l := by
    intro l hl h
    have A : ∀ θ : ℝ, θ > 0 → r ≤ (1 + θ) ^ 2 * l := by
      intro θ hθ
      have l' : Filter.Tendsto (fun n => (ρ ∘ φ) n - 1 / (((φ n : ℕ):ℝ) + 1)) Filter.atTop (nhds (r - 0)) := hr.sub h0
      rw [sub_zero] at l'
      refine le_of_tendsto l' ?_
      filter_upwards [hscal θ hθ] with n hn
      exact opt _ _ (by positivity) ((adm_close hθ hn.1 hn.2).trans h)
    have l4 : Filter.Tendsto (fun θ : ℝ => (1 + θ) ^ 2 * l) (nhdsWithin 0 (Ioi 0)) (nhds ((1 + 0) ^ 2 * l)) := by
      apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
      exact Continuous.tendsto (by fun_prop) 0
    have := ge_of_tendsto l4 (by filter_upwards [self_mem_nhdsWithin] with θ hθ using A θ hθ)
    simpa using this
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ η / 3 := ⟨min 1 (η / 3), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨n, hn⟩ := (hscal θ hθ).exists
  have hc := adm_close hθ hn.1 hn.2
  have hle' : (1 + θ) ^ 2 * 1 ≤ 1 + η := by nlinarith
  rcases extremal hM (lt_of_lt_of_le s3 hr3) (by nlinarith) hMB hMr hopt with h | h
  · exact hK2 (φ n) |>.1 (Adm.mono Oct_star (by positivity) hle' (by positivity) (adm_image _ (hc.trans h)))
  · exact hK2 (φ n) |>.2 (Adm.mono Cub_star (by positivity) hle' (by positivity) (adm_image _ (hc.trans h)))
