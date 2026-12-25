
lemma isClosed_ip_le (a : ℝ) : IsClosed {x : V | ip x x ≤ a} :=
  isClosed_le (by unfold ip; fun_prop) continuous_const

lemma isCompact_ip_le (a : ℝ) : IsCompact {x : V | ip x x ≤ a} := by
  refine (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a := -(a+1)) (b := a+1))).of_isClosed_subset
    (isClosed_ip_le a) ?_
  intro x hx i _
  simp only [mem_ofPred_eq, ip] at hx
  have h0 := mul_self_nonneg (x 0)
  have h1 := mul_self_nonneg (x 1)
  have h2 := mul_self_nonneg (x 2)
  have : x i * x i ≤ a := by fin_cases i <;> simp <;> linarith
  exact ⟨by nlinarith, by nlinarith⟩

lemma cont_quad (H : Matrix (Fin 3) (Fin 3) ℝ) : Continuous fun x : V => ip x (H.mulVec x) := by
  unfold ip Matrix.mulVec dotProduct; fun_prop

lemma ball_int {K : Set V} (h1 : ∀ x, ip x x ≤ 1 → x ∈ K) {x : V} (hx : ip x x < 1) : x ∈ interior K := by
  have : {x : V | ip x x < 1} ⊆ interior K :=
    interior_maximal (fun y hy => h1 y (le_of_lt hy)) (isOpen_lt (by unfold ip; fun_prop) continuous_const)
  exact this hx

lemma quad_add (H : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (x : V) :
    ip x ((1 + t • H).mulVec x) = ip x x + t * ip x (H.mulVec x) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ip_add, ip_smul]

lemma quad_smul (H : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (x : V) :
    ip (t • x) (H.mulVec (t • x)) = t ^ 2 * ip x (H.mulVec x) := by
  rw [Matrix.mulVec_smul, ip_smul, smul_ip]; ring

lemma ip_eq_dot (a b : V) : ip a b = a ⬝ᵥ b := by simp [ip, dotProduct, Fin.sum_univ_three]

lemma posDef_mk (H : Matrix (Fin 3) (Fin 3) ℝ) (hs : H.IsSymm) (h : ∀ x : V, x ≠ 0 → 0 < ip x (H.mulVec x)) :
    H.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by have h' := hs.eq; simpa [Matrix.IsHermitian] using h') fun x hx => ?_
  have := h x hx
  rw [ip_eq_dot] at this
  simpa using this

lemma ader {K : Set V} (hK : Body K) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ x, ip x x ≤ 1 → x ∈ K)
    (h2 : ∀ x ∈ K, ip x x ≤ ρ ^ 2) (opt : ∀ l, 0 < l → Adm K Ball l → ρ ≤ l)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (hs : H.IsSymm)
    (hu : ∀ x, ip x x = 1 → x ∉ interior K → 0 < ip x (H.mulVec x))
    (hy : ∀ x ∈ K, ip x x = ρ ^ 2 → ip x (H.mulVec x) < 0) : False := by
  have cq := cont_quad H
  have ci : Continuous fun x : V => ip x x := by unfold ip; fun_prop
  have hZ1 : IsCompact ({x : V | ip x x ≤ 4} ∩ (interior K)ᶜ) :=
    (isCompact_ip_le 4).inter_right isOpen_interior.isClosed_compl
  have hge : ∀ x : V, x ∉ interior K → 1 ≤ ip x x := fun x hx => by
    by_contra h; exact hx (ball_int h1 (not_le.1 h))
  obtain ⟨t1, ht1, p1⟩ := perturb hZ1 (f := fun x => ip x x - 1) (g := fun x => ip x (H.mulVec x))
    (by fun_prop) cq (fun x hx => by have := hge x hx.2; linarith)
    (fun x hx h => hu x (by linarith) hx.2)
  obtain ⟨t2, ht2, p2⟩ := perturb hK.comp (f := fun x => ρ ^ 2 - ip x x) (g := fun x => - ip x (H.mulVec x))
    (by fun_prop) cq.neg (fun x hx => by have := h2 x hx; linarith)
    (fun x hx h => by have := hy x hx (by linarith); linarith)
  have hZ3 : IsCompact ({x : V | ip x x ≤ 1} ∩ {x | ip x x = 1}) :=
    (isCompact_ip_le 1).inter_right (isClosed_eq ci continuous_const)
  obtain ⟨t3, ht3, p3⟩ := perturb hZ3 (f := fun x => ip x x - 1 / 2) (g := fun x => ip x (H.mulVec x))
    (by fun_prop) cq (fun x hx => by have : ip x x = 1 := hx.2; linarith)
    (fun x hx h => by have : ip x x = 1 := hx.2; linarith)
  set t := min t1 (min t2 t3) with ht
  have t0 : 0 < t := lt_min ht1 (lt_min ht2 ht3)
  have q1 := p1 t t0 (min_le_left _ _)
  have q2 := p2 t t0 ((min_le_right _ _).trans (min_le_left _ _))
  have q3 := p3 t t0 ((min_le_right _ _).trans (min_le_right _ _))
  have lower : ∀ x : V, x ≠ 0 → 1 / 2 * ip x x < ip x x + t * ip x (H.mulVec x) := by
    intro x hx
    have hpos : 0 < ip x x := lt_of_le_of_ne (ip_self_nonneg x) (fun h => hx (ip_self_eq_zero h.symm))
    set s := √(ip x x) with hs'
    have s0 : 0 < s := Real.sqrt_pos.2 hpos
    have ss : s ^ 2 = ip x x := Real.sq_sqrt hpos.le
    have e : ip (s⁻¹ • x) (s⁻¹ • x) = 1 := by
      rw [ip_smul, smul_ip, ← ss]; field_simp
    have := q3 (s⁻¹ • x) ⟨by simp only [mem_ofPred_eq]; exact e.le, e⟩
    simp only [e, quad_smul] at this
    have h4 : 0 < s ^ 2 * (1 - 1 / 2 + t * (s⁻¹ ^ 2 * ip x (H.mulVec x))) := by positivity
    have h5 : s ^ 2 * (1 - 1 / 2 + t * (s⁻¹ ^ 2 * ip x (H.mulVec x))) = s ^ 2 / 2 + t * ip x (H.mulVec x) := by
      field_simp; ring
    rw [h5, ss] at h4; linarith
  have hpd : (1 + t • H).PosDef := by
    refine posDef_mk _ ?_ fun x hx => ?_
    · rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hs.eq, Matrix.transpose_one]
    · rw [quad_add]; have := lower x hx; have := ip_self_nonneg x; linarith
  have hKne : K.Nonempty := ⟨0, interior_subset hK.int⟩
  obtain ⟨m, hm, hmax⟩ := hK.comp.exists_isMaxOn hKne (cont_quad (1 + t • H)).continuousOn
  set b := ip m ((1 + t • H).mulVec m) with hb
  have hblt : b < ρ ^ 2 := by rw [hb, quad_add]; have := q2 m hm; linarith
  have hin : ∀ x, ip x ((1 + t • H).mulVec x) ≤ 1 → x ∈ K := by
    intro x hx
    by_contra hxK
    have hx' : x ∉ interior K := fun h => hxK (interior_subset h)
    rw [quad_add] at hx
    rcases le_or_gt (ip x x) 4 with h | h
    · have := q1 x ⟨h, hx'⟩; linarith
    · have := lower x (fun h0 => by simp [h0, ip] at h; linarith)
      linarith
  have hb1 : 0 < b := by
    let e : V := ![1/2, 0, 0]
    have he : e ≠ 0 := fun h => by have := congrFun h 0; simp [e] at this
    have : e ∈ K := h1 e (by simp [e, ip]; norm_num)
    have h3 : ip e ((1 + t • H).mulVec e) ≤ b := hmax this
    rw [quad_add] at h3
    have := lower e he
    have := ip_self_nonneg e
    linarith
  have := opt _ (Real.sqrt_pos.2 (by positivity)) (adm_of_quad (1 + t • H) hpd one_pos hb1 hin (fun x hx => hmax hx))
  rw [div_one] at this
  have h6 : √b < ρ := (Real.sqrt_lt' hρ).2 hblt
  linarith

/-- the rank one matrix `x xᵀ` -/
def mm (x : V) : Fin 3 → Fin 3 → ℝ := fun i j => x i * x j

lemma cont_mm : Continuous mm := by unfold mm; fun_prop

lemma quad_of_dual (f : StrongDual ℝ (Fin 3 → Fin 3 → ℝ)) (c : ℝ) :
    ∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ ∀ x, ip x (H.mulVec x) = f (mm x) - c * ip x x := by
  let E : Fin 3 → Fin 3 → (Fin 3 → Fin 3 → ℝ) := fun i j => Pi.single i (Pi.single j 1)
  refine ⟨Matrix.of fun i j => (f (E i j) + f (E j i)) / 2 - c * (if i = j then 1 else 0), ?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := j) (b := i)]; ring
  · have e : mm x = ∑ i, ∑ j, (x i * x j) • E i j := by
      ext a b
      simp only [mm, E, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Pi.single_apply]
    rw [e]
    simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, ip, Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp
    ring

lemma separate {K : Set V} (hK : Body K) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ x, ip x x ≤ 1 → x ∈ K)
    (h2 : ∀ x ∈ K, ip x x ≤ ρ ^ 2) (opt : ∀ l, 0 < l → Adm K Ball l → ρ ≤ l) :
    ∃ G, G ∈ convexHull ℝ (mm '' {x | ip x x = 1 ∧ x ∉ interior K}) ∧
      G ∈ convexHull ℝ (mm '' {y | ip y y = 1 ∧ ρ • y ∈ K}) := by
  by_contra hcon
  push Not at hcon
  have ci : Continuous fun x : V => ip x x := by unfold ip; fun_prop
  have cU : IsCompact {x : V | ip x x = 1 ∧ x ∉ interior K} := by
    refine (isCompact_ip_le 1).of_isClosed_subset ?_ (fun x hx => hx.1.le)
    exact (isClosed_eq ci continuous_const).inter isOpen_interior.isClosed_compl
  have cY : IsCompact {y : V | ip y y = 1 ∧ ρ • y ∈ K} := by
    refine (isCompact_ip_le 1).of_isClosed_subset ?_ (fun x hx => hx.1.le)
    exact (isClosed_eq ci continuous_const).inter (hK.comp.isClosed.preimage (continuous_const_smul ρ))
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
    (compact_convexHull (cY.image cont_mm)) (convex_convexHull ℝ _)
    (compact_convexHull (cU.image cont_mm)).isClosed
    (Set.disjoint_left.2 fun G h h' => hcon G h' h)
  obtain ⟨H, hs, hH⟩ := quad_of_dual f ((u + v) / 2)
  refine ader hK hρ h1 h2 opt H hs (fun x hx hx' => ?_) (fun y hy hy' => ?_)
  · have := hfv _ (subset_convexHull ℝ _ ⟨x, ⟨hx, hx'⟩, rfl⟩)
    rw [hH, hx]; linarith
  · have e : y = ρ • (ρ⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    have e1 : ip (ρ⁻¹ • y) (ρ⁻¹ • y) = 1 := by rw [ip_smul, smul_ip, hy']; field_simp
    have := hfu _ (subset_convexHull ℝ _ ⟨ρ⁻¹ • y, ⟨e1, by rwa [← e]⟩, rfl⟩)
    rw [e, quad_smul, hH, e1]
    have : f (mm (ρ⁻¹ • y)) - (u + v) / 2 * 1 < 0 := by linarith
    have h3 : 0 < ρ ^ 2 := by positivity
    nlinarith

lemma dual_ip (g : StrongDual ℝ V) : ∃ a : V, ∀ x, g x = ip a x := by
  refine ⟨fun i => g (Pi.single i 1), fun x => ?_⟩
  have : x = ∑ i, x i • (Pi.single i 1 : V) := by
    ext a; fin_cases a <;> simp [Fin.sum_univ_three, Pi.single_apply]
  conv_lhs => rw [this]
  simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, ip]; ring

lemma support {K : Set V} (hK : Body K) (h1 : ∀ x, ip x x ≤ 1 → x ∈ K) {u : V} (hu : ip u u = 1)
    (hu' : u ∉ interior K) : ∀ x ∈ K, |ip u x| ≤ 1 := by
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point hK.conv.interior isOpen_interior hu'
  obtain ⟨a, ha⟩ := dual_ip g
  simp only [ha] at hg
  have hcl : ∀ x ∈ K, ip a x ≤ ip a u := by
    intro x hx
    have hx' : x ∈ closure (interior K) := by
      rw [hK.conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, hK.int⟩]; exact subset_closure hx
    have hc : IsClosed {x | ip a x ≤ ip a u} := isClosed_le (by unfold ip; fun_prop) continuous_const
    exact closure_minimal (fun y hy => (hg y hy).le) hc hx'
  have hpos : 0 < ip a u := by simpa [ip] using hg 0 hK.int
  -- a is a multiple of u
  have haa : ip a a ≤ (ip a u) ^ 2 := by
    have h0 : 0 < ip a a := lt_of_le_of_ne (ip_self_nonneg a) fun h => by
      have := ip_self_eq_zero h.symm; simp [this, ip] at hpos
    set s := √(ip a a)
    have s0 : 0 < s := Real.sqrt_pos.2 h0
    have ss : s ^ 2 = ip a a := Real.sq_sqrt h0.le
    have := hcl (s⁻¹ • a) (h1 _ (by rw [ip_smul, smul_ip, ← ss]; field_simp; exact le_rfl))
    rw [ip_smul, ← ss] at this
    have e : s⁻¹ * s ^ 2 = s := by field_simp
    rw [e] at this
    rw [← ss]; gcongr
  have hau : a = (ip a u) • u := by
    have : ip (a - (ip a u) • u) (a - (ip a u) • u) = 0 := by
      apply le_antisymm _ (ip_self_nonneg _)
      have : ip (a - (ip a u) • u) (a - (ip a u) • u) = ip a a - 2 * ip a u * ip a u + (ip a u)^2 * ip u u := by
        simp only [ip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, hu]; linarith
    exact sub_eq_zero.1 (ip_self_eq_zero this)
  have key : ∀ x ∈ K, ip u x ≤ 1 := by
    intro x hx
    have := hcl x hx
    have e : ip a x = ip a u * ip u x := by conv_lhs => rw [hau, smul_ip]
    rw [e] at this
    by_contra h
    nlinarith
  intro x hx
  rw [abs_le]
  have := key _ (hK.symm x hx)
  rw [ip_neg] at this
  exact ⟨by linarith, key x hx⟩

/-- weighted tight frame -/
def Frame {ι : Type} [Fintype ι] (w : ι → ℝ) (u : ι → V) (c : ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ x y, ∑ i, w i * (ip (u i) x * ip (u i) y) = c * ip x y

lemma decomp {S : Set V} {G : Fin 3 → Fin 3 → ℝ} (h : G ∈ convexHull ℝ (mm '' S)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (u : ι → V), (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, u i ∈ S) ∧
      ∀ a b, G a b = ∑ i, w i * (u i a * u i b) := by
  obtain ⟨ι, hι, z, w, hz, -, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull h
  have : ∀ i, ∃ u ∈ S, mm u = z i := fun i => hz ⟨i, rfl⟩
  choose u hu hu' using this
  refine ⟨ι, hι, w, u, hw, hw1, hu, fun a b => ?_⟩
  rw [← hx]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hu', mm]

lemma frames {K : Set V} (hK : Body K) {ρ : ℝ} (hρ : 0 < ρ) (hρ3 : 3 ≤ ρ ^ 2) (h1 : ∀ x, ip x x ≤ 1 → x ∈ K)
    (h2 : ∀ x ∈ K, ip x x ≤ ρ ^ 2) (opt : ∀ l, 0 < l → Adm K Ball l → ρ ≤ l) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (w : ι → ℝ) (u : ι → V) (v : κ → ℝ) (z : κ → V),
      Frame w u (1/3) ∧ Frame v z 1 ∧ (∀ i, ip (u i) (u i) = 1) ∧ (∀ i, ∀ x ∈ K, |ip (u i) x| ≤ 1) ∧
      (∀ j, z j ∈ K) ∧ ∀ i j, (ip (u i) (z j)) ^ 2 = 1 := by
  obtain ⟨G, hG1, hG2⟩ := separate hK hρ h1 h2 opt
  obtain ⟨ι, hι, w, u, hw, hw1, hu, hGu⟩ := decomp hG1
  obtain ⟨κ, hκ, v, y, hv, hv1, hy, hGy⟩ := decomp hG2
  have hsup : ∀ i, ∀ x ∈ K, |ip (u i) x| ≤ 1 := fun i => support hK h1 (hu i).1 (hu i).2
  have hle : ∀ i j, (ip (u i) (y j)) ^ 2 ≤ 1 / 3 := by
    intro i j
    have := hsup i _ (hy j).2
    rw [ip_smul, ← sq_le_one_iff_abs_le_one, mul_pow] at this
    nlinarith [sq_nonneg (ip (u i) (y j))]
  have hq : ∀ x x' : V, ∑ j, v j * (ip (y j) x * ip (y j) x') = ∑ a, ∑ b, G a b * (x a * x' b) := by
    intro x x'
    simp only [hGy, Fin.sum_univ_three, Finset.sum_mul, ← Finset.sum_add_distrib, ip]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hq' : ∀ x x' : V, ∑ j, w j * (ip (u j) x * ip (u j) x') = ∑ a, ∑ b, G a b * (x a * x' b) := by
    intro x x'
    simp only [hGu, Fin.sum_univ_three, Finset.sum_mul, ← Finset.sum_add_distrib, ip]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hgi : ∀ i, ∑ a, ∑ b, G a b * (u i a * u i b) ≤ 1 / 3 := by
    intro i
    rw [← hq]
    calc _ ≤ ∑ j, v j * (1 / 3) := Finset.sum_le_sum fun j _ => by
            have := hle i j
            rw [ip_comm, sq] at this
            exact mul_le_mul_of_nonneg_left this (hv j).le
      _ = 1 / 3 := by rw [← Finset.sum_mul, hv1, one_mul]
  have hGG : ∑ a, ∑ b, G a b * G a b ≤ 1 / 3 := by
    have : ∑ a, ∑ b, G a b * G a b = ∑ i, w i * ∑ a, ∑ b, G a b * (u i a * u i b) := by
      have e : ∀ a b, G a b * G a b = ∑ i, w i * (G a b * (u i a * u i b)) := by
        intro a b
        have h := hGu a b
        calc G a b * G a b = G a b * ∑ i, w i * (u i a * u i b) := by rw [← h]
          _ = _ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp only [e, Fin.sum_univ_three, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    calc _ ≤ ∑ j, w j * (1 / 3) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgi j) (hw j).le
      _ = 1 / 3 := by rw [← Finset.sum_mul, hw1, one_mul]
  have htr : G 0 0 + G 1 1 + G 2 2 = 1 := by
    simp only [hGu, ← Finset.sum_add_distrib]
    rw [← hw1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hu j).1
    simp only [ip] at this
    linear_combination w j * this
  have hsym : ∀ a b, G a b = G b a := by
    intro a b; simp only [hGu]; exact Finset.sum_congr rfl fun j _ => by ring
  have hG : ∀ a b, G a b = if a = b then 1 / 3 else 0 := by
    simp only [Fin.sum_univ_three] at hGG
    have hz : (G 0 0 - 1/3)^2 + (G 1 1 - 1/3)^2 + (G 2 2 - 1/3)^2 + (G 0 1)^2 + (G 0 2)^2 + (G 1 0)^2 + (G 1 2)^2
      + (G 2 0)^2 + (G 2 1)^2 ≤ 0 := by nlinarith
    have z : ∀ r : ℝ, r ^ 2 ≤ 0 → r = 0 := fun r hr => by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hr (sq_nonneg r))]
    have a1 := z (G 0 0 - 1/3) (by nlinarith [sq_nonneg (G 0 0 - 1/3), sq_nonneg (G 1 1 - 1/3), sq_nonneg (G 2 2 - 1/3), sq_nonneg (G 0 1), sq_nonneg (G 0 2), sq_nonneg (G 1 0), sq_nonneg (G 1 2), sq_nonneg (G 2 0), sq_nonneg (G 2 1)])
    have a2 := z (G 1 1 - 1/3) (by nlinarith [sq_nonneg (G 0 0 - 1/3), sq_nonneg (G 1 1 - 1/3), sq_nonneg (G 2 2 - 1/3), sq_nonneg (G 0 1), sq_nonneg (G 0 2), sq_nonneg (G 1 0), sq_nonneg (G 1 2), sq_nonneg (G 2 0), sq_nonneg (G 2 1)])
    have a3 := z (G 2 2 - 1/3) (by nlinarith [sq_nonneg (G 0 0 - 1/3), sq_nonneg (G 1 1 - 1/3), sq_nonneg (G 2 2 - 1/3), sq_nonneg (G 0 1), sq_nonneg (G 0 2), sq_nonneg (G 1 0), sq_nonneg (G 1 2), sq_nonneg (G 2 0), sq_nonneg (G 2 1)])
    have a4 := z (G 0 1) (by nlinarith [sq_nonneg (G 0 0 - 1/3), sq_nonneg (G 1 1 - 1/3), sq_nonneg (G 2 2 - 1/3), sq_nonneg (G 0 1), sq_nonneg (G 0 2), sq_nonneg (G 1 0), sq_nonneg (G 1 2), sq_nonneg (G 2 0), sq_nonneg (G 2 1)])
    have a5 := z (G 0 2) (by nlinarith [sq_nonneg (G 0 0 - 1/3), sq_nonneg (G 1 1 - 1/3), sq_nonneg (G 2 2 - 1/3), sq_nonneg (G 0 1), sq_nonneg (G 0 2), sq_nonneg (G 1 0), sq_nonneg (G 1 2), sq_nonneg (G 2 0), sq_nonneg (G 2 1)])
    have a6 := z (G 1 2) (by nlinarith [sq_nonneg (G 0 0 - 1/3), sq_nonneg (G 1 1 - 1/3), sq_nonneg (G 2 2 - 1/3), sq_nonneg (G 0 1), sq_nonneg (G 0 2), sq_nonneg (G 1 0), sq_nonneg (G 1 2), sq_nonneg (G 2 0), sq_nonneg (G 2 1)])
    have b4 := hsym 1 0
    have b5 := hsym 2 0
    have b6 := hsym 2 1
    intro a b
    fin_cases a <;> fin_cases b <;> simp <;> linarith
  have hGip : ∀ x x' : V, ∑ a, ∑ b, G a b * (x a * x' b) = 1 / 3 * ip x x' := by
    intro x x'; simp only [hG, Fin.sum_univ_three, ip]; simp; ring
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3p : (0:ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨ι, κ, hι, hκ, w, u, v, fun j => √3 • y j, ⟨hw, fun x x' => ?_⟩, ⟨hv, fun x x' => ?_⟩, fun i => (hu i).1, hsup,
    fun j => ?_, fun i j => ?_⟩
  · rw [hq', hGip]
  · have : ∀ j, v j * (ip (√3 • y j) x * ip (√3 • y j) x') = 3 * (v j * (ip (y j) x * ip (y j) x')) := by
      intro j; rw [smul_ip, smul_ip]; linear_combination v j * ip (y j) x * ip (y j) x' * s3
    simp only [this]
    rw [← Finset.mul_sum, hq, hGip]; ring
  · have h3 : √3 ≤ ρ := Real.sqrt_le_iff.2 ⟨hρ.le, hρ3⟩
    have := hK.star _ (hy j).2 (√3 / ρ) (by positivity) ((div_le_one hρ).2 h3)
    rwa [smul_smul, div_mul_cancel₀ _ hρ.ne'] at this
  · have hs : ∑ j, v j * (ip (u i) (y j)) ^ 2 = ∑ j, v j * (1 / 3) := by
      rw [← Finset.sum_mul, hv1, one_mul]
      have := hq (u i) (u i)
      rw [hGip, (hu i).1] at this
      rw [mul_one] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [ip_comm]; ring
    have := (Finset.sum_eq_sum_iff_of_le (fun j _ => mul_le_mul_of_nonneg_left (hle i j) (hv j).le)).1 hs j (Finset.mem_univ j)
    have h5 := mul_left_cancel₀ (hv j).ne' this
    rw [ip_smul, mul_pow, s3, h5]; norm_num
