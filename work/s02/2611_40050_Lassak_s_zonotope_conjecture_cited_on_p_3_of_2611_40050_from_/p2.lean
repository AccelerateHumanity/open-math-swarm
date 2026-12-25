
/-- A zonotope is a finite Minkowski sum of segments. -/
def IsZonotope {F : Type*} [AddCommGroup F] [Module ℝ F] (Z : Set F) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → F), Z = ∑ i, segment ℝ (a i) (b i)

/-- The truncated octahedron of the tetrahedron with vertices `p 0, p 1, p 2, p 3`. The midpoints of
the six edges of the tetrahedron span an octahedron, whose twelve edges join the midpoints of
`p i p j` and `p i p k` (with `i, j, k` distinct). The truncated octahedron is the convex hull of the
`24` points that divide the edges of this octahedron into three equal parts. -/
def truncatedOctahedron {F : Type*} [AddCommGroup F] [Module ℝ F] (p : Fin 4 → F) : Set F :=
  convexHull ℝ {x | ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    x = AffineMap.lineMap (midpoint ℝ (p i) (p j)) (midpoint ℝ (p i) (p k)) (1 / 3 : ℝ)}

/-- The model tetrahedron. -/
def T0 : Set (Fin 3 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1}

/-- The open model tetrahedron. -/
def I0 : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 < 1}

lemma I0_convex : Convex ℝ I0 := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨k1, k2, k3, k4⟩ := hy
  have pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < a * u + b * v := by
    intro u v hu hv
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · have := mul_pos h hu
      have := mul_nonneg hb hv.le
      linarith
  refine ⟨pos _ _ h1 k1, pos _ _ h2 k2, pos _ _ h3 k3, ?_⟩
  have := pos _ _ (sub_pos.2 h4) (sub_pos.2 k4)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

lemma vol_I0 : volume T0 ≤ volume I0 := by
  have hc : (fun _ => 1/4 : Fin 3 → ℝ) ∈ I0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have hsub : T0 ⊆ closure I0 := by
    intro x hx
    have h1 : openSegment ℝ x (fun _ => 1/4 : Fin 3 → ℝ) ⊆ I0 := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hx
      have e1 := mul_nonneg ha.le h1
      have e2 := mul_nonneg ha.le h2
      have e3 := mul_nonneg ha.le h3
      have e4 := mul_nonneg ha.le (sub_nonneg.2 h4)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
    exact closure_mono h1 (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))
  calc volume T0 ≤ volume (closure I0) := measure_mono hsub
    _ ≤ volume (I0 ∪ frontier I0) := measure_mono (by rw [closure_eq_self_union_frontier])
    _ ≤ volume I0 + volume (frontier I0) := measure_union_le _ _
    _ = volume I0 := by rw [I0_convex.addHaar_frontier volume, add_zero]

/-- The shear mapping the model tetrahedron to the ordered simplex. -/
def Msh : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;1,1,0;1,1,1]

lemma vol_shear (s : Set (Fin 3 → ℝ)) :
    volume {x : Fin 3 → ℝ | ![x 0, x 1 - x 0, x 2 - x 1] ∈ s} = volume s := by
  have : {x : Fin 3 → ℝ | ![x 0, x 1 - x 0, x 2 - x 1] ∈ s} = Matrix.toLin' Msh '' s := by
    ext x
    constructor
    · intro hx
      refine ⟨_, hx, ?_⟩
      funext i
      fin_cases i <;> simp [Msh, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · rintro ⟨u, hu, rfl⟩
      have : ![(Matrix.toLin' Msh u) 0, (Matrix.toLin' Msh u) 1 - (Matrix.toLin' Msh u) 0,
        (Matrix.toLin' Msh u) 2 - (Matrix.toLin' Msh u) 1] = u := by
        funext i
        fin_cases i <;> simp [Msh, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      show _ ∈ s
      rw [this]; exact hu
  rw [this, Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  simp [Msh, Matrix.det_fin_three]

lemma vol_perm (σ : Equiv.Perm (Fin 3)) (s : Set (Fin 3 → ℝ)) :
    volume {x : Fin 3 → ℝ | (fun i => x (σ i)) ∈ s} = volume s := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm).measure_preimage_equiv s
  rw [← h]
  congr 1
  ext x
  have : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm) x = fun i => x (σ i) := by
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => ℝ) σ.symm x (σ i)
    simpa using this
  simp only [mem_ofPred_eq, mem_preimage, this]

lemma vol_cell (σ : Equiv.Perm (Fin 3)) (s : Set (Fin 3 → ℝ)) :
    volume {x : Fin 3 → ℝ | ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ s} = volume s := by
  rw [← vol_shear s, ← vol_perm σ {x : Fin 3 → ℝ | ![x 0, x 1 - x 0, x 2 - x 1] ∈ s}]
  rfl

lemma perm_mono : ∀ π : Equiv.Perm (Fin 3), (∀ i j, i < j → π i < π j) → π = 1 := by decide

lemma cube_vol : volume (Icc (0 : Fin 3 → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]; simp

lemma six_T0 : 1 ≤ 6 * volume T0 := by
  rw [← cube_vol]
  have : Icc (0 : Fin 3 → ℝ) 1 ⊆ ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      {x : Fin 3 → ℝ | ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ T0} := by
    intro x hx
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    refine ⟨Tuple.sort x, ?_⟩
    have hm := Tuple.monotone_sort x
    have h1 : x (Tuple.sort x 0) ≤ x (Tuple.sort x 1) := hm (by decide)
    have h2 : x (Tuple.sort x 1) ≤ x (Tuple.sort x 2) := hm (by decide)
    have h3 : x (Tuple.sort x 2) ≤ 1 := hx.2 _
    have h0 : 0 ≤ x (Tuple.sort x 0) := hx.1 _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  refine (measure_mono this).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [vol_cell]
  simp [Fintype.card_perm, Nat.factorial]

lemma six_I0 : 6 * volume I0 ≤ 1 := by
  have hcell : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ),
      ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ I0 →
      0 < x (σ 0) ∧ x (σ 0) < x (σ 1) ∧ x (σ 1) < x (σ 2) ∧ x (σ 2) < 1 := by
    rintro σ x ⟨h1, h2, h3, h4⟩
    simp at h1 h2 h3 h4
    exact ⟨h1, h2, h3, by linarith⟩
  have hmono : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ),
      ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ I0 → StrictMono fun i => x (σ i) := by
    intro σ x h
    obtain ⟨_, h1, h2, _⟩ := hcell σ x h
    rw [Fin.strictMono_iff_lt_succ]
    intro i; fin_cases i
    · exact h1
    · exact h2
  have hsub : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      {x : Fin 3 → ℝ | ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ I0}) ⊆ Icc 0 1 := by
    simp only [Finset.mem_univ, iUnion_true, iUnion_subset_iff]
    intro σ x hx
    obtain ⟨h0, h1, h2, h3⟩ := hcell σ x hx
    have : ∀ i, 0 ≤ x (σ i) ∧ x (σ i) ≤ 1 := by
      intro i; fin_cases i <;> constructor <;> simp <;> linarith
    exact ⟨fun i => by simpa using (this (σ.symm i)).1, fun i => by simpa using (this (σ.symm i)).2⟩
  have hopen : IsOpen I0 := by
    have : I0 = {x | 0 < x 0} ∩ ({x | 0 < x 1} ∩ ({x | 0 < x 2} ∩ {x | x 0 + x 1 + x 2 < 1})) := rfl
    rw [this]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  have := measure_mono (μ := volume) hsub
  rw [cube_vol, measure_biUnion_finset] at this
  · simp only [vol_cell] at this
    simpa [Fintype.card_perm, Nat.factorial] using this
  · intro σ _ τ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hne
    have a := hmono σ x hx
    have b := hmono τ x hx'
    have := perm_mono (σ⁻¹ * τ) (fun i j hij => by
      have := b hij
      apply a.lt_iff_lt.1
      simpa using this)
    exact (inv_mul_eq_one.1 this)
  · intro σ _
    apply IsOpen.measurableSet
    exact hopen.preimage (by fun_prop)

lemma vol_T0 : volume T0 = ENNReal.ofReal (1/6) := by
  have h1 := six_T0
  have h2 : 6 * volume T0 ≤ 1 := (mul_le_mul_right vol_I0 6).trans six_I0
  have h : 6 * volume T0 = 1 := le_antisymm h2 h1
  have : volume T0 = 6⁻¹ := by
    rw [mul_comm] at h; exact ENNReal.eq_inv_of_mul_eq_one_left h
  rw [this, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

/-- Every vector is a combination of edge vectors with the least possible total weight. -/
lemma decomp (y : Fin 3 → ℝ) : ∃ s : Fin 6 → ℝ, y = ∑ e, s e • ve e ∧
    ∑ e, |s e| = (|y 0| + |y 1| + |y 2| + |y 0 + y 1 + y 2|) / 2 := by
  have mk : ∀ s : Fin 6 → ℝ, y 0 = s 0 + s 3 + s 4 → y 1 = s 1 - s 3 + s 5 → y 2 = s 2 - s 4 - s 5 →
      y = ∑ e, s e • ve e := by
    intro s h0 h1 h2
    funext i
    fin_cases i <;> simp [Fin.sum_univ_succ, ve, vz, h0, h1, h2] <;> ring
  -- transport from the positive to the negative entries
  have two : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → c ≤ 0 → 0 ≤ a + b + c →
      ∃ u v : ℝ, 0 ≤ u ∧ u ≤ a ∧ 0 ≤ v ∧ v ≤ b ∧ u + v = -c := by
    intro a b c ha hb hc h
    rcases le_total (-c) a with h1 | h1
    · exact ⟨-c, 0, by linarith, h1, le_rfl, hb, by ring⟩
    · exact ⟨a, -c - a, ha, le_rfl, by linarith, by linarith, by ring⟩
  have fin : ∀ s : Fin 6 → ℝ, ∑ e, |s e| = |s 0| + |s 1| + |s 2| + |s 3| + |s 4| + |s 5| := by
    intro s; simp [Fin.sum_univ_succ]; ring
  -- one sign pattern up to a global sign
  have pos : ∀ z : Fin 3 → ℝ, 0 ≤ z 0 + z 1 + z 2 → ∃ s : Fin 6 → ℝ,
      z 0 = s 0 + s 3 + s 4 ∧ z 1 = s 1 - s 3 + s 5 ∧ z 2 = s 2 - s 4 - s 5 ∧
      |s 0| + |s 1| + |s 2| + |s 3| + |s 4| + |s 5|
        = (|z 0| + |z 1| + |z 2| + |z 0 + z 1 + z 2|) / 2 := by
    intro z h
    rcases le_total 0 (z 0) with h0 | h0 <;> rcases le_total 0 (z 1) with h1 | h1 <;>
      rcases le_total 0 (z 2) with h2 | h2
    · refine ⟨![z 0, z 1, z 2, 0, 0, 0], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2] <;> ring
    · obtain ⟨u, v, hu, hu', hv, hv', e⟩ := two _ _ _ h0 h1 h2 h
      refine ⟨![z 0 - u, z 1 - v, 0, 0, u, v], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2, hu, hu', hv, hv'] <;> linarith
    · obtain ⟨u, v, hu, hu', hv, hv', e⟩ := two _ _ _ h0 h2 h1 (by linarith)
      refine ⟨![z 0 - u, 0, z 2 - v, u, 0, -v], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2, hu, hu', hv, hv'] <;> linarith
    · refine ⟨![z 0 + z 1 + z 2, 0, 0, -z 1, -z 2, 0], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2] <;> ring
    · obtain ⟨u, v, hu, hu', hv, hv', e⟩ := two _ _ _ h1 h2 h0 (by linarith)
      refine ⟨![0, z 1 - u, z 2 - v, -u, -v, 0], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2, hu, hu', hv, hv'] <;> linarith
    · refine ⟨![0, z 0 + z 1 + z 2, 0, z 0, 0, -z 2], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2] <;> ring
    · refine ⟨![0, 0, z 0 + z 1 + z 2, 0, z 0, z 1], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2] <;> ring
    · have e0 : z 0 = 0 := by linarith
      have e1 : z 1 = 0 := by linarith
      have e2 : z 2 = 0 := by linarith
      exact ⟨0, by simp [e0, e1, e2]⟩
  rcases le_total 0 (y 0 + y 1 + y 2) with h | h
  · obtain ⟨s, h0, h1, h2, h3⟩ := pos y h
    exact ⟨s, mk s h0 h1 h2, by rw [fin, h3]⟩
  · obtain ⟨s, h0, h1, h2, h3⟩ := pos (-y) (by simp only [Pi.neg_apply]; linarith)
    simp only [Pi.neg_apply] at h0 h1 h2 h3
    refine ⟨-s, mk _ ?_ ?_ ?_, ?_⟩
    · simp only [Pi.neg_apply]; linarith
    · simp only [Pi.neg_apply]; linarith
    · simp only [Pi.neg_apply]; linarith
    · rw [fin]; simp only [Pi.neg_apply, abs_neg]
      rw [h3, show -y 0 + -y 1 + -y 2 = -(y 0 + y 1 + y 2) by ring]; simp only [abs_neg]

lemma W_bound (X : Fin 6 → ℝ) (hX : ∀ e, 0 ≤ X e) (hs : ∑ e, X e ≤ 1) :
    volume (W X) ≤ ENNReal.ofReal (2/27) := by
  have h : ∀ ε : ℝ, 0 < ε → volume (W X) ≤ ENNReal.ofReal (2/27 * (1 + 6*ε)^3) := by
    intro ε hε
    have hsub : W X ⊆ W (fun e => X e + ε) := by
      rintro z ⟨t, ht, rfl⟩
      exact ⟨t, fun e => ⟨(ht e).1, by linarith [(ht e).2]⟩, rfl⟩
    have hp : ∀ e, 0 < X e + ε := fun e => by linarith [hX e]
    refine (measure_mono hsub).trans ((upper (fun e => X e + ε) hp).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    refine (tree_ineq (fun e => X e + ε) fun e => (hp e).le).trans ?_
    have h1 : ∑ e, (X e + ε) = ∑ e, X e + 6 * ε := by simp [Finset.sum_add_distrib]
    have h0 : 0 ≤ ∑ e, X e := Finset.sum_nonneg fun e _ => hX e
    rw [h1]; gcongr
  have ht : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (2/27 * (1 + 6*ε)^3)) (nhdsWithin 0 (Ioi 0))
      (nhds (ENNReal.ofReal (2/27))) := by
    have hc : Continuous fun ε : ℝ => ENNReal.ofReal (2/27 * (1 + 6*ε)^3) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)

lemma zono_bound (Z : Set (Fin 3 → ℝ)) (hZ : IsZonotope Z) (hsub : Z ⊆ T0) :
    volume Z ≤ ENNReal.ofReal (2/27) := by
  obtain ⟨k, a, b, rfl⟩ := hZ
  choose s hs hsn using fun j => decomp (b j - a j)
  have hW : ∑ j, segment ℝ (a j) (b j) ⊆
      (fun x => (∑ j, a j + ∑ e, (∑ j, min (s j e) 0) • ve e) + x) '' W (fun e => ∑ j, |s j e|) := by
    intro z hz
    rw [Set.mem_fintype_sum] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simp only [segment_eq_image'] at hw
    choose θ hθ hw using hw
    refine ⟨∑ e, (∑ j, (θ j * s j e - min (s j e) 0)) • ve e,
      ⟨fun e => ∑ j, (θ j * s j e - min (s j e) 0), fun e => ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · refine Finset.sum_nonneg fun j _ => ?_
      obtain ⟨h1, h2⟩ := hθ j
      rcases le_total (s j e) 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨h1, h2⟩ := hθ j
      rcases le_total (s j e) 0 with h | h
      · rw [min_eq_left h, abs_of_nonpos h]; nlinarith
      · rw [min_eq_right h, abs_of_nonneg h]; nlinarith
    · have e1 : ∀ j, w j = a j + ∑ e, (θ j * s j e) • ve e := by
        intro j
        rw [← hw j]
        simp only
        conv_lhs => rw [hs j]
        rw [Finset.smul_sum]; simp only [smul_smul]
      simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_smul]
      rw [Finset.sum_comm (f := fun j e => (θ j * s j e) • ve e)]
      simp only [Finset.sum_smul]
      abel
  refine (measure_mono hW).trans ?_
  rw [image_add_left, measure_preimage_add]
  apply W_bound _ (fun e => Finset.sum_nonneg fun j _ => abs_nonneg _)
  rw [Finset.sum_comm]
  simp only [hsn]
  -- use the four facet inequalities at extreme points
  have pt : ∀ c : Fin k → Prop, (∑ j, (open Classical in if c j then a j else b j)) ∈ T0 := by
    intro c
    apply hsub
    rw [Set.mem_fintype_sum]
    refine ⟨_, fun j => ?_, rfl⟩
    split_ifs
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have mn : ∀ u v : ℝ, min u v = (u + v - |v - u|) / 2 := by
    intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring
  have f : ∀ i : Fin 3, 0 ≤ ∑ j, min (a j i) (b j i) := by
    intro i
    have h := pt (fun j => a j i ≤ b j i)
    have h' : ∀ i, 0 ≤ (∑ j, (open Classical in if a j i ≤ b j i then a j else b j)) i →
        0 ≤ ∑ j, min (a j i) (b j i) := by
      intro i h
      rw [Finset.sum_apply] at h
      refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      split_ifs with hc
      · rw [min_eq_left hc]
      · rw [min_eq_right (not_le.1 hc).le]
    apply h'
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
  have g : -1 ≤ ∑ j, min (-(a j 0 + a j 1 + a j 2)) (-(b j 0 + b j 1 + b j 2)) := by
    have h := (pt (fun j => -(a j 0 + a j 1 + a j 2) ≤ -(b j 0 + b j 1 + b j 2))).2.2.2
    simp only [Finset.sum_apply, ← Finset.sum_add_distrib] at h
    rw [neg_le, ← Finset.sum_neg_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    split_ifs with hc
    · rw [min_eq_left hc]; ring
    · rw [min_eq_right (not_le.1 hc).le]; ring
  have f0 := f 0
  have f1 := f 1
  have f2 := f 2
  have tot := add_le_add (add_le_add (add_le_add f0 f1) f2) g
  simp only [← Finset.sum_add_distrib] at tot
  have : ∑ j, (|(b j - a j) 0| + |(b j - a j) 1| + |(b j - a j) 2| +
      |(b j - a j) 0 + (b j - a j) 1 + (b j - a j) 2|) / 2
      = - ∑ j, (min (a j 0) (b j 0) + min (a j 1) (b j 1) + min (a j 2) (b j 2) +
        min (-(a j 0 + a j 1 + a j 2)) (-(b j 0 + b j 1 + b j 2))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mn, Pi.sub_apply]
    rw [show -(b j 0 + b j 1 + b j 2) - -(a j 0 + a j 1 + a j 2)
      = -(b j 0 - a j 0 + (b j 1 - a j 1) + (b j 2 - a j 2)) by ring, abs_neg]
    ring
  rw [this]; linarith
