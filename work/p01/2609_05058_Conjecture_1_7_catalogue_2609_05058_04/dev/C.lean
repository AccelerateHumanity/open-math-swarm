
section transfer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subspace not contained in any coordinate hyperplane contains a vector without zero
coordinates, if the field is large. -/
lemma exists_nonvanishing {K : Type*} [Field K] [Fintype K] (W : Submodule K (V → K))
    (h : ∀ u, ∃ w ∈ W, w u ≠ 0) (hq : Fintype.card V < Fintype.card K) :
    ∃ w ∈ W, ∀ u, w u ≠ 0 := by
  classical
  suffices H : ∀ s : Finset V, ∃ w ∈ W, ∀ u ∈ s, w u ≠ 0 by
    obtain ⟨w, hw, h⟩ := H Finset.univ
    exact ⟨w, hw, fun u => h u (Finset.mem_univ u)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | insert u s hu ih =>
    obtain ⟨w, hw, h1⟩ := ih
    obtain ⟨w', hw', h2⟩ := h u
    obtain ⟨c, hc⟩ : ∃ c, c ∉ (insert u s).image (fun v => -w v / w' v) := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card (fun c _ => hcon c :
        (Finset.univ : Finset K) ⊆ (insert u s).image (fun v => -w v / w' v))
      have := this.trans (Finset.card_image_le.trans (Finset.card_le_univ _))
      rw [Finset.card_univ] at this
      omega
    refine ⟨w + c • w', W.add_mem hw (W.smul_mem c hw'), fun v hv h0 => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    by_cases hz : w' v = 0
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact h2 hz
      · exact h1 v hv (by simpa [hz] using h0)
    · refine hc (Finset.mem_image.mpr ⟨v, hv, ?_⟩)
      rw [div_eq_iff hz]; linear_combination -h0

/-- If `e_u` is not in the row space of `X`, then some kernel vector is nonzero at `u`. -/
lemma exists_ker {K ι : Type*} [Field K] [Fintype ι] (X : Matrix ι V K) (u : V)
    (h : ¬ ∃ s : ι → K, s ᵥ* X = Pi.single u 1) : ∃ w ∈ LinearMap.ker X.mulVecLin, w u ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  apply h
  have := mem_span_of_iInf_ker_le_ker (𝕜 := K)
    (L := fun i : ι => (LinearMap.proj i : (ι → K) →ₗ[K] K) ∘ₗ X.mulVecLin)
    (K := (LinearMap.proj u : (V → K) →ₗ[K] K)) (by
      intro w hw
      refine hcon w ?_
      rw [Submodule.mem_iInf] at hw
      ext i
      exact hw i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp this
  refine ⟨c, ?_⟩
  ext v
  have e := LinearMap.congr_fun hc (Pi.single v 1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul] at e
  simp only [Matrix.vecMul, dotProduct]
  rw [e]
  simp [Pi.single_apply, eq_comm]

/-- `d` further vectors in a subspace containing the all-one vector. -/
lemma exists_points {K : Type*} [Field K] [Nonempty V] (W : Submodule K (V → K))
    (h1 : (fun _ => 1 : V → K) ∈ W) {d : ℕ} (hd : d + 1 ≤ Module.finrank K W) :
    ∃ p : V → Fin d → K, (∀ i, (fun u => aug p u i) ∈ W) ∧ ∀ x, aug p *ᵥ x = 0 → x = 0 := by
  have H : ∀ k, k ≤ d → ∃ v : Fin (k + 1) → W, (v 0 : V → K) = (fun _ => 1) ∧
      LinearIndependent K v := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨_, h1⟩, rfl, ?_⟩
      refine (linearIndependent_unique_iff (ι := Fin 1)).mpr ?_
      intro h
      obtain ⟨u⟩ := ‹Nonempty V›
      have := congrFun (congrArg Subtype.val h) u
      simp at this
    | succ k ih =>
      intro hk
      obtain ⟨v, h0, hv⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by omega)
      refine ⟨_, ?_, hx⟩
      rw [← h0]
      have : (0 : Fin (k + 1 + 1)) = Fin.castSucc 0 := rfl
      rw [this, Fin.snoc_castSucc]
  obtain ⟨v, h0, hv⟩ := H d le_rfl
  have e : ∀ u i, aug (fun u i => (v (Fin.succ i) : V → K) u) u i = (v i : V → K) u := by
    intro u i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [aug, h0]
    · simp [aug]
  refine ⟨fun u i => (v (Fin.succ i) : V → K) u, fun i => ?_, fun x hx => ?_⟩
  · simp only [e]; exact (v i).2
  · rw [Fintype.linearIndependent_iff] at hv
    ext i
    refine hv x ?_ i
    ext u
    have := congrFun hx u
    simp only [Matrix.mulVec, dotProduct, e] at this
    simpa [mul_comm] using this

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : SimpleGraph V) [DecidableRel F.Adj]

lemma exists_right_inv {K : Type*} [Field K] (Y Z : Matrix ι V K) (h : Indep F Y Z) :
    ∃ S : Matrix (ι × ι) {e : V × V // F.Adj e.1 e.2} K, tens F Y Z * S = 1 := by
  obtain ⟨L, hL⟩ := exists_left_inv (tens F Y Z)ᵀ (fun x hx => by
    let C : Matrix V V K := Matrix.of fun u v => if h : F.Adj u v then x ⟨(u, v), h⟩ else 0
    have hC : ∀ u v, ¬ F.Adj u v → C u v = 0 := fun u v h => by simp [C, h]
    have hx' : (fun e : {e : V × V // F.Adj e.1 e.2} => C e.1.1 e.1.2) = x := by
      ext e; simp [C, e.2]
    have : C = 0 := h C hC (by
      ext i j
      rw [← vecMul_tens F Y Z C hC (i, j), hx', ← Matrix.mulVec_transpose, hx]; rfl)
    rw [← hx', this]; rfl)
  refine ⟨Lᵀ, ?_⟩
  have := congrArg Matrix.transpose hL
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this

/-- The polynomial certificate. -/
def Psi {R : Type*} [CommRing R] {d : ℕ} (Y Z : Matrix ι V R)
    (S : Matrix (ι × ι) {e : V × V // F.Adj e.1 e.2} R) (L : Matrix (Fin (d + 1)) V R)
    (p : V → Fin d → R) : R :=
  (L * aug p).det * (tens F (proj L Y (aug p)) (proj L Z (aug p)) * S).det

lemma map_Psi {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {d : ℕ} (Y Z : Matrix ι V R)
    (S : Matrix (ι × ι) {e : V × V // F.Adj e.1 e.2} R) (L : Matrix (Fin (d + 1)) V R)
    (p : V → Fin d → R) : φ (Psi F Y Z S L p) =
      Psi F (Y.map φ) (Z.map φ) (S.map φ) (L.map φ) (fun u i => φ (p u i)) := by
  have ha : (aug p).map φ = aug (fun u i => φ (p u i)) := by
    ext u i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [aug]
  have hL : (L * aug p).map φ = L.map φ * aug (fun u i => φ (p u i)) := by
    rw [Matrix.map_mul, ha]
  have hp : ∀ M : Matrix ι V R, (proj L M (aug p)).map φ
      = proj (L.map φ) (M.map φ) (aug (fun u i => φ (p u i))) := by
    intro M
    have hadj : (L * aug p).adjugate.map φ = (L.map φ * aug (fun u i => φ (p u i))).adjugate := by
      rw [← hL]; exact RingHom.map_adjugate φ _
    have hdet : φ (L * aug p).det = (L.map φ * aug (fun u i => φ (p u i))).det := by
      rw [← hL]; exact RingHom.map_det φ _
    unfold proj
    have e : (M * aug p * (L * aug p).adjugate * L).map φ
        = M.map φ * (aug p).map φ * (L * aug p).adjugate.map φ * L.map φ := by
      simp only [Matrix.map_mul]
    rw [← hdet, ← hadj, ← ha, ← e]
    ext i v
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
  have ht : (tens F (proj L Y (aug p)) (proj L Z (aug p))).map φ
      = tens F ((proj L Y (aug p)).map φ) ((proj L Z (aug p)).map φ) := by
    ext e x; simp [tens]
  unfold Psi
  rw [map_mul, RingHom.map_det, RingHom.map_det]
  simp only [RingHom.mapMatrix_apply]
  rw [hL, Matrix.map_mul, ht, hp, hp]

/-- A certificate modulo a prime gives a certificate at every generic real point. -/
lemma good_of_mod {q : ℕ} [Fact q.Prime] {d : ℕ} (Y Z : Matrix ι V (ZMod q)) (hI : Indep F Y Z)
    (p₀ : V → Fin d → ZMod q) (hY : Y * aug p₀ = 0) (hZ : Z * aug p₀ = 0)
    (hp₀ : ∀ x, aug p₀ *ᵥ x = 0 → x = 0) (p : V → EuclideanSpace ℝ (Fin d)) (hp : Generic p) :
    Good F ι p := by
  obtain ⟨S, hS⟩ := exists_right_inv F Y Z hI
  obtain ⟨L, hL⟩ := exists_left_inv _ hp₀
  have lift : ∀ {a b : Type _} (M : Matrix a b (ZMod q)),
      ∃ M' : Matrix a b ℤ, M'.map (Int.castRingHom (ZMod q)) = M := by
    intro a b M
    choose f hf using fun i j => ZMod.intCast_surjective (M i j)
    exact ⟨Matrix.of f, by ext i j; simp [hf]⟩
  have liftS : ∃ M' : Matrix (ι × ι) {e : V × V // F.Adj e.1 e.2} ℤ,
      M'.map (Int.castRingHom (ZMod q)) = S := by
    choose f hf using fun i j => ZMod.intCast_surjective (S i j)
    exact ⟨Matrix.of f, by ext i j; simp [hf]⟩
  have liftL : ∃ M' : Matrix (Fin (d + 1)) V ℤ,
      M'.map (Int.castRingHom (ZMod q)) = L := by
    choose f hf using fun i j => ZMod.intCast_surjective (L i j)
    exact ⟨Matrix.of f, by ext i j; simp [hf]⟩
  obtain ⟨Y1, rfl⟩ := lift Y
  obtain ⟨Z1, rfl⟩ := lift Z
  obtain ⟨S1, rfl⟩ := liftS
  obtain ⟨L1, rfl⟩ := liftL
  let c : ℤ →+* MvPolynomial (V × Fin d) ℤ := MvPolynomial.C
  let P : MvPolynomial (V × Fin d) ℤ := Psi F (Y1.map c) (Z1.map c) (S1.map c) (L1.map c)
    (fun u i => MvPolynomial.X (u, i))
  have ev : ∀ {R : Type _} [CommRing R] (φ : ℤ →+* R) (x : V × Fin d → R),
      MvPolynomial.eval₂Hom φ x P = Psi F (Y1.map φ) (Z1.map φ) (S1.map φ) (L1.map φ)
        (fun u i => x (u, i)) := by
    intro R _ φ x
    simp only [P]
    rw [map_Psi]
    congr 1
    · ext i j; exact MvPolynomial.eval₂Hom_C φ x _
    · ext i j; exact MvPolynomial.eval₂Hom_C φ x _
    · ext i j; exact MvPolynomial.eval₂Hom_C φ x _
    · ext i j; exact MvPolynomial.eval₂Hom_C φ x _
    · ext u i; exact MvPolynomial.eval₂Hom_X' φ x (u, i)
  have hne : P ≠ 0 := by
    intro h0
    have := ev (Int.castRingHom (ZMod q)) (fun x => p₀ x.1 x.2)
    rw [h0, map_zero] at this
    have pr : ∀ M : Matrix ι V (ZMod q), M * aug p₀ = 0 →
        proj (L1.map (Int.castRingHom (ZMod q))) M (aug p₀) = M := by
      intro M hM
      simp only [proj, hM, hL]
      simp
    unfold Psi at this
    rw [pr _ hY, pr _ hZ, hS, hL, Matrix.det_one, Matrix.det_one, one_mul] at this
    exact zero_ne_one this
  have hp' : AlgebraicIndependent ℤ (fun x : V × Fin d => p x.1 x.2) :=
    AlgebraicIndependent.restrictScalars (K := ℚ) (by
      intro a b h; simpa using h) hp
  have hr : MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun x : V × Fin d => p x.1 x.2) P ≠ 0 := by
    intro h0
    apply hne
    apply hp'
    rw [map_zero, ← h0, MvPolynomial.aeval_def]
    rfl
  rw [ev] at hr
  unfold Psi at hr
  obtain ⟨hr1, hr2⟩ := mul_ne_zero_iff.mp hr
  refine ⟨_, _, _, ((L1.map (Int.castRingHom ℝ)) * aug (fun u => (p u : Fin d → ℝ))).det⁻¹ •
    (((L1.map (Int.castRingHom ℝ)) * aug (fun u => (p u : Fin d → ℝ))).adjugate *
      (L1.map (Int.castRingHom ℝ))), proj_mul _ _ _, proj_mul _ _ _, hr2, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hr1,
    one_smul]

/-- **Main theorem.** If `4Δ(F) < m`, `nΔ(F) < m²` and `2m < n`, then the complement of `F` is
generically `(n - 1 - 2m)`-rigid. -/
theorem main (m : ℕ) (h1 : 4 * F.maxDegree < m)
    (h2 : Fintype.card V * F.maxDegree < m ^ 2) (h3 : 2 * m < Fintype.card V) :
    GenericallyRigid Fᶜ (Fintype.card V - 1 - 2 * m) := by
  classical
  intro p hp
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes
    (2 ^ Fintype.card V * 2 ^ Fintype.card V * 2 ^ m + Fintype.card V * (2 * m) + 1)
  haveI : Fact q.Prime := ⟨hprime⟩
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  obtain ⟨Y, Z, hI, hs⟩ := exists_pair (K := ZMod q) F h1 h2 h3 (by rw [hcard]; omega)
  obtain ⟨w, hw, hw0⟩ := exists_nonvanishing (LinearMap.ker (Matrix.fromRows Y Z).mulVecLin)
    (fun u => exists_ker _ u (hs u)) (by
      rw [hcard]
      have : Fintype.card V * 1 ≤ Fintype.card V * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      omega)
  let E : Matrix V V (ZMod q) := Matrix.diagonal w
  have hI' : Indep F (Y * E) (Z * E) := by
    intro C hC h0
    have h4 : E * C * E = 0 := by
      apply hI
      · intro u v huv
        simp [E, Matrix.diagonal_mul, Matrix.mul_diagonal, hC u v huv]
      · rw [← h0, Matrix.transpose_mul, Matrix.diagonal_transpose]
        simp only [E, Matrix.mul_assoc]
    ext u v
    have := congrFun (congrFun h4 u) v
    simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at this
    simpa [hw0 u, hw0 v] using this
  let X : Matrix (Fin m ⊕ Fin m) V (ZMod q) := Matrix.fromRows (Y * E) (Z * E)
  have hX : X = Matrix.fromRows Y Z * E := by
    simp only [X, Matrix.fromRows_mul]
  have one : (fun _ => 1 : V → ZMod q) ∈ LinearMap.ker X.mulVecLin := by
    have e : E *ᵥ (fun _ => 1) = w := by
      ext u; simp [E, Matrix.mulVec_diagonal]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hX, ← Matrix.mulVec_mulVec, e]
    exact hw
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have fr : Fintype.card V - 1 - 2 * m + 1 ≤ Module.finrank (ZMod q) (LinearMap.ker X.mulVecLin) := by
    have a := X.mulVecLin.finrank_range_add_finrank_ker
    have b := Submodule.finrank_le (LinearMap.range X.mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card] at a b
    simp only [Fintype.card_sum, Fintype.card_fin] at b
    omega
  obtain ⟨p₀, hW, hp₀⟩ := exists_points _ one fr
  have hXp : X * aug p₀ = 0 := by
    ext i k
    have := congrFun (LinearMap.mem_ker.mp (hW k)) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hXp' : ∀ i k, ((X * aug p₀) i k) = 0 := fun i k => by rw [hXp]; rfl
  refine (good_of_mod F (Y * E) (Z * E) hI' p₀ ?_ ?_ hp₀ p hp).rigid
  · ext i k; exact hXp' (Sum.inl i) k
  · ext i k; exact hXp' (Sum.inr i) k

end transfer

/-- Lower bound for the rigidity dimension. -/
lemma le_rig {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (hd : d ≤ n - 1)
    (h : GenericallyRigid G d) : d ≤ rig G :=
  le_csSup ⟨n - 1, fun _ hx => hx.1⟩ ⟨hd, h⟩

lemma rig_le {n : ℕ} (G : SimpleGraph (Fin n)) : rig G ≤ n - 1 := by
  refine csSup_le' ?_
  intro x hx
  exact hx.1

/-- Uniform quantitative form: for every `ε`, if `n` is large then every `F` with
`Δ(F) ≤ D n` satisfies `|rig(Fᶜ) - n| ≤ ε n`. -/
lemma eps_form (D : ℕ → ℝ) (hD : D =o[Filter.atTop] (fun n : ℕ => (n : ℝ))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      (F.maxDegree : ℝ) ≤ D n → |(rig Fᶜ : ℝ) - n| ≤ ε * n := by
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have h1 := hD.bound (show (0 : ℝ) < δ ^ 2 / 100 by positivity)
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 100 / δ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2] with n h1 h2 F _ hF
  have hn : 100 ≤ δ * n := by rwa [div_le_iff₀' hδ0] at h2
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    rw [this] at hn; norm_num at hn
  have hF' : (F.maxDegree : ℝ) ≤ δ ^ 2 / 100 * n := by
    refine hF.trans ((le_abs_self _).trans ?_)
    simpa using h1
  set m := ⌊δ * n / 3⌋₊ with hm
  have m1 : (m : ℝ) ≤ δ * n / 3 := Nat.floor_le (by positivity)
  have m2 : δ * n / 3 < m + 1 := Nat.lt_floor_add_one _
  have m3 : δ * n / 4 ≤ m := by linarith
  have hsq : δ ^ 2 * n ≤ δ * n := by nlinarith
  have c1 : 4 * F.maxDegree < m := by
    have : (4 * F.maxDegree : ℝ) < m := by nlinarith
    exact_mod_cast this
  have c2 : Fintype.card (Fin n) * F.maxDegree < m ^ 2 := by
    rw [Fintype.card_fin]
    have a : (n : ℝ) * F.maxDegree ≤ δ ^ 2 / 100 * n * n := by nlinarith
    have b : (δ * n / 4) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) m3 2
    have c : 0 < δ ^ 2 * n * n := by positivity
    have : (n : ℝ) * F.maxDegree < (m : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this
  have hδn : δ * n ≤ n := by nlinarith
  have c3 : 2 * m + 1 < n := by
    have : (2 * m + 1 : ℝ) < n := by linarith
    exact_mod_cast this
  have key := main F m c1 c2 (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at key
  have low := le_rig Fᶜ (n - 1 - 2 * m) (by omega) key
  have up := rig_le Fᶜ
  have low' : n ≤ rig Fᶜ + 1 + 2 * m := by omega
  have low'' : (n : ℝ) ≤ rig Fᶜ + 1 + 2 * m := by exact_mod_cast low'
  have up' : (rig Fᶜ : ℝ) ≤ n := by exact_mod_cast (by omega : rig Fᶜ ≤ n)
  have hεn : δ * n ≤ ε * n := by nlinarith
  rw [abs_le]
  constructor <;> linarith

theorem solution : Statement := by
  classical
  intro D hD
  -- the worst relative error at `n`
  let T : ℕ → Set ℝ := fun n => {x | ∃ F : SimpleGraph (Fin n), (F.maxDegree : ℝ) ≤ D n ∧
    x = |(rig Fᶜ : ℝ) - n| / n}
  have hb : ∀ n, ∀ x ∈ T n, 0 ≤ x := by
    rintro n x ⟨F, -, rfl⟩; positivity
  have hfin : ∀ n, BddAbove (T n) := by
    intro n
    refine Set.Finite.bddAbove (Set.Finite.subset
      (Set.finite_range fun F : SimpleGraph (Fin n) => |(rig Fᶜ : ℝ) - n| / n) ?_)
    rintro x ⟨F, -, rfl⟩
    exact ⟨F, rfl⟩
  refine ⟨fun n => sSup (T n), ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eps_form D hD (ε / 2) (by positivity), Filter.eventually_gt_atTop 0] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have a : 0 ≤ sSup (T n) := Real.sSup_nonneg (hb n)
    have b : sSup (T n) ≤ ε / 2 := by
      refine Real.sSup_le ?_ (by positivity)
      rintro x ⟨F, hF, rfl⟩
      rw [div_le_iff₀ hn']
      convert h F (by convert hF)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg a]
    linarith
  · intro n F _ hF
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := rig_le Fᶜ
      have : rig Fᶜ = 0 := by omega
      simp [this]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← div_le_iff₀ hn']
    exact le_csSup (hfin n) ⟨F, by convert hF, rfl⟩
