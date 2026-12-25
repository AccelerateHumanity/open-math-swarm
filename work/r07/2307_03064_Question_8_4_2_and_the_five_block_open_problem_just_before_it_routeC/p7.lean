
lemma Dg_reindex (U : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Dg (U.submatrix id σ) (e ∘ σ) = Dg U e := by
  unfold Dg
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp σ (fun k => (U * diagonal (fun i => ((e i : ℝ) : ℂ))) i k * Uᴴ k j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  rfl

lemma spec (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.PosSemidef) :
    ∃ (Z : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℝ), Zᴴ * Z = 1 ∧ Z * Zᴴ = 1 ∧ Antitone s ∧
      (∀ j, 0 ≤ s j) ∧ S = Dg Z s := by
  let e := hS.1.eigenvalues
  let σ := Tuple.sort (fun j => - e j)
  let U : Matrix (Fin n) (Fin n) ℂ := hS.1.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hS.1.eigenvectorUnitary.2)
  have h1 : (U.submatrix id σ)ᴴ * U.submatrix id σ = 1 := by
    ext i j
    have : ((U.submatrix id σ)ᴴ * U.submatrix id σ) i j = (Uᴴ * U) (σ i) (σ j) := rfl
    rw [this, hU1, Matrix.one_apply, Matrix.one_apply]
    simp
  refine ⟨U.submatrix id σ, e ∘ σ, h1, mul_eq_one_comm.mp h1, ?_, fun j => hS.eigenvalues_nonneg _, ?_⟩
  · intro a b hab
    have := Tuple.monotone_sort (fun j => - e j) hab
    simpa using this
  · have h3 := hS.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h3
    change S = U * _ * Uᴴ at h3
    rw [Dg_reindex]
    exact h3

lemma Dg_tr (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Zᴴ * Z = 1) (s : Fin n → ℝ) :
    (Dg Z s).trace = ((∑ j, s j : ℝ) : ℂ) := by
  rw [Dg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZ, Matrix.one_mul, Matrix.trace_diagonal]
  push_cast; rfl

lemma tiled_trace {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ)
    (E : κ → Matrix (Fin n) (Fin n) ℂ) (h : Tiled B E) :
    ((∑ k, B k)ᴴ * ∑ k, B k).trace = ∑ k, ((B k)ᴴ * B k).trace := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single k]
  · intro k' _ hk
    rcases h.orth k k' (Ne.symm hk) with h1 | h1
    · rw [h1]; simp
    · have h2 : E k' * E k = 0 := by
        have := congrArg Matrix.conjTranspose h1
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, h.herm, h.herm] at this
      rw [← h.supp k, ← h.supp k', Matrix.conjTranspose_mul, h.herm, Matrix.mul_assoc,
        Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h2]
      simp
  · simp

lemma main_one {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ)
    (E : κ → Matrix (Fin n) (Fin n) ℂ) (h : Tiled B E)
    (htr : ((∑ k, B k)ᴴ * ∑ k, B k).trace = 1) :
    ∃ W : κ → Matrix (Fin n) (Fin n) ℂ, (∀ k, (W k)ᴴ * W k = 1) ∧
      (∑ k, B k)ᴴ * ∑ k, B k = ∑ k, W k * ((B k)ᴴ * B k) * (W k)ᴴ := by
  obtain ⟨Z₀, s₀, a1, a2, a3, a4, a5⟩ := spec _ (Matrix.posSemidef_conjTranspose_mul_self (∑ k, B k))
  choose Z s b1 b2 b3 b4 b5 using fun k => spec _ (Matrix.posSemidef_conjTranspose_mul_self (B k))
  have hsum₀ : ∑ _k : Unit, ∑ j, s₀ j = 1 := by
    have := htr
    rw [a5, Dg_tr _ a1] at this
    simpa using (by exact_mod_cast this : ∑ j, s₀ j = 1)
  have hsum : ∑ k, ∑ j, s k j = 1 := by
    have := htr
    rw [tiled_trace B E h, Finset.sum_congr rfl fun k _ => by rw [b5 k, Dg_tr _ (b1 k)]] at this
    exact_mod_cast this
  obtain ⟨V₀, V, c1, c2, c3⟩ := core B E h htr (fun _ => Z₀) Z (fun _ => a1) b1 (fun _ => s₀) s
    (fun _ => a4) b4 (fun _ => a3) b3 hsum₀ hsum (fun _ => a5) b5
  have d1 : (V₀ ())ᴴ * V₀ () = 1 := Matrix.mem_unitaryGroup_iff'.mp (c1 ())
  have d2 : ∀ k, (V k)ᴴ * V k = 1 := fun k => Matrix.mem_unitaryGroup_iff'.mp (c2 k)
  have d3 : V₀ () * (V₀ ())ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (c1 ())
  let Q := Z₀ * (V₀ ())ᴴ
  have hQ : Qᴴ * Q = 1 := by
    simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z₀ᴴ, a1, Matrix.one_mul, d3]
  refine ⟨fun k => Q * V k * (Z k)ᴴ, fun k => ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul Q, Matrix.conjTranspose_mul (Q * V k), Matrix.conjTranspose_conjTranspose]
    calc _ = Z k * ((V k)ᴴ * (Qᴴ * Q) * V k) * (Z k)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, d2, Matrix.mul_one, b2]
  · have e1 : ∀ k, Q * V k * (Z k)ᴴ * ((B k)ᴴ * B k) * (Q * V k * (Z k)ᴴ)ᴴ =
        Q * (V k * diagonal (fun j => ((s k j : ℝ) : ℂ)) * (V k)ᴴ) * Qᴴ := by
      intro k
      rw [b5 k, Dg]
      simp only [Matrix.conjTranspose_mul (Q * V k), Matrix.conjTranspose_mul Q, Matrix.conjTranspose_conjTranspose]
      calc _ = Q * V k * ((Z k)ᴴ * Z k) * diagonal (fun j => ((s k j : ℝ) : ℂ)) * ((Z k)ᴴ * Z k) *
            (V k)ᴴ * Qᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [b1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun k _ => e1 k, ← Matrix.sum_mul, ← Matrix.mul_sum]
    change _ = Q * Hs V s * Qᴴ
    have e2 : Hs V₀ (fun _ => s₀) = V₀ () * diagonal (fun j => ((s₀ j : ℝ) : ℂ)) * (V₀ ())ᴴ := by
      simp [Hs]
    rw [← c3, a5, e2, Dg]
    simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = Z₀ * ((V₀ ())ᴴ * V₀ ()) * diagonal (fun j => ((s₀ j : ℝ) : ℂ)) * ((V₀ ())ᴴ * V₀ ()) * Z₀ᴴ := by
          rw [d1, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

lemma main {m : Type*} [Fintype m] (B : κ → Matrix m (Fin n) ℂ)
    (E : κ → Matrix (Fin n) (Fin n) ℂ) (h : Tiled B E) :
    ∃ W : κ → Matrix (Fin n) (Fin n) ℂ, (∀ k, (W k)ᴴ * W k = 1) ∧
      (∑ k, B k)ᴴ * ∑ k, B k = ∑ k, W k * ((B k)ᴴ * B k) * (W k)ᴴ := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (∑ k, B k)).trace_nonneg
  obtain ⟨hp1, hp2⟩ := Complex.nonneg_iff.mp hp
  set T := ((∑ k, B k)ᴴ * ∑ k, B k).trace with hT
  have hTr : T = (T.re : ℂ) := Complex.ext (by simp) (by simp [← hp2])
  rcases hp1.eq_or_lt with h0 | h0
  · have hT0 : T = 0 := by rw [hTr, ← h0]; simp
    have hz : ∀ k, ((B k)ᴴ * B k).trace = 0 := by
      have h1 := tiled_trace B E h
      rw [← hT, hT0] at h1
      intro k
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        (Matrix.posSemidef_conjTranspose_mul_self (B k)).trace_nonneg)).mp h1.symm k (Finset.mem_univ k)
    have hB : ∀ k, B k = 0 := fun k => Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (hz k)
    refine ⟨fun _ => 1, by simp, by simp [hB]⟩
  · set c : ℝ := (Real.sqrt T.re)⁻¹ with hc
    have hc0 : c ≠ 0 := by positivity
    have hcc : c * c * T.re = 1 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    have hmul : ∀ X : Matrix m (Fin n) ℂ, ((c:ℂ) • X)ᴴ * ((c:ℂ) • X) = ((c * c : ℝ) : ℂ) • (Xᴴ * X) := by
      intro X
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp
    have hs : ∑ k, (c:ℂ) • B k = (c:ℂ) • ∑ k, B k := (Finset.smul_sum).symm
    have h' : Tiled (fun k => (c:ℂ) • B k) E := by
      refine ⟨h.herm, fun k => ?_, fun k k' hk => ?_⟩
      · rw [Matrix.smul_mul, h.supp]
      · rcases h.orth k k' hk with h1 | h1
        · left; rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h1]; simp
        · right; exact h1
    obtain ⟨W, w1, w2⟩ := main_one _ E h' (by
      rw [hs, hmul, Matrix.trace_smul, ← hT, hTr, smul_eq_mul, ← Complex.ofReal_mul, hcc]; simp)
    refine ⟨W, w1, ?_⟩
    rw [hs, hmul] at w2
    simp only [hmul, Matrix.mul_smul, Matrix.smul_mul] at w2
    rw [← Finset.smul_sum] at w2
    exact smul_right_injective _ (by exact_mod_cast mul_ne_zero hc0 hc0) w2

end

open scoped MatrixOrder in
/-- `|X| = (X* X)^{1/2}`, the absolute value of a rectangular complex matrix
(the positive semidefinite square root of `X* X`). -/
noncomputable def absM {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  CFC.sqrt (Xᴴ * X)

open scoped MatrixOrder in
lemma absM_sq {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℂ) : absM X ^ 2 = Xᴴ * X :=
  CFC.sq_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
