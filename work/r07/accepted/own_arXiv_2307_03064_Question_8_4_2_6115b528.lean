import Mathlib

/-! Bourin–Lee, arXiv:2307.03064, Question 8.4.2: the Pythagorean theorem for partitioned matrices holds
for every partitioning into rectangular blocks. -/

namespace Swarm

open Matrix Finset Filter Topology


/-! ### Linear algebra lemma -/
section LemB
variable {S V : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

lemma overlap (J : V →ₗ[ℂ] S) (m : S →ₗ[ℂ] V) (Φs Ds : S →ₗ[ℂ] S) (Φ D' : V →ₗ[ℂ] V)
    (hΦs : Φs.IsSymmetric) (hDs : Ds.IsSymmetric) (hΦ : Φ.IsSymmetric)
    (hc : Φs ∘ₗ Ds = Ds ∘ₗ Φs) (hm : m ∘ₗ Φs = Φ ∘ₗ m) (hJ : Ds ∘ₗ J = J ∘ₗ D')
    (hmJ : m ∘ₗ J = LinearMap.id) (δ : ℝ)
    (hpos : ∀ s, δ * ‖s‖ ^ 2 ≤ (inner ℂ s (Φs s + Ds s)).re)
    (α β : ℝ) (y z : V) (hy : D' y = (α : ℂ) • y) (hz : Φ z = (β : ℂ) • z)
    (hyz : inner ℂ z y ≠ 0) : δ ≤ α + β := by
  by_contra hlt
  push Not at hlt
  set w := LinearMap.adjoint m z with hw
  have hwe : Φs w = (β : ℂ) • w := by
    apply ext_inner_right ℂ
    intro s
    have h1 : m (Φs s) = Φ (m s) := LinearMap.congr_fun hm s
    rw [hΦs, hw, LinearMap.adjoint_inner_left, h1, ← hΦ, hz, inner_smul_left, inner_smul_left,
      LinearMap.adjoint_inner_left]
  let K : Submodule ℂ S := LinearMap.ker (Φs - (β : ℂ) • LinearMap.id)
  have hK : ∀ s, s ∈ K ↔ Φs s = (β : ℂ) • s := by
    intro s; simp [K, sub_eq_zero]
  let G : S →ₗ[ℂ] S := Ds - (α : ℂ) • LinearMap.id
  have hG : ∀ s ∈ K, G s ∈ K := by
    intro s hs
    rw [hK] at hs ⊢
    have h1 : Φs (Ds s) = Ds (Φs s) := LinearMap.congr_fun hc s
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      h1, hs, smul_sub]
    rw [smul_comm]
  have hinj : Function.Injective (G.restrict hG) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h1 : Ds (s : S) = (α : ℂ) • (s : S) := by
      have := congrArg Subtype.val hs
      simpa [G, sub_eq_zero] using this
    have h2 := (hK s).1 s.2
    have h3 := hpos s
    rw [h1, h2, ← add_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at h3
    have h4 : (((β : ℂ) + α) * (((‖(s : S)‖ : ℝ) : ℂ)) ^ 2).re = (β + α) * ‖(s : S)‖ ^ 2 := by
      norm_cast
    have h5 : δ * ‖(s : S)‖ ^ 2 ≤ (β + α) * ‖(s : S)‖ ^ 2 := by
      rw [← h4]; exact h3
    have h6 : ‖(s : S)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖(s : S)‖]
    have h7 : ‖(s : S)‖ = 0 := by nlinarith [norm_nonneg (s : S)]
    exact Subtype.ext (norm_eq_zero.1 h7)
  obtain ⟨w', hw'⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨w, (hK w).2 hwe⟩
  have h8 : G (w' : S) = w := congrArg Subtype.val hw'
  apply hyz
  have h9 : m (J y) = y := LinearMap.congr_fun hmJ y
  have h10 : Ds (J y) = (α : ℂ) • J y := by
    have := LinearMap.congr_fun hJ y
    simp only [LinearMap.comp_apply, hy, map_smul] at this
    exact this
  calc inner ℂ z y = inner ℂ w (J y) := by rw [hw, LinearMap.adjoint_inner_left, h9]
    _ = inner ℂ (Ds w' - (α : ℂ) • (w' : S)) (J y) := by rw [← h8]; simp [G]
    _ = 0 := by
      rw [inner_sub_left, hDs, h10, inner_smul_left, inner_smul_right]; simp

lemma lemB (J : V →ₗ[ℂ] S) (m : S →ₗ[ℂ] V) (Φs Ds : S →ₗ[ℂ] S) (Φ D' : V →ₗ[ℂ] V)
    (hΦs : Φs.IsSymmetric) (hDs : Ds.IsSymmetric) (hΦ : Φ.IsSymmetric) (hD' : D'.IsSymmetric)
    (pΦ : ∀ v, 0 ≤ (inner ℂ v (Φ v)).re) (pD' : ∀ v, 0 ≤ (inner ℂ v (D' v)).re)
    (hc : Φs ∘ₗ Ds = Ds ∘ₗ Φs) (hm : m ∘ₗ Φs = Φ ∘ₗ m) (hJ : Ds ∘ₗ J = J ∘ₗ D')
    (hmJ : m ∘ₗ J = LinearMap.id) (δ : ℝ) 
    (hpos : ∀ s, δ * ‖s‖ ^ 2 ≤ (inner ℂ s (Φs s + Ds s)).re) (v : V) :
    δ / 2 * ‖v‖ ^ 2 ≤ (inner ℂ v (Φ v)).re + (inner ℂ v (D' v)).re := by
  classical
  let n := Module.finrank ℂ V
  let z := hΦ.eigenvectorBasis (rfl : Module.finrank ℂ V = n)
  let b := hΦ.eigenvalues (rfl : Module.finrank ℂ V = n)
  let y := hD'.eigenvectorBasis (rfl : Module.finrank ℂ V = n)
  let a := hD'.eigenvalues (rfl : Module.finrank ℂ V = n)
  have hz : ∀ i, Φ (z i) = (b i : ℂ) • z i := fun i => hΦ.apply_eigenvectorBasis rfl i
  have hy : ∀ i, D' (y i) = (a i : ℂ) • y i := fun i => hD'.apply_eigenvectorBasis rfl i
  have key : ∀ i j, inner ℂ (z i) (y j) ≠ 0 → δ ≤ a j + b i := fun i j h =>
    overlap J m Φs Ds Φ D' hΦs hDs hΦ hc hm hJ hmJ δ hpos (a j) (b i) (y j) (z i) (hy j) (hz i) h
  -- quadratic forms
  have quad : ∀ (F : V →ₗ[ℂ] V) (hF : F.IsSymmetric) (e : OrthonormalBasis (Fin n) ℂ V)
      (c : Fin n → ℝ), (∀ i, F (e i) = (c i : ℂ) • e i) →
      (inner ℂ v (F v)).re = ∑ i, c i * ‖inner ℂ (e i) v‖ ^ 2 := by
    intro F hF e c he
    rw [← OrthonormalBasis.sum_inner_mul_inner e v (F v), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hF, he, inner_smul_left, ← inner_conj_symm v (e i)]
    have : (starRingEnd ℂ) (inner ℂ (e i) v) * ((starRingEnd ℂ) (c i : ℂ) * inner ℂ (e i) v)
       = (c i : ℂ) * ((starRingEnd ℂ) (inner ℂ (e i) v) * inner ℂ (e i) v) := by
      rw [Complex.conj_ofReal]; ring
    rw [this, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  have eigpos : ∀ (F : V →ₗ[ℂ] V) (e : OrthonormalBasis (Fin n) ℂ V)
      (c : Fin n → ℝ), (∀ i, F (e i) = (c i : ℂ) • e i) → (∀ v, 0 ≤ (inner ℂ v (F v)).re) →
      ∀ i, 0 ≤ c i := by
    intro F e c he hp i
    have := hp (e i)
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K] at this
    simpa using this
  have hb := eigpos Φ z b hz pΦ
  have ha := eigpos D' y a hy pD'
  rw [quad Φ hΦ z b hz, quad D' hD' y a hy]
  set v' : V := ∑ j ∈ univ.filter (fun j => δ / 2 ≤ a j), inner ℂ (y j) v • y j with hv'
  have hnv' : ‖v'‖ ^ 2 = ∑ j ∈ univ.filter (fun j => δ / 2 ≤ a j), ‖inner ℂ (y j) v‖ ^ 2 := by
    rw [← OrthonormalBasis.sum_sq_norm_inner_right y v', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv', inner_sum]
    simp only [inner_smul_right, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  have hlow : ∀ i, b i < δ / 2 → inner ℂ (z i) v = inner ℂ (z i) v' := by
    intro i hi
    conv_lhs => rw [← y.sum_repr v]
    rw [hv', inner_sum, inner_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [y.repr_apply_apply]
    · rw [inner_smul_right]
      by_cases h0 : inner ℂ (z i) (y j) = 0
      · rw [h0, mul_zero]
      · have := key i j h0; push Not at h; linarith
  have h1 : δ / 2 * ‖v'‖ ^ 2 ≤ ∑ j, a j * ‖inner ℂ (y j) v‖ ^ 2 := by
    rw [hnv', Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right h (by positivity)
    · exact mul_nonneg (ha j) (by positivity)
  by_cases hδ : δ ≤ 0
  · have : 0 ≤ ∑ i, b i * ‖inner ℂ (z i) v‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (by positivity)
    have h2 : 0 ≤ ∑ i, a i * ‖inner ℂ (y i) v‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (by positivity)
    nlinarith [sq_nonneg ‖v‖]
  push Not at hδ
  have h2 : ‖v‖ ^ 2 ≤ ∑ i, (2 / δ * (b i * ‖inner ℂ (z i) v‖ ^ 2) + ‖inner ℂ (z i) v'‖ ^ 2) := by
    rw [← OrthonormalBasis.sum_sq_norm_inner_right z v]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : b i < δ / 2
    · rw [← hlow i h]
      have := mul_nonneg (div_pos two_pos hδ).le (mul_nonneg (hb i) (sq_nonneg ‖inner ℂ (z i) v‖))
      linarith
    · push Not at h
      have h3 : 1 ≤ 2 / δ * b i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖inner ℂ (z i) v‖)
      nlinarith [sq_nonneg ‖inner ℂ (z i) v'‖]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_right z v'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hδ).le
  have h4 : δ / 2 * (2 / δ * ∑ i, b i * ‖inner ℂ (z i) v‖ ^ 2 + ‖v'‖ ^ 2)
     = ∑ i, b i * ‖inner ℂ (z i) v‖ ^ 2 + δ / 2 * ‖v'‖ ^ 2 := by
    field_simp
  linarith
end LemB


/-! ### Casimir elements -/
section LemC
variable {N : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]

/-- sum of squares of (trace of powers minus prescribed values) -/
noncomputable def cas (L : ℕ) (h : ℕ → ℝ) (T : Matrix (Fin N) (Fin N) R) : R :=
  ∑ j ∈ range L, (trace (T ^ j) - algebraMap ℂ R (h j)) ^ 2

lemma map_cas {R' : Type*} [Ring R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R') (L : ℕ) (h : ℕ → ℝ)
    (T : Matrix (Fin N) (Fin N) R) : f (cas L h T) = cas L h (T.map f) := by
  simp only [cas, map_sum, map_pow, map_sub, AlgHom.commutes]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (T.map f) ^ j = (T ^ j).map f := by
    have := (map_pow (f.mapMatrix (m := Fin N)) T j).symm
    simpa using this
  rw [this]
  simp [trace, map_sum]

lemma comm_pow (T : Matrix (Fin N) (Fin N) R) (ε : ℂ)
    (h : ∀ a b c d, T a b * T c d - T c d * T a b =
      ε • ((if b = c then T a d else 0) - (if a = d then T c b else 0))) (j : ℕ) (a b c d : Fin N) :
    T a b * (T ^ j) c d - (T ^ j) c d * T a b =
      ε • ((if b = c then (T ^ j) a d else 0) - (if a = d then (T ^ j) c b else 0)) := by
  induction j generalizing c d with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h1 : c = d <;> by_cases h2 : b = c <;> by_cases h3 : a = d <;> simp_all
    all_goals (intro h; simp_all)
  | succ j ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have : ∀ e, T a b * ((T ^ j) c e * T e d) - (T ^ j) c e * T e d * T a b
        = (T a b * (T ^ j) c e - (T ^ j) c e * T a b) * T e d
          + (T ^ j) c e * (T a b * T e d - T e d * T a b) := by intro e; noncomm_ring
    simp only [this, ih, h, Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm,
      ← Finset.smul_sum, ← smul_add]
    congr 1
    simp only [sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e1 : ∀ (p : Prop) [Decidable p] (f : Fin N → R),
        (∑ x, if p then f x else 0) = if p then ∑ x, f x else 0 := by
      intro p _ f; split_ifs <;> simp
    rw [e1, e1]
    abel

lemma comm_cas (T : Matrix (Fin N) (Fin N) R) (ε : ℂ)
    (h : ∀ a b c d, T a b * T c d - T c d * T a b =
      ε • ((if b = c then T a d else 0) - (if a = d then T c b else 0)))
    (L : ℕ) (g : ℕ → ℝ) (a b : Fin N) : Commute (T a b) (cas L g T) := by
  refine Commute.sum_right _ _ _ fun j _ => Commute.pow_right (Commute.sub_right ?_ ?_) _
  · rw [commute_iff_eq, ← sub_eq_zero, trace, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    simp only [diag_apply, comm_pow T ε h, ← Finset.smul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, smul_zero]
  · exact (Algebra.commutes _ _).symm

lemma commute_cas_of (x : R) (T : Matrix (Fin N) (Fin N) R) (h : ∀ a b, Commute x (T a b))
    (L : ℕ) (g : ℕ → ℝ) : Commute x (cas L g T) := by
  have hp : ∀ j a b, Commute x ((T ^ j) a b) := by
    intro j
    induction j with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ j ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Commute.sum_right _ _ _ fun e _ => (ih a e).mul_right (h e b)
  refine Commute.sum_right _ _ _ fun j _ => Commute.pow_right (Commute.sub_right ?_ ?_) _
  · exact Commute.sum_right _ _ _ fun e _ => hp j e e
  · exact (Algebra.commutes _ _).symm

omit [Algebra ℂ R] in
lemma trace_pow_star [StarRing R] (T : Matrix (Fin N) (Fin N) R) (hT : Tᴴ = T) (j : ℕ) :
    star (trace (T ^ j)) = trace (T ^ j) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, hT]

/-- equal spectra from power sums -/
lemma eig_eq (M H : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) (hH : H.IsHermitian)
    (h : ∀ j < 2 * N + 1, trace (M ^ j) = trace (H ^ j)) : hM.eigenvalues = hH.eigenvalues := by
  have tp : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) (j : ℕ),
      trace (M ^ j) = ∑ i, ((hM.eigenvalues i : ℂ)) ^ j := by
    intro M hM j
    conv_lhs => rw [hM.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, trace_diagonal]
    simp
  have poly : ∀ p : Polynomial ℂ, p.natDegree < 2 * N + 1 →
      ∑ i, p.eval (hM.eigenvalues i : ℂ) = ∑ i, p.eval (hH.eigenvalues i : ℂ) := by
    intro p hp
    simp only [Polynomial.eval_eq_sum_range' hp]
    rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← tp M hM, ← tp H hH, h j (Finset.mem_range.1 hj)]
  rw [hM.eigenvalues_eq_eigenvalues_iff hH, hM.charpoly_eq, hH.charpoly_eq]
  set f : Fin N → ℂ := fun i => (hM.eigenvalues i : ℂ) with hf
  set g : Fin N → ℂ := fun i => (hH.eigenvalues i : ℂ) with hg
  have hms : univ.val.map f = univ.val.map g := by
    ext c
    let s : Finset ℂ := insert c (univ.image f ∪ univ.image g)
    have hcs : c ∈ s := Finset.mem_insert_self _ _
    have hcard : s.card ≤ 2 * N + 1 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have h1 := Finset.card_union_le (univ.image f) (univ.image g)
      have h2 := Finset.card_image_le (s := (univ : Finset (Fin N))) (f := f)
      have h3 := Finset.card_image_le (s := (univ : Finset (Fin N))) (f := g)
      simp only [Finset.card_univ, Fintype.card_fin] at h2 h3
      omega
    let p := Lagrange.basis s id c
    have hpd : p.natDegree < 2 * N + 1 := by
      have h1 : p.natDegree = s.card - 1 :=
        Lagrange.natDegree_basis (Function.injective_id.injOn) hcs
      have h2 : 0 < s.card := Finset.card_pos.2 ⟨c, hcs⟩
      omega
    have ev : ∀ x ∈ s, p.eval x = if c = x then 1 else 0 := by
      intro x hx
      split_ifs with h
      · subst h
        exact Lagrange.eval_basis_self (v := id) (Function.injective_id.injOn) hcs
      · exact Lagrange.eval_basis_of_ne (v := id) h hx
    have h1 := poly p hpd
    have e1 : ∀ i, p.eval (f i) = if c = f i then 1 else 0 := fun i => ev _ (by simp [s])
    have e2 : ∀ i, p.eval (g i) = if c = g i then 1 else 0 := fun i => ev _ (by simp [s])
    change ∑ i, p.eval (f i) = ∑ i, p.eval (g i) at h1
    simp only [e1, e2, Finset.sum_boole] at h1
    rw [Multiset.count_map, Multiset.count_map]
    exact_mod_cast h1
  have := congrArg (fun m : Multiset ℂ => (m.map (fun a => Polynomial.X - Polynomial.C a)).prod) hms
  simp only [Multiset.map_map] at this
  exact this
end LemC


/-! ### Classical limit -/
section LemL
variable {ι : Type} {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)]

/-- the value of a noncommutative polynomial at the `n`-th family of operators -/
noncomputable abbrev ev (t : ∀ n, ι → (E n →L[ℂ] E n)) (n : ℕ) :
    FreeAlgebra ℂ ι →ₐ[ℂ] (E n →L[ℂ] E n) := FreeAlgebra.lift ℂ (t n)

lemma ev_bdd (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C)
    (w : FreeAlgebra ℂ ι) : ∃ K, ∀ n, ‖ev t n w‖ ≤ K := by
  induction w with
  | grade0 r =>
    refine ⟨‖r‖, fun n => ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    refine (norm_smul_le _ _).trans ?_
    have : ‖(1 : E n →L[ℂ] E n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg r]
  | grade1 x => exact ⟨C, fun n => by simpa [ev] using hC n x⟩
  | mul a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A * B, fun n => ?_⟩
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (hA n) (hB n) (norm_nonneg _)
      ((norm_nonneg _).trans (hA n)))
  | add a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B, fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hA n) (hB n))

/-- norm of the limit along an ultrafilter -/
noncomputable def nu (t : ∀ n, ι → (E n →L[ℂ] E n)) (w : FreeAlgebra ℂ ι) : ℝ :=
  limUnder (hyperfilter ℕ : Filter ℕ) (fun n => ‖ev t n w‖)

lemma nu_tendsto (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C)
    (w : FreeAlgebra ℂ ι) :
    Tendsto (fun n => ‖ev t n w‖) (hyperfilter ℕ : Filter ℕ) (𝓝 (nu t w)) := by
  obtain ⟨K, hK⟩ := ev_bdd t C hC w
  apply tendsto_nhds_limUnder
  have hcomp : IsCompact (Set.Icc (0 : ℝ) K) := isCompact_Icc
  obtain ⟨x, _, hx⟩ := hcomp.ultrafilter_le_nhds ((hyperfilter ℕ).map (fun n => ‖ev t n w‖))
    (by
      rw [le_principal_iff]
      exact Filter.Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ))
        (fun n => ⟨norm_nonneg _, hK n⟩))
  exact ⟨x, hx⟩

/-- the seminormed ring structure given by the limit norm -/
@[reducible] noncomputable def limRing (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C) :
    SeminormedRing (FreeAlgebra ℂ ι) :=
  let p : AddGroupSeminorm (FreeAlgebra ℂ ι) :=
    { toFun := nu t
      map_zero' := tendsto_nhds_unique (nu_tendsto t C hC 0) (by simp)
      add_le' := fun a b => le_of_tendsto_of_tendsto (nu_tendsto t C hC (a + b))
        ((nu_tendsto t C hC a).add (nu_tendsto t C hC b))
        (Filter.Eventually.of_forall fun n => by
          simp only [map_add]; exact norm_add_le _ _)
      neg' := fun a => by simp [nu] }
  { (inferInstance : Ring (FreeAlgebra ℂ ι)), p.toSeminormedAddCommGroup with
    norm_mul_le := fun a b => le_of_tendsto_of_tendsto (nu_tendsto t C hC (a * b))
        ((nu_tendsto t C hC a).mul (nu_tendsto t C hC b))
        (Filter.Eventually.of_forall fun n => by
          simp only [map_mul]; exact norm_mul_le _ _) }

/-- characters of a complete normed ring whose multiplication is commutative -/
theorem char_ban {B : Type} [NormedRing B] [CompleteSpace B] (hcB : ∀ x y : B, x * y = y * x)
    (i : ℂ →+* B) (hi : ∀ r, ‖i r‖ = ‖r‖) (b : B)
    {F : Type} (q : F → B) (hd : DenseRange q) (hinv : ∀ w, 1 ≤ ‖q w * b - 1‖) :
    ∃ χ : B →+* ℂ, (∀ r, χ (i r) = r) ∧ (∀ x, ‖χ x‖ ≤ ‖x‖) ∧ χ b = 0 := by
  have hb : ¬ IsUnit b := by
    intro h
    obtain ⟨c, hc⟩ := h.exists_left_inv
    have hcont : Continuous (fun x : B => ‖x * b - 1‖) :=
      ((continuous_id.mul continuous_const).sub continuous_const).norm
    have hopen : IsOpen {x : B | ‖x * b - 1‖ < 1} := isOpen_lt hcont continuous_const
    obtain ⟨w, hw⟩ := hd.exists_mem_open hopen ⟨c, by
      change ‖c * b - 1‖ < 1
      rw [hc, sub_self, norm_zero]; exact one_pos⟩
    exact absurd (hinv w) (not_le.2 hw)
  letI iB : NormedCommRing B := { (inferInstance : NormedRing B) with mul_comm := hcB }
  letI iA : Algebra ℂ B := i.toAlgebra
  have halg : ∀ r : ℂ, algebraMap ℂ B r = i r := fun r => rfl
  letI iNA : NormedAlgebra ℂ B :=
    { iA with
      norm_smul_le := fun r x => by
        rw [Algebra.smul_def, ← hi r]
        exact norm_mul_le _ _ }
  haveI : NormOneClass B := ⟨by
    have := hi 1
    rw [map_one] at this
    rw [this, norm_one]⟩
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hb
  exact ⟨(WeakDual.CharacterSpace.toAlgHom χ).toRingHom, fun r => AlgHomClass.commutes χ r,
    fun x => AlgHom.norm_apply_le_self χ x, hχ⟩

/-- existence of a character of a seminormed almost commutative algebra killing `a` -/
theorem char_exists {F : Type} [SeminormedRing F] [Algebra ℂ F]
    (h1 : ∀ r : ℂ, ‖algebraMap ℂ F r‖ = ‖r‖) (hcF : ∀ x y : F, ‖x * y - y * x‖ = 0)
    (a : F) (hinv : ∀ w : F, 1 ≤ ‖w * a - 1‖) :
    ∃ ψ : F →ₐ[ℂ] ℂ, (∀ w, ‖ψ w‖ ≤ ‖w‖) ∧ ψ a = 0 := by
  have hq : ∀ w, ‖(UniformSpace.Completion.coeRingHom w : UniformSpace.Completion F)‖ = ‖w‖ :=
    fun w => UniformSpace.Completion.norm_coe w
  have hc2 : ∀ x y : F, (x : UniformSpace.Completion F) * y = y * x := by
    intro x y
    have := hq (x * y - y * x)
    rw [hcF, norm_eq_zero, map_sub, sub_eq_zero, map_mul, map_mul] at this
    exact this
  have hcB : ∀ x y : UniformSpace.Completion F, x * y = y * x := by
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)
    | ih x y => exact hc2 x y
  obtain ⟨χ, hχ1, hχn, hχ⟩ := char_ban hcB
    ((UniformSpace.Completion.coeRingHom (α := F)).comp (algebraMap ℂ F))
    (fun r => (hq _).trans (h1 r)) (UniformSpace.Completion.coeRingHom a)
    (UniformSpace.Completion.coeRingHom (α := F)) UniformSpace.Completion.denseRange_coe
    (fun w => by
      have h2 := hq (w * a - 1)
      rw [map_sub, map_mul, map_one] at h2
      rw [h2]; exact hinv w)
  let ψ : F →ₐ[ℂ] ℂ := { χ.comp UniformSpace.Completion.coeRingHom with commutes' := fun r => hχ1 r }
  exact ⟨ψ, fun w => (hχn _).trans (hq w).le, hχ⟩

theorem classical_limit (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C)
    (σ : ι → ι) (hσ : ∀ n i, star (t n i) = t n (σ i))
    (hcomm : ∀ i j, Tendsto (fun n => ‖t n i * t n j - t n j * t n i‖) atTop (𝓝 0))
    (a : FreeAlgebra ℂ ι) (u : ∀ n, E n) (hu : ∀ n, ‖u n‖ = 1)
    (hau : Tendsto (fun n => ‖ev t n a (u n)‖) atTop (𝓝 0)) :
    ∃ c : ι → ℂ, (∀ i, c (σ i) = star (c i)) ∧ FreeAlgebra.lift ℂ c a = 0 := by
  have hUle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hEn : ∀ n, ‖(1 : E n →L[ℂ] E n)‖ = 1 := by
    intro n
    haveI : Nontrivial (E n) := ⟨⟨u n, 0, fun h => by
      have := hu n; rw [h, norm_zero] at this; exact zero_ne_one this⟩⟩
    exact norm_one
  have hle0 : ∀ w (f : ℕ → ℝ), (∀ n, ‖ev t n w‖ ≤ f n) →
      Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 0) → nu t w = 0 := by
    intro w f h1 h2
    exact tendsto_nhds_unique (nu_tendsto t C hC w)
      (squeeze_zero (fun n => norm_nonneg _) h1 h2)
  have hcomm0 : ∀ x y z : FreeAlgebra ℂ ι, nu t (x * y - y * x) = 0 → nu t (x * z - z * x) = 0 →
      nu t (x * (y * z) - (y * z) * x) = 0 := by
    intro x y z hy hz
    obtain ⟨Y, hY⟩ := ev_bdd t C hC y
    obtain ⟨Z, hZ⟩ := ev_bdd t C hC z
    have h1 := (nu_tendsto t C hC (x * y - y * x)).mul_const Z
    have h2 := (nu_tendsto t C hC (x * z - z * x)).const_mul Y
    rw [hy] at h1
    rw [hz] at h2
    refine hle0 _ (fun n => ‖ev t n (x * y - y * x)‖ * Z + Y * ‖ev t n (x * z - z * x)‖) ?_
      (by simpa using h1.add h2)
    intro n
    have e : x * (y * z) - (y * z) * x = (x * y - y * x) * z + y * (x * z - z * x) := by
      noncomm_ring
    rw [e, map_add, map_mul, map_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · exact mul_le_mul_of_nonneg_left (hZ n) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (hY n) (norm_nonneg _)
  have hadd0 : ∀ x y z : FreeAlgebra ℂ ι, nu t (x * y - y * x) = 0 → nu t (x * z - z * x) = 0 →
      nu t (x * (y + z) - (y + z) * x) = 0 := by
    intro x y z hy hz
    have h1 := nu_tendsto t C hC (x * y - y * x)
    have h2 := nu_tendsto t C hC (x * z - z * x)
    rw [hy] at h1
    rw [hz] at h2
    refine hle0 _ (fun n => ‖ev t n (x * y - y * x)‖ + ‖ev t n (x * z - z * x)‖) ?_
      (by simpa using h1.add h2)
    intro n
    have e : x * (y + z) - (y + z) * x = (x * y - y * x) + (x * z - z * x) := by
      noncomm_ring
    rw [e, map_add]
    exact norm_add_le _ _
  have hswap : ∀ x y : FreeAlgebra ℂ ι, nu t (x * y - y * x) = 0 → nu t (y * x - x * y) = 0 := by
    intro x y h
    rw [← h]
    simp only [nu]
    congr 1
    ext n
    rw [← neg_sub, map_neg, norm_neg]
  have hs0 : ∀ (x : FreeAlgebra ℂ ι) (r : ℂ),
      nu t (x * algebraMap ℂ _ r - algebraMap ℂ _ r * x) = 0 := by
    intro x r
    rw [Algebra.commutes, sub_self]
    exact hle0 _ (fun _ => 0) (by simp) tendsto_const_nhds
  have hc1 : ∀ i (x : FreeAlgebra ℂ ι),
      nu t (FreeAlgebra.ι ℂ i * x - x * FreeAlgebra.ι ℂ i) = 0 := by
    intro i x
    induction x with
    | grade0 r => exact hs0 _ r
    | grade1 j =>
      refine hle0 _ _ (fun n => le_rfl) ?_
      simpa [ev] using (hcomm i j).mono_left hUle
    | mul a b ha hb => exact hcomm0 _ _ _ ha hb
    | add a b ha hb => exact hadd0 _ _ _ ha hb
  have hc2 : ∀ (x y : FreeAlgebra ℂ ι), nu t (x * y - y * x) = 0 := by
    intro x y
    induction y with
    | grade0 r => exact hs0 _ r
    | grade1 j => exact hswap _ _ (hc1 j x)
    | mul a b ha hb => exact hcomm0 _ _ _ ha hb
    | add a b ha hb => exact hadd0 _ _ _ ha hb
  have hn1 : ∀ r : ℂ, nu t (algebraMap ℂ _ r) = ‖r‖ := by
    intro r
    refine tendsto_nhds_unique (nu_tendsto t C hC _) ?_
    have : ∀ n, ‖ev t n (algebraMap ℂ _ r)‖ = ‖r‖ := by
      intro n
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, norm_smul, hEn, mul_one]
    simp only [this]
    exact tendsto_const_nhds
  have hinv : ∀ w, 1 ≤ nu t (w * a - 1) := by
    intro w
    obtain ⟨K, hK⟩ := ev_bdd t C hC w
    have h2 : ∀ n, 1 ≤ ‖ev t n (w * a - 1)‖ + K * ‖ev t n a (u n)‖ := by
      intro n
      have e : u n = ev t n w (ev t n a (u n)) - ev t n (w * a - 1) (u n) := by
        simp [map_sub, map_mul]
      have e1 : ‖u n‖ ≤ ‖ev t n w (ev t n a (u n))‖ + ‖ev t n (w * a - 1) (u n)‖ := by
        conv_lhs => rw [e]
        exact norm_sub_le _ _
      have e2 := (ev t n (w * a - 1)).le_opNorm (u n)
      have e3 := (ev t n w).le_opNorm (ev t n a (u n))
      have e4 := mul_le_mul_of_nonneg_right (hK n) (norm_nonneg (ev t n a (u n)))
      rw [hu n] at e1 e2
      linarith
    have h3 : Tendsto (fun n => ‖ev t n (w * a - 1)‖ + K * ‖ev t n a (u n)‖)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (nu t (w * a - 1) + K * 0)) :=
      (nu_tendsto t C hC _).add ((hau.mono_left hUle).const_mul K)
    have h4 := ge_of_tendsto' h3 h2
    linarith
  obtain ⟨ψ, hψ, hψa⟩ : ∃ ψ : FreeAlgebra ℂ ι →ₐ[ℂ] ℂ, (∀ w, ‖ψ w‖ ≤ nu t w) ∧ ψ a = 0 :=
    @char_exists (FreeAlgebra ℂ ι) (limRing t C hC) _ hn1 hc2 a hinv
  have hreal : ∀ w : FreeAlgebra ℂ ι, (∀ n, star (ev t n w) = ev t n w) → (ψ w).im = 0 := by
    intro w hw
    have key : ∀ s : ℝ, ((ψ w).im + s) ^ 2 ≤ nu t w ^ 2 + s ^ 2 := by
      intro s
      have h1 : ‖ψ (w + algebraMap ℂ _ (Complex.I * s))‖ ≤ nu t (w + algebraMap ℂ _ (Complex.I * s)) := by
        exact hψ _
      have h2 : nu t (w + algebraMap ℂ _ (Complex.I * s)) ^ 2 ≤ nu t w ^ 2 + s ^ 2 := by
        refine le_of_tendsto_of_tendsto' ((nu_tendsto t C hC _).pow 2)
          (((nu_tendsto t C hC w).pow 2).add_const (s ^ 2)) fun n => ?_
        rw [map_add, AlgHom.commutes, sq, ← CStarRing.norm_star_mul_self, star_add, hw n]
        have e : (ev t n w + star (algebraMap ℂ (E n →L[ℂ] E n) (Complex.I * s))) *
            (ev t n w + algebraMap ℂ _ (Complex.I * s)) =
            ev t n w * ev t n w + algebraMap ℂ _ ((s : ℂ) ^ 2) := by
          have e1 : star (algebraMap ℂ (E n →L[ℂ] E n) (Complex.I * s)) =
              - algebraMap ℂ _ (Complex.I * s) := by
            rw [← algebraMap_star_comm, ← map_neg]
            congr 1
            simp
          rw [e1, add_mul, mul_add, mul_add, neg_mul, neg_mul, Algebra.commutes]
          have e2 : ((s : ℂ) ^ 2) = -(Complex.I * s * (Complex.I * s)) := by
            linear_combination ((s : ℂ) ^ 2) * Complex.I_sq
          have e3 : algebraMap ℂ (E n →L[ℂ] E n) (Complex.I * s * (Complex.I * s)) =
            algebraMap ℂ _ (Complex.I * s) * algebraMap ℂ _ (Complex.I * s) := map_mul _ _ _
          rw [e2, map_neg, e3]; abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [sq]; exact norm_mul_le _ _
        · rw [Algebra.algebraMap_eq_smul_one, norm_smul, hEn, mul_one]; simp
      have h3 : ((ψ w).im + s) ^ 2 ≤ ‖ψ (w + algebraMap ℂ _ (Complex.I * s))‖ ^ 2 := by
        rw [map_add, AlgHom.commutes, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        nlinarith [mul_self_nonneg (ψ w).re]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    by_contra hne
    have h5 := key ((nu t w ^ 2 + 1) / (2 * (ψ w).im))
    have h6 : 2 * (ψ w).im * ((nu t w ^ 2 + 1) / (2 * (ψ w).im)) = nu t w ^ 2 + 1 := by
      field_simp
    nlinarith [sq_nonneg (ψ w).im]
  refine ⟨fun i => ψ (FreeAlgebra.ι ℂ i), fun i => ?_, ?_⟩
  · have hσ2 : ∀ n, star (t n (σ i)) = t n i := by intro n; rw [← hσ, star_star]
    have h1 := hreal (FreeAlgebra.ι ℂ i + FreeAlgebra.ι ℂ (σ i)) (by
      intro n; simp only [ev, map_add, FreeAlgebra.lift_ι_apply, star_add, hσ, hσ2]
      rw [← hσ n (σ i), hσ2, add_comm])
    have h2 := hreal (Complex.I • (FreeAlgebra.ι ℂ i - FreeAlgebra.ι ℂ (σ i))) (by
      intro n; simp only [ev, map_sub, map_smul, FreeAlgebra.lift_ι_apply, star_sub, star_smul]
      rw [hσ2, hσ]
      simp only [RCLike.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
    simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im,
      Complex.sub_im, Complex.sub_re, Complex.I_re, Complex.I_im] at h1 h2
    apply Complex.ext
    · simp; linarith
    · simp; linarith
  · have : FreeAlgebra.lift ℂ (fun i => ψ (FreeAlgebra.ι ℂ i)) = ψ := by
      ext i; simp
    rw [this]; exact hψa
end LemL


/-! ### Tensor powers -/
section LemD

/-- tensor product of matrices, indexed by words -/
def tens {n : ℕ} {Y Z : Type*} (G : Fin n → Matrix Y Z ℂ) :
    Matrix (Fin n → Y) (Fin n → Z) ℂ := Matrix.of fun f g => ∏ s, G s (f s) (g s)

/-- product vector -/
def pv {n : ℕ} {Y : Type*} (x : Fin n → Y → ℂ) : (Fin n → Y) → ℂ := fun f => ∏ s, x s (f s)

variable {n : ℕ} {Y Z W : Type*} [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq W]

omit [Fintype Y] [Fintype W] [DecidableEq Y] [DecidableEq W] in
lemma tens_mul (G : Fin n → Matrix Y Z ℂ) (H : Fin n → Matrix Z W ℂ) :
    tens G * tens H = tens (fun s => G s * H s) := by
  ext f g
  simp only [tens, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

omit [Fintype Y] [DecidableEq Y] in
lemma tens_mulVec (G : Fin n → Matrix Y Z ℂ) (x : Fin n → Z → ℂ) :
    tens G *ᵥ pv x = pv (fun s => G s *ᵥ x s) := by
  ext f
  simp only [tens, pv, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

lemma pv_dot (x y : Fin n → Y → ℂ) : star (pv x) ⬝ᵥ pv y = ∏ s, star (x s) ⬝ᵥ y s := by
  simp only [pv, dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
lemma tens_ct (G : Fin n → Matrix Y Z ℂ) : (tens G)ᴴ = tens (fun s => (G s)ᴴ) := by
  ext f g
  simp [tens, Matrix.conjTranspose_apply]

omit [Fintype Y] in
lemma tens_diag (d : Y → ℂ) :
    tens (fun _ : Fin n => diagonal d) = diagonal (fun f : Fin n → Y => ∏ s, d (f s)) := by
  ext f g
  simp only [tens, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : f = g
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [Fintype Y] in
lemma tens_one : tens (fun _ : Fin n => (1 : Matrix Y Y ℂ)) = 1 := by
  rw [← Matrix.diagonal_one, tens_diag]; simp

/-- one-site operator -/
def site (s : Fin n) (M : Matrix Y Y ℂ) : Matrix (Fin n → Y) (Fin n → Y) ℂ :=
  tens (Function.update (fun _ => 1) s M)

omit [Fintype Y] in
lemma site_apply (s : Fin n) (M : Matrix Y Y ℂ) (f g : Fin n → Y) :
    site s M f g = M (f s) (g s) * ∏ t ∈ univ.erase s, (1 : Matrix Y Y ℂ) (f t) (g t) := by
  simp only [site, tens, Matrix.of_apply]
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun t ht => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

/-- one-site operators form a star algebra homomorphism -/
noncomputable def siteHom (s : Fin n) :
    Matrix Y Y ℂ →⋆ₐ[ℂ] Matrix (Fin n → Y) (Fin n → Y) ℂ where
  toFun := site s
  map_one' := by
    rw [site, Function.update_eq_self_iff.2 rfl]; exact tens_one
  map_mul' M M' := by
    rw [site, site, site, tens_mul]
    congr 1
    ext t : 1
    by_cases h : t = s
    · subst h; simp
    · simp [Function.update_of_ne h]
  map_zero' := by ext f g; simp [site_apply]
  map_add' M M' := by ext f g; simp [site_apply, add_mul]
  commutes' r := by
    have : site s (1 : Matrix Y Y ℂ) = (1 : Matrix (Fin n → Y) (Fin n → Y) ℂ) := by
      rw [site, Function.update_eq_self_iff.2 rfl]; exact tens_one
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← this]
    ext f g; simp [site_apply, mul_assoc]
  map_star' M := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, site, site, tens_ct]
    congr 1
    ext t : 1
    by_cases h : t = s
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma site_comm {s t : Fin n} (h : s ≠ t) (M M' : Matrix Y Y ℂ) :
    site s M * site t M' = site t M' * site s M := by
  rw [site, site, tens_mul, tens_mul]
  congr 1
  ext u : 1
  by_cases h1 : u = s
  · subst h1; simp [Function.update_of_ne h]
  · simp [Function.update_of_ne h1]

/-- constant tensor power -/
def tpow (n : ℕ) {Y Z : Type*} (G : Matrix Y Z ℂ) :
    Matrix (Fin (n + 1) → Y) (Fin (n + 1) → Z) ℂ := tens (fun _ => G)

/-- normalised sum over sites -/
noncomputable def Gam (n : ℕ) (M : Matrix Y Y ℂ) :
    Matrix (Fin (n + 1) → Y) (Fin (n + 1) → Y) ℂ :=
  ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ s, siteHom s M

lemma Gam_star (M : Matrix Y Y ℂ) : star (Gam n M) = Gam n (star M) := by
  simp only [Gam, star_smul, star_sum, map_star]
  congr 1
  simp

lemma Gam_add (M M' : Matrix Y Y ℂ) : Gam n (M + M') = Gam n M + Gam n M' := by
  simp [Gam, Finset.sum_add_distrib]

lemma Gam_sub (M M' : Matrix Y Y ℂ) : Gam n (M - M') = Gam n M - Gam n M' := by
  simp [Gam, Finset.sum_sub_distrib, smul_sub]

lemma Gam_zero : Gam n (0 : Matrix Y Y ℂ) = 0 := by simp [Gam]

lemma Gam_sum {κ : Type*} (S : Finset κ) (M : κ → Matrix Y Y ℂ) :
    Gam n (∑ k ∈ S, M k) = ∑ k ∈ S, Gam n (M k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Gam_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Gam_add, ih]

lemma Gam_comm (M M' : Matrix Y Y ℂ) :
    Gam n M * Gam n M' - Gam n M' * Gam n M = ((n + 1 : ℕ) : ℂ)⁻¹ • Gam n (M * M' - M' * M) := by
  simp only [Gam, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  congr 2
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := univ) (t := univ)
    (f := fun i j => siteHom i M' * siteHom j M), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
  · rw [map_sub, map_mul, map_mul]
  · intro t _ ht
    rw [sub_eq_zero]
    exact site_comm (Ne.symm ht) M M'
  · simp

lemma Gam_intertwine (m1 : Matrix Z Y ℂ) (M : Matrix Y Y ℂ) (M' : Matrix Z Z ℂ)
    (h : m1 * M = M' * m1) :
    tpow n m1 * Gam n M = Gam n M' * tpow n m1 := by
  rw [Gam, Gam, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  change tens _ * tens _ = tens _ * tens _
  rw [tens_mul, tens_mul]
  congr 1
  ext t : 1
  by_cases h1 : t = s
  · subst h1; simp [h]
  · simp [Function.update_of_ne h1]

open scoped Matrix.Norms.L2Operator in
lemma Gam_norm (M : Matrix Y Y ℂ) : ‖Gam n M‖ ≤ ‖M‖ := by
  rw [Gam]
  refine (norm_smul_le _ _).trans ?_
  have h1 : ‖∑ s : Fin (n + 1), siteHom s M‖ ≤ (n + 1 : ℕ) * ‖M‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => NonUnitalStarAlgHom.norm_apply_le (siteHom s) M).trans ?_
    simp
  have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  calc ‖(((n + 1 : ℕ) : ℂ)⁻¹)‖ * ‖∑ s : Fin (n + 1), siteHom s M‖
      ≤ (((n + 1 : ℕ) : ℝ)⁻¹) * ((n + 1 : ℕ) * ‖M‖) := by
        rw [norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖M‖ := by field_simp

lemma nsq (v : Y → ℂ) : ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']

/-- law of large numbers for product vectors -/
lemma lln (M : Matrix Y Y ℂ) (x : Y → ℂ) (hx : star x ⬝ᵥ x = 1) :
    Tendsto (fun n : ℕ => ‖(WithLp.toLp 2 (Gam n M *ᵥ pv (fun _ => x)
      - (star x ⬝ᵥ (M *ᵥ x)) • pv (fun _ => x)) : EuclideanSpace ℂ (Fin (n + 1) → Y))‖)
      atTop (𝓝 0) := by
  set τ := star x ⬝ᵥ (M *ᵥ x) with hτ
  set y := M *ᵥ x - τ • x with hy
  have hxy : star x ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, hx, ← hτ]; simp
  have hyx : star y ⬝ᵥ x = 0 := by
    have := congrArg star hxy
    rw [star_zero, star_dotProduct, star_star] at this
    rw [← this, dotProduct_comm]
  have h1 : ∀ n : ℕ, Gam n M *ᵥ pv (fun _ => x) - τ • pv (fun _ => x)
      = ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ s : Fin (n + 1), pv (Function.update (fun _ => x) s y) := by
    intro n
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e : ∀ s : Fin (n + 1), pv (Function.update (fun _ => x) s y)
        = siteHom s M *ᵥ pv (fun _ => x) - τ • pv (fun _ => x) := by
      intro s
      have e1 : siteHom s M *ᵥ pv (fun _ => x) = pv (Function.update (fun _ => x) s (M *ᵥ x)) := by
        change tens _ *ᵥ _ = _
        rw [tens_mulVec]
        congr 1
        ext t : 1
        by_cases h : t = s
        · subst h; simp
        · simp [Function.update_of_ne h]
      rw [e1]
      ext f
      have e2 : ∀ z : Y → ℂ, pv (Function.update (fun _ => x) s z) f
          = z (f s) * ∏ t ∈ univ.erase s, x (f t) := by
        intro z
        simp only [pv]
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun t ht => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      have e3 : pv (fun _ => x) f = x (f s) * ∏ t ∈ univ.erase s, x (f t) := by
        simp only [pv]
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
      simp only [Pi.sub_apply, Pi.smul_apply, e2, e3, hy, smul_eq_mul]
      ring
    simp only [e, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Gam, Matrix.smul_mulVec, Matrix.sum_mulVec]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, inv_mul_cancel₀ hne, one_mul]
  have h2 : ∀ n : ℕ, ‖(WithLp.toLp 2 (Gam n M *ᵥ pv (fun _ => x) - τ • pv (fun _ => x)) :
      EuclideanSpace ℂ (Fin (n + 1) → Y))‖ ^ 2 = (star y ⬝ᵥ y).re * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h3 := nsq (Gam n M *ᵥ pv (fun _ => x) - τ • pv (fun _ => x))
    have h4 : star (∑ s : Fin (n + 1), pv (Function.update (fun _ => x) s y)) ⬝ᵥ
        (∑ s : Fin (n + 1), pv (Function.update (fun _ => x) s y))
        = ((n + 1 : ℕ) : ℂ) * (star y ⬝ᵥ y) := by
      rw [star_sum, sum_dotProduct]
      have : ∀ s : Fin (n + 1), star (pv (Function.update (fun _ => x) s y)) ⬝ᵥ
          (∑ s : Fin (n + 1), pv (Function.update (fun _ => x) s y)) = star y ⬝ᵥ y := by
        intro s
        rw [dotProduct_sum, Finset.sum_eq_single s]
        · rw [pv_dot, Finset.prod_eq_single s]
          · simp
          · intro t _ ht; simp [Function.update_of_ne ht, hx]
          · simp
        · intro t _ ht
          rw [pv_dot]
          exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Function.update_of_ne ht.symm, hyx])
        · simp
      simp [this]
    rw [h1] at h3 ⊢
    rw [star_smul, smul_dotProduct, dotProduct_smul, h4] at h3
    have h5 := congrArg Complex.re h3
    rw [Complex.ofReal_re] at h5
    rw [h5]
    have h6 : star (((n + 1 : ℕ) : ℂ)⁻¹) = (((n + 1 : ℕ) : ℂ)⁻¹) := by simp
    rw [h6, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hne]
    have h7 : (((n + 1 : ℕ) : ℂ)⁻¹) = (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; simp
    rw [h7, Complex.re_ofReal_mul, mul_comm]
  have h8 : Tendsto (fun n : ℕ => (star y ⬝ᵥ y).re * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (star y ⬝ᵥ y).re
  have h9 := h8.sqrt
  rw [Real.sqrt_zero] at h9
  refine h9.congr fun n => ?_
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]
end LemD

/-! ### Assembly -/
section LemE
open scoped ComplexOrder

lemma lemB' {S V : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (J : V →ₗ[ℂ] S) (m : S →ₗ[ℂ] V) (Φs Ds : S →ₗ[ℂ] S) (Φ D' : V →ₗ[ℂ] V)
    (hΦs : Φs.IsSymmetric) (hDs : Ds.IsSymmetric) (hΦ : Φ.IsSymmetric) (hD' : D'.IsSymmetric)
    (pΦs : ∀ v, 0 ≤ (inner ℂ v (Φs v)).re) (pDs : ∀ v, 0 ≤ (inner ℂ v (Ds v)).re)
    (pΦ : ∀ v, 0 ≤ (inner ℂ v (Φ v)).re) (pD' : ∀ v, 0 ≤ (inner ℂ v (D' v)).re)
    (hc : Φs ∘ₗ Ds = Ds ∘ₗ Φs) (hm : m ∘ₗ Φs = Φ ∘ₗ m) (hJ : Ds ∘ₗ J = J ∘ₗ D')
    (hmJ : m ∘ₗ J = LinearMap.id) (v : V) (hv : ‖v‖ = 1) :
    ∃ u : S, ‖u‖ = 1 ∧
      ‖Φs u + Ds u‖ ≤ 2 * ((inner ℂ v (Φ v)).re + (inner ℂ v (D' v)).re) := by
  classical
  let n := Module.finrank ℂ S
  have hsum : (Φs + Ds).IsSymmetric := hΦs.add hDs
  let e := hsum.eigenvectorBasis (rfl : Module.finrank ℂ S = n)
  let c := hsum.eigenvalues (rfl : Module.finrank ℂ S = n)
  have he : ∀ i, (Φs + Ds) (e i) = (c i : ℂ) • e i := fun i => hsum.apply_eigenvectorBasis rfl i
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : J v = 0 := by rw [← e.sum_repr (J v)]; simp
    have h2 : m (J v) = v := LinearMap.congr_fun hmJ v
    rw [h1, map_zero] at h2
    rw [← h2, norm_zero] at hv
    exact zero_ne_one hv
  obtain ⟨i0, hi0⟩ := Finite.exists_min c
  have hquad : ∀ s, (inner ℂ s (Φs s + Ds s)).re = ∑ i, c i * ‖inner ℂ (e i) s‖ ^ 2 := by
    intro s
    change (inner ℂ s ((Φs + Ds) s)).re = _
    rw [← OrthonormalBasis.sum_inner_mul_inner e s ((Φs + Ds) s), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsum, he, inner_smul_left, ← inner_conj_symm s (e i)]
    have : (starRingEnd ℂ) (inner ℂ (e i) s) * ((starRingEnd ℂ) (c i : ℂ) * inner ℂ (e i) s)
       = (c i : ℂ) * ((starRingEnd ℂ) (inner ℂ (e i) s) * inner ℂ (e i) s) := by
      rw [Complex.conj_ofReal]; ring
    rw [this, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  have hpos : ∀ s, c i0 * ‖s‖ ^ 2 ≤ (inner ℂ s (Φs s + Ds s)).re := by
    intro s
    rw [hquad, ← OrthonormalBasis.sum_sq_norm_inner_right e s, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi0 i) (by positivity)
  have hc0 : 0 ≤ c i0 := by
    have h1 := pΦs (e i0)
    have h2 := pDs (e i0)
    have h3 : (inner ℂ (e i0) ((Φs + Ds) (e i0))).re = c i0 := by
      rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re] at h3
    linarith
  have h := lemB J m Φs Ds Φ D' hΦs hDs hΦ hD' pΦ pD' hc hm hJ hmJ (c i0) hpos v
  refine ⟨e i0, e.orthonormal.1 i0, ?_⟩
  have h4 : Φs (e i0) + Ds (e i0) = (c i0 : ℂ) • e i0 := he i0
  rw [h4, norm_smul, e.orthonormal.1 i0, Complex.norm_real, Real.norm_of_nonneg hc0]
  rw [hv] at h
  linarith

lemma psd_facts {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) (hM : M.PosSemidef) :
    (toEuclideanLin M).IsSymmetric ∧
      ∀ v, 0 ≤ (inner ℂ v (toEuclideanLin M v)).re := by
  refine ⟨isSymmetric_toEuclideanLin_iff.2 hM.1, fun v => ?_⟩
  have h := hM.re_dotProduct_nonneg v.ofLp
  have e : inner ℂ v (toEuclideanLin M v) = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [e]; exact h

lemma lemBm {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (J : Matrix I K ℂ) (m : Matrix K I ℂ) (Φs Ds : Matrix I I ℂ) (Φ : Matrix K K ℂ)
    (h1 : Φs.PosSemidef) (h2 : Ds.PosSemidef) (h3 : Φ.PosSemidef)
    (hc : Φs * Ds = Ds * Φs) (hm : m * Φs = Φ * m) (hJ : Ds * J = J * (Jᴴ * Ds * J))
    (hmJ : m * J = 1) (v : EuclideanSpace ℂ K) (hv : ‖v‖ = 1) (hJv : ‖toEuclideanLin J v‖ = 1) :
    ∃ u : EuclideanSpace ℂ I, ‖u‖ = 1 ∧
      ‖toEuclideanCLM (n := I) (𝕜 := ℂ) (Φs + Ds) u‖ ≤
        2 * (‖toEuclideanCLM (n := K) (𝕜 := ℂ) Φ v‖
          + ‖toEuclideanCLM (n := I) (𝕜 := ℂ) Ds (toEuclideanLin J v)‖) := by
  have h4 : (Jᴴ * Ds * J).PosSemidef := h2.conjTranspose_mul_mul_same J
  obtain ⟨u, hu, hu'⟩ := lemB' (toEuclideanLin J) (toEuclideanLin m) (toEuclideanLin Φs)
    (toEuclideanLin Ds) (toEuclideanLin Φ) (toEuclideanLin (Jᴴ * Ds * J))
    (psd_facts _ h1).1 (psd_facts _ h2).1 (psd_facts _ h3).1 (psd_facts _ h4).1
    (psd_facts _ h1).2 (psd_facts _ h2).2 (psd_facts _ h3).2 (psd_facts _ h4).2
    (by rw [← toLpLin_mul, ← toLpLin_mul, hc]) (by rw [← toLpLin_mul, ← toLpLin_mul, hm])
    (by rw [← toLpLin_mul, ← toLpLin_mul, hJ]) (by rw [← toLpLin_mul, hmJ, toLpLin_one]) v hv
  refine ⟨u, hu, ?_⟩
  have e1 : toEuclideanCLM (n := I) (𝕜 := ℂ) (Φs + Ds) u
      = toEuclideanLin Φs u + toEuclideanLin Ds u := by rw [map_add]; rfl
  rw [e1]
  refine hu'.trans ?_
  have e2 : (inner ℂ v (toEuclideanLin Φ v)).re ≤ ‖toEuclideanCLM (n := K) (𝕜 := ℂ) Φ v‖ := by
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    rw [hv, one_mul]; exact le_rfl
  have e3 : (inner ℂ v (toEuclideanLin (Jᴴ * Ds * J) v)).re ≤
      ‖toEuclideanCLM (n := I) (𝕜 := ℂ) Ds (toEuclideanLin J v)‖ := by
    have e4 : inner ℂ v (toEuclideanLin (Jᴴ * Ds * J) v)
        = inner ℂ (toEuclideanLin J v) (toEuclideanLin Ds (toEuclideanLin J v)) := by
      rw [Matrix.mul_assoc, toLpLin_mul (q := 2), toLpLin_mul (q := 2),
        toEuclideanLin_conjTranspose_eq_adjoint]
      simp only [LinearMap.comp_apply]
      rw [LinearMap.adjoint_inner_right]
    rw [e4]
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    rw [hJv, one_mul]; exact le_rfl
  linarith

lemma lln_free {ι : Type} {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
    (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C) (v : ∀ n, E n)
    (c : ι → ℂ) (h : ∀ i, Tendsto (fun n => ‖t n i (v n) - c i • v n‖) atTop (𝓝 0))
    (w : FreeAlgebra ℂ ι) :
    Tendsto (fun n => ‖ev t n w (v n) - (FreeAlgebra.lift ℂ c w) • v n‖) atTop (𝓝 0) := by
  induction w with
  | grade0 r =>
    refine tendsto_const_nhds.congr fun n => ?_
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp
  | grade1 i => simpa [ev] using h i
  | mul a b ha hb =>
    obtain ⟨K, hK⟩ := ev_bdd t C hC a
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (g := fun n => K * ‖ev t n b (v n) - (FreeAlgebra.lift ℂ c b) • v n‖
        + ‖FreeAlgebra.lift ℂ c b‖ * ‖ev t n a (v n) - (FreeAlgebra.lift ℂ c a) • v n‖)
      (by simpa using (hb.const_mul K).add (ha.const_mul ‖FreeAlgebra.lift ℂ c b‖))
    have e : ev t n (a * b) (v n) - (FreeAlgebra.lift ℂ c (a * b)) • v n
        = ev t n a (ev t n b (v n) - (FreeAlgebra.lift ℂ c b) • v n)
          + (FreeAlgebra.lift ℂ c b) • (ev t n a (v n) - (FreeAlgebra.lift ℂ c a) • v n) := by
      have e0 : ev t n (a * b) (v n) = ev t n a (ev t n b (v n)) := by rw [map_mul]; rfl
      rw [e0]
      simp only [map_mul, map_sub, map_smul, smul_sub, smul_smul]
      rw [mul_comm (FreeAlgebra.lift ℂ c b)]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_smul_le _ _))
    exact ((ev t n a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK n) (norm_nonneg _))
  | add a b ha hb =>
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using ha.add hb)
    have e : ev t n (a + b) (v n) - (FreeAlgebra.lift ℂ c (a + b)) • v n
        = (ev t n a (v n) - (FreeAlgebra.lift ℂ c a) • v n)
          + (ev t n b (v n) - (FreeAlgebra.lift ℂ c b) • v n) := by
      simp only [map_add, ContinuousLinearMap.add_apply, add_smul]
      abel
    rw [e]
    exact norm_add_le _ _

lemma cas_psd {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) (h : ℕ → ℝ)
    (T : Matrix (Fin N) (Fin N) (Matrix I I ℂ)) (hT : Tᴴ = T) : (cas L h T).PosSemidef := by
  rw [cas]
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  have h1 : star (trace (T ^ j) - algebraMap ℂ (Matrix I I ℂ) (h j))
      = trace (T ^ j) - algebraMap ℂ (Matrix I I ℂ) (h j) := by
    rw [star_sub, trace_pow_star T hT, ← algebraMap_star_comm]; simp
  rw [sq]
  nth_rw 1 [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma tr_re {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : Mᴴ = M) (j : ℕ) :
    (((trace (M ^ j)).re : ℝ) : ℂ) = trace (M ^ j) :=
  Complex.conj_eq_iff_re.1 (trace_pow_star M hM j)

lemma cas_real {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : Mᴴ = M) (L : ℕ) (h : ℕ → ℝ) :
    cas L h M = ((∑ j ∈ range L, ((trace (M ^ j)).re - h j) ^ 2 : ℝ) : ℂ) := by
  rw [cas]; push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tr_re M hM]; rfl

lemma cas_self {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : Mᴴ = M) (L : ℕ) :
    cas L (fun j => (trace (M ^ j)).re) M = 0 := by
  rw [cas_real M hM]; simp

lemma cas_zero {N r L : ℕ} (M : Fin r → Matrix (Fin N) (Fin N) ℂ) (hM : ∀ k, (M k)ᴴ = M k)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : Hᴴ = H) (B : Fin r → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ k, (B k)ᴴ = B k)
    (h : cas L (fun j => (trace (H ^ j)).re) (∑ k, M k)
      + ∑ k, cas L (fun j => (trace ((B k) ^ j)).re) (M k) = 0) :
    (∀ j < L, trace ((∑ k, M k) ^ j) = trace (H ^ j)) ∧
    ∀ k, ∀ j < L, trace ((M k) ^ j) = trace ((B k) ^ j) := by
  have hs : (∑ k, M k)ᴴ = ∑ k, M k := by rw [Matrix.conjTranspose_sum]; simp [hM]
  rw [cas_real _ hs] at h
  simp only [fun k => cas_real _ (hM k)] at h
  rw [← Complex.ofReal_sum, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
  have p1 : ∀ (M H : Matrix (Fin N) (Fin N) ℂ), 0 ≤ ∑ j ∈ range L,
      ((trace (M ^ j)).re - (trace (H ^ j)).re) ^ 2 := fun M H =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have p2 : ∀ (M H : Matrix (Fin N) (Fin N) ℂ), Mᴴ = M → Hᴴ = H → ∑ j ∈ range L,
      ((trace (M ^ j)).re - (trace (H ^ j)).re) ^ 2 = 0 →
      ∀ j < L, trace (M ^ j) = trace (H ^ j) := by
    intro M H hM hH h0 j hj
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 h0 j (Finset.mem_range.2 hj)
    rw [← tr_re M hM, ← tr_re H hH]
    congr 1
    nlinarith [sq_eq_zero_iff.1 this]
  have p3 := Finset.sum_nonneg (s := univ) fun k _ => p1 (M k) (B k)
  have p4 := p1 (∑ k, M k) H
  refine ⟨p2 _ _ hs hH (by linarith), fun k => p2 _ _ (hM k) (hB k) ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => p1 (M k) (B k))).1 (by linarith) k
    (Finset.mem_univ k)
end LemE

/-! ### The core existence theorem -/
section LemF
open scoped Kronecker ComplexOrder

variable {d N r : ℕ}

/-- one-site matrix unit on the column factor -/
def E1 (d : ℕ) (i j : Fin N) : Matrix (Fin d × Fin N) (Fin d × Fin N) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Matrix.single i j (1 : ℂ)

/-- one-site matrix unit on the column factor, restricted to the label `k` -/
def E2 (d : ℕ) (k : Fin r) (i j : Fin N) :
    Matrix ((Fin d × Fin N) × Fin r) ((Fin d × Fin N) × Fin r) ℂ :=
  E1 d i j ⊗ₖ Matrix.single k k (1 : ℂ)

lemma E1_star (i j : Fin N) : star (E1 d i j) = E1 d j i := by
  simp [E1, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

lemma E2_star (k : Fin r) (i j : Fin N) : star (E2 d k i j) = E2 d k j i := by
  rw [E2, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.star_eq_conjTranspose, E1_star]
  simp [E2]

lemma E1_mul (a b c e : Fin N) : E1 d a b * E1 d c e = if b = c then E1 d a e else 0 := by
  rw [E1, E1, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  split_ifs with h
  · subst h; simp [E1]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h]; simp

lemma E2_mul (k l : Fin r) (a b c e : Fin N) :
    E2 d k a b * E2 d l c e = if k = l then (if b = c then E2 d k a e else 0) else 0 := by
  rw [E2, E2, ← Matrix.mul_kronecker_mul, E1_mul]
  by_cases h : k = l
  · subst h
    by_cases h' : b = c
    · simp [h', E2]
    · simp [h']
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h]; simp [h]

/-- tag a cell with the label of its block -/
def J1 (kk : Fin d × Fin N → Fin r) : Matrix ((Fin d × Fin N) × Fin r) (Fin d × Fin N) ℂ :=
  Matrix.of fun y q => if y.1 = q ∧ kk q = y.2 then 1 else 0

/-- forget the label -/
def m1 (d N r : ℕ) : Matrix (Fin d × Fin N) ((Fin d × Fin N) × Fin r) ℂ :=
  Matrix.of fun q y => if y.1 = q then 1 else 0

lemma m1_J1 (kk : Fin d × Fin N → Fin r) : m1 d N r * J1 kk = 1 := by
  ext p q
  simp only [m1, J1, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type (α₁ := Fin d × Fin N)]
  rw [Finset.sum_eq_single p]
  · by_cases h : p = q
    · subst h; simp
    · simp [h]
  · intro b _ hb; simp [hb]
  · simp

lemma J1_J1 (kk : Fin d × Fin N → Fin r) : (J1 kk)ᴴ * J1 kk = 1 := by
  ext p q
  simp only [J1, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type (α₁ := Fin d × Fin N)]
  rw [Finset.sum_eq_single p]
  · by_cases h : p = q
    · subst h; simp
    · simp [h]
  · intro b _ hb; simp [hb]
  · simp

lemma J1_J1' (kk : Fin d × Fin N → Fin r) :
    J1 kk * (J1 kk)ᴴ = diagonal fun y => if kk y.1 = y.2 then 1 else 0 := by
  ext ⟨p, k⟩ ⟨q, l⟩
  simp only [J1, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single p]
  · by_cases h : q = p
    · subst h
      by_cases h1 : kk q = k
      · subst h1; by_cases h2 : kk q = l <;> simp [h2]
      · simp only [h1]; simp
    · simp [h, Ne.symm h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma m1_E2 (i j : Fin N) : m1 d N r * (∑ k : Fin r, E2 d k i j :
    Matrix ((Fin d × Fin N) × Fin r) ((Fin d × Fin N) × Fin r) ℂ) = E1 d i j * m1 d N r := by
  ext p ⟨q, l⟩
  have e : ∀ p' l', (∑ k, E2 d k i j : Matrix ((Fin d × Fin N) × Fin r) _ ℂ) (p', l') (q, l)
      = if l' = l then E1 d i j p' q else 0 := by
    intro p' l'
    rw [Matrix.sum_apply]
    simp only [E2, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases h : l' = l
    · subst h; simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩; exact h (h1.symm.trans h2)
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [e, m1, Matrix.of_apply]
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- the matrix of (normalised) one-body operators for the label `k` -/
noncomputable def TM (d N r n : ℕ) (k : Fin r) : Matrix (Fin N) (Fin N)
    (Matrix (Fin (n + 1) → (Fin d × Fin N) × Fin r) (Fin (n + 1) → (Fin d × Fin N) × Fin r) ℂ) :=
  Matrix.of fun i j => Gam n (E2 d k i j)

/-- the same without labels -/
noncomputable def TV (d N n : ℕ) : Matrix (Fin N) (Fin N)
    (Matrix (Fin (n + 1) → (Fin d × Fin N)) (Fin (n + 1) → (Fin d × Fin N)) ℂ) :=
  Matrix.of fun i j => Gam n (E1 d i j)

lemma TM_star (n : ℕ) (k : Fin r) : (TM d N r n k)ᴴ = TM d N r n k := by
  ext1 i j
  rw [Matrix.conjTranspose_apply]
  simp only [TM, Matrix.of_apply, Gam_star, E2_star]

lemma TV_star (n : ℕ) : (TV d N n)ᴴ = TV d N n := by
  ext1 i j
  rw [Matrix.conjTranspose_apply]
  simp only [TV, Matrix.of_apply, Gam_star, E1_star]

lemma TM_rel (n : ℕ) (k : Fin r) (a b c e : Fin N) :
    TM d N r n k a b * TM d N r n k c e - TM d N r n k c e * TM d N r n k a b =
      ((n + 1 : ℕ) : ℂ)⁻¹ • ((if b = c then TM d N r n k a e else 0)
        - (if a = e then TM d N r n k c b else 0)) := by
  simp only [TM, Matrix.of_apply]
  rw [Gam_comm, E2_mul, E2_mul, Gam_sub]
  congr 2
  · simp only [ite_true]; split_ifs <;> simp [Gam_zero]
  · simp only [ite_true, eq_comm (a := e)]; split_ifs <;> simp [Gam_zero]

lemma TM_comm (n : ℕ) {k l : Fin r} (h : k ≠ l) (a b c e : Fin N) :
    Commute (TM d N r n k a b) (TM d N r n l c e) := by
  rw [commute_iff_eq, ← sub_eq_zero]
  simp only [TM, Matrix.of_apply]
  rw [Gam_comm, E2_mul, E2_mul, if_neg h, if_neg h.symm, sub_zero, Gam_zero, smul_zero]

/-- the operator `D` -/
noncomputable def DM (d N r n L : ℕ) (g : Fin r → ℕ → ℝ) :=
  ∑ k, cas L (g k) (TM d N r n k)

lemma TM_DM (n L : ℕ) (g : Fin r → ℕ → ℝ) (k : Fin r) (a b : Fin N) :
    Commute (TM d N r n k a b) (DM d N r n L g) := by
  refine Commute.sum_right _ _ _ fun l _ => ?_
  by_cases h : k = l
  · subst h; exact comm_cas _ _ (TM_rel n k) L _ a b
  · exact commute_cas_of _ _ (fun c e => TM_comm n h a b c e) L _

lemma Gam_diag {Y : Type*} [Fintype Y] [DecidableEq Y] (n : ℕ) (w : Y → ℂ) :
    Gam n (diagonal w) = diagonal fun f : Fin (n + 1) → Y => ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ s, w (f s) := by
  ext f g
  rw [Gam, Matrix.smul_apply, Matrix.sum_apply]
  have e : ∀ s, siteHom s (diagonal w) f g = if f = g then w (f s) else 0 := by
    intro s
    change site s (diagonal w) f g = _
    rw [site_apply]
    by_cases h : f = g
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨t, ht⟩ := Function.ne_iff.mp h
      by_cases hts : t = s
      · subst hts; simp [ht]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hts, Finset.mem_univ t⟩) (by simp [ht]),
          mul_zero]
  simp only [e, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- `D` preserves the space of words which are compatible with the labels.
This is the step where the tiling property is used. -/
lemma DM_J (kk : Fin d × Fin N → Fin r) (Ro : Fin r → Fin d → Prop) (Co : Fin r → Fin N → Prop)
    (hk : ∀ k a i, (Ro k a ∧ Co k i) ↔ kk (a, i) = k) (n L : ℕ) (g : Fin r → ℕ → ℝ) :
    DM d N r n L g * tpow n (J1 kk) =
      tpow n (J1 kk) * ((tpow n (J1 kk))ᴴ * DM d N r n L g * tpow n (J1 kk)) := by
  classical
  let wR : (Fin d × Fin N) × Fin r → ℂ := fun y => if Ro y.2 y.1.1 then 0 else 1
  let wC : (Fin d × Fin N) × Fin r → ℂ := fun y => if Co y.2 y.1.2 then 0 else 1
  have hC : diagonal wC = ∑ k, ∑ i, if Co k i then 0 else E2 d k i i := by
    ext ⟨⟨a, i⟩, k⟩ ⟨⟨a', i'⟩, k'⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single k, Matrix.sum_apply, Finset.sum_eq_single i]
    · by_cases h : Co k i
      · simp [wC, h, Matrix.diagonal_apply]
      · simp only [h, ite_false, E2, E1, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
          Matrix.single_apply, Matrix.one_apply, wC, Prod.mk.injEq]
        by_cases h1 : a = a' <;> by_cases h2 : i = i' <;> by_cases h3 : k = k' <;> simp [h1, h2, h3]
    · intro b _ hb
      split_ifs
      · simp
      · simp [E2, E1, Matrix.single_apply, hb]
    · simp
    · intro b _ hb
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · simp
      · simp [E2, Matrix.single_apply, hb]
    · simp
  have cC : Commute (Gam n (diagonal wC)) (DM d N r n L g) := by
    rw [hC, Gam_sum]
    refine Commute.sum_left _ _ _ fun k _ => ?_
    rw [Gam_sum]
    refine Commute.sum_left _ _ _ fun i _ => ?_
    split_ifs
    · rw [Gam_zero]; exact Commute.zero_left _
    · exact TM_DM n L g k i i
  have cR : Commute (Gam n (diagonal wR)) (DM d N r n L g) := by
    refine Commute.sum_right _ _ _ fun l _ => commute_cas_of _ _ (fun a b => ?_) L _
    rw [commute_iff_eq, ← sub_eq_zero]
    simp only [TM, Matrix.of_apply]
    rw [Gam_comm]
    have : diagonal wR * E2 d l a b - E2 d l a b * diagonal wR = 0 := by
      ext ⟨⟨a, i⟩, k⟩ ⟨⟨a', i'⟩, k'⟩
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply,
        E2, E1, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, wR]
      by_cases h1 : a = a'
      · subst h1
        by_cases h2 : l = k ∧ l = k'
        · obtain ⟨rfl, rfl⟩ := h2; ring
        · simp [h2]
      · simp [h1]
    rw [this, Gam_zero, smul_zero]
  have cZ := cC.add_left cR
  rw [Gam_diag, Gam_diag, Matrix.diagonal_add] at cZ
  set z : (Fin (n + 1) → (Fin d × Fin N) × Fin r) → ℂ := fun f =>
    ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ s, wC (f s) + ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ s, wR (f s) with hz
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hgood : ∀ f, z f = 0 ↔ ∀ s, kk (f s).1 = (f s).2 := by
    intro f
    have e : z f = ((n + 1 : ℕ) : ℂ)⁻¹ * ((∑ s, ((if Co (f s).2 (f s).1.2 then 0 else 1)
        + (if Ro (f s).2 (f s).1.1 then 0 else 1)) : ℕ) : ℂ) := by
      rw [hz]
      simp only [← mul_add, ← Finset.sum_add_distrib, wC, wR]
      push_cast
      rfl
    rw [e, mul_eq_zero, or_iff_right (inv_ne_zero hne), Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
    refine ⟨fun h s => ?_, fun h s _ => ?_⟩
    · have h1 := h s (Finset.mem_univ s)
      refine (hk (f s).2 (f s).1.1 (f s).1.2).1 ⟨?_, ?_⟩
      · by_contra h2; simp [h2] at h1
      · by_contra h2; simp [h2] at h1
    · obtain ⟨h1, h2⟩ := (hk (f s).2 (f s).1.1 (f s).1.2).2 (h s)
      simp [h1, h2]
  have hJJ : tpow n (J1 kk) * (tpow n (J1 kk))ᴴ
      = diagonal fun f => if z f = 0 then 1 else 0 := by
    rw [tpow, tens_ct, tens_mul, J1_J1', tens_diag]
    congr 1
    ext f
    by_cases h : z f = 0
    · rw [if_pos h]
      exact Finset.prod_eq_one fun s _ => if_pos ((hgood f).1 h s)
    · rw [if_neg h]
      obtain ⟨s, hs⟩ := not_forall.1 (fun h2 => h ((hgood f).2 h2))
      exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)
  have hcomm : DM d N r n L g * (tpow n (J1 kk) * (tpow n (J1 kk))ᴴ)
      = (tpow n (J1 kk) * (tpow n (J1 kk))ᴴ) * DM d N r n L g := by
    rw [hJJ]
    ext f h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h1 := congrFun (congrFun cZ.eq f) h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    by_cases h2 : DM d N r n L g f h = 0
    · rw [h2]; simp
    · have h3 : z f = z h := by
        rw [mul_comm] at h1; exact mul_left_cancel₀ h2 h1
      rw [h3, mul_comm]
  have hJ : (tpow n (J1 kk))ᴴ * tpow n (J1 kk) = 1 := by
    rw [tpow, tens_ct, tens_mul, J1_J1, tens_one]
  calc DM d N r n L g * tpow n (J1 kk)
      = DM d N r n L g * (tpow n (J1 kk) * ((tpow n (J1 kk))ᴴ * tpow n (J1 kk))) := by
        rw [hJ, Matrix.mul_one]
    _ = (DM d N r n L g * (tpow n (J1 kk) * (tpow n (J1 kk))ᴴ)) * tpow n (J1 kk) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcomm]; simp only [Matrix.mul_assoc]

end LemF

section LemG
open scoped Kronecker ComplexOrder

variable {d N r : ℕ}

/-- `A` cut down to the `k`-th block (same size, zero elsewhere) -/
def cut (A : Matrix (Fin d) (Fin N) ℂ) (kk : Fin d × Fin N → Fin r) (k : Fin r) :
    Matrix (Fin d) (Fin N) ℂ := Matrix.of fun a i => if kk (a, i) = k then A a i else 0

lemma exp_E1 (A : Matrix (Fin d) (Fin N) ℂ) (i j : Fin N) :
    star (fun p : Fin d × Fin N => A p.1 p.2) ⬝ᵥ (E1 d i j *ᵥ fun p => A p.1 p.2) = (Aᴴ * A) i j := by
  have e : ∀ a i', (E1 d i j *ᵥ fun p : Fin d × Fin N => A p.1 p.2) (a, i') =
      if i = i' then A a j else 0 := by
    intro a i'
    simp only [Matrix.mulVec, dotProduct, E1, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single j]
    · by_cases h : i = i' <;> simp [h]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [dotProduct, Fintype.sum_prod_type, e, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma J1_vec (A : Matrix (Fin d) (Fin N) ℂ) (kk : Fin d × Fin N → Fin r) :
    (J1 kk *ᵥ fun p => A p.1 p.2) = fun y => cut A kk y.2 y.1.1 y.1.2 := by
  ext ⟨⟨a, i⟩, k⟩
  simp only [Matrix.mulVec, dotProduct, J1, Matrix.of_apply, cut]
  rw [Finset.sum_eq_single (a, i)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma exp_E2 (F : Fin r → Matrix (Fin d) (Fin N) ℂ) (k : Fin r) (i j : Fin N) :
    star (fun y : (Fin d × Fin N) × Fin r => F y.2 y.1.1 y.1.2) ⬝ᵥ
      (E2 d k i j *ᵥ fun y => F y.2 y.1.1 y.1.2) = ((F k)ᴴ * F k) i j := by
  have e : ∀ p l, (E2 d k i j *ᵥ fun y : (Fin d × Fin N) × Fin r => F y.2 y.1.1 y.1.2) (p, l) =
      if l = k then (E1 d i j *ᵥ fun p => F k p.1 p.2) p else 0 := by
    intro p l
    simp only [Matrix.mulVec, dotProduct, E2, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Fin d × Fin N), Matrix.single_apply]
    by_cases h : l = k
    · subst h
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm h]
  rw [← exp_E1]
  simp only [dotProduct, Fintype.sum_prod_type (α₁ := Fin d × Fin N), e, Pi.star_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma ip_J {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z] (J : Matrix Y Z ℂ)
    (h : Jᴴ * J = 1) (x : Z → ℂ) : star (J *ᵥ x) ⬝ᵥ (J *ᵥ x) = star x ⬝ᵥ x := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

lemma norm_pv {Y : Type*} [Fintype Y] [DecidableEq Y] (x : Y → ℂ) (hx : star x ⬝ᵥ x = 1) (n : ℕ) :
    ‖(WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => x)) : EuclideanSpace ℂ (Fin (n + 1) → Y))‖ = 1 := by
  have h := nsq (pv (fun _ : Fin (n + 1) => x))
  rw [pv_dot] at h
  simp only [hx, Finset.prod_const_one] at h
  have h1 : ‖(WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => x)) : EuclideanSpace ℂ (Fin (n + 1) → Y))‖ ^ 2 = 1 := by
    exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- the algebra map from matrices to operators -/
noncomputable def cl (I : Type) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →ₐ[ℂ] (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :=
  AlgHomClass.toAlgHom (toEuclideanCLM (n := I) (𝕜 := ℂ))

lemma cl_apply (I : Type) [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    cl I M = toEuclideanCLM (n := I) (𝕜 := ℂ) M := rfl

open scoped Matrix.Norms.L2Operator in
lemma cl_norm {Y : Type} [Fintype Y] [DecidableEq Y] (M : Matrix Y Y ℂ) (n : ℕ) :
    ‖cl _ (Gam n M)‖ ≤ ‖cl _ M‖ := by
  rw [cl_apply, cl_apply, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
  exact Gam_norm M

lemma cl_lln {Y : Type} [Fintype Y] [DecidableEq Y] (M : Matrix Y Y ℂ) (x : Y → ℂ)
    (hx : star x ⬝ᵥ x = 1) :
    Tendsto (fun n : ℕ => ‖cl _ (Gam n M) (WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => x)))
      - (star x ⬝ᵥ (M *ᵥ x)) • (WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => x)) :
        EuclideanSpace ℂ (Fin (n + 1) → Y))‖) atTop (𝓝 0) := lln M x hx

/-- generic matrix of free variables -/
noncomputable def XM (N r : ℕ) (k : Fin r) :
    Matrix (Fin N) (Fin N) (FreeAlgebra ℂ (Fin r × Fin N × Fin N)) :=
  Matrix.of fun i j => FreeAlgebra.ι ℂ (k, i, j)

/-- generic matrix of free variables, without labels -/
noncomputable def XV (N : ℕ) : Matrix (Fin N) (Fin N) (FreeAlgebra ℂ (Fin N × Fin N)) :=
  Matrix.of fun i j => FreeAlgebra.ι ℂ (i, j)

lemma tcomm (n L : ℕ) (h : ℕ → ℝ) :
    tpow n (m1 d N r) * cas L h (∑ k, TM d N r n k) = cas L h (TV d N n) * tpow n (m1 d N r) := by
  have h1 : ∀ a b, tpow n (m1 d N r) * (∑ k, TM d N r n k) a b = TV d N n a b * tpow n (m1 d N r) := by
    intro a b
    rw [Matrix.sum_apply]
    simp only [TM, TV, Matrix.of_apply]
    rw [← Gam_sum]
    exact Gam_intertwine _ _ _ (m1_E2 a b)
  have h2 : ∀ j a b, tpow n (m1 d N r) * ((∑ k, TM d N r n k) ^ j) a b
      = ((TV d N n) ^ j) a b * tpow n (m1 d N r) := by
    intro j
    induction j with
    | zero =>
      intro a b
      rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ j ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have h3 : ∀ j, tpow n (m1 d N r) * (trace ((∑ k, TM d N r n k) ^ j) - algebraMap ℂ _ (h j : ℂ))
      = (trace ((TV d N n) ^ j) - algebraMap ℂ _ (h j : ℂ)) * tpow n (m1 d N r) := by
    intro j
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · simp only [trace, diag_apply, Matrix.mul_sum, Matrix.sum_mul, h2]
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; simp
  rw [cas, cas, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq, sq, ← Matrix.mul_assoc, h3, Matrix.mul_assoc, h3, Matrix.mul_assoc]

theorem core (A : Matrix (Fin d) (Fin N) ℂ)
    (hA : star (fun p : Fin d × Fin N => A p.1 p.2) ⬝ᵥ (fun p : Fin d × Fin N => A p.1 p.2) = 1)
    (kk : Fin d × Fin N → Fin r) (Ro : Fin r → Fin d → Prop) (Co : Fin r → Fin N → Prop)
    (hk : ∀ k a i, (Ro k a ∧ Co k i) ↔ kk (a, i) = k) (L : ℕ) :
    ∃ M : Fin r → Matrix (Fin N) (Fin N) ℂ, (∀ k, (M k)ᴴ = M k) ∧
      (∀ j < L, trace ((∑ k, M k) ^ j) = trace ((Aᴴ * A) ^ j)) ∧
      ∀ k, ∀ j < L, trace ((M k) ^ j) = trace (((cut A kk k)ᴴ * cut A kk k) ^ j) := by
  set x : Fin d × Fin N → ℂ := fun p => A p.1 p.2 with hx
  set y : (Fin d × Fin N) × Fin r → ℂ := J1 kk *ᵥ x with hy
  have hy' : y = fun y => cut A kk y.2 y.1.1 y.1.2 := J1_vec A kk
  have hy1 : star y ⬝ᵥ y = 1 := by rw [hy, ip_J _ (J1_J1 kk), hA]
  have hH : (Aᴴ * A)ᴴ = Aᴴ * A := by simp
  have hB : ∀ k, ((cut A kk k)ᴴ * cut A kk k)ᴴ = (cut A kk k)ᴴ * cut A kk k := by simp
  set h : ℕ → ℝ := fun j => (trace ((Aᴴ * A) ^ j)).re with hh
  set g : Fin r → ℕ → ℝ := fun k j => (trace (((cut A kk k)ᴴ * cut A kk k) ^ j)).re with hg
  -- operators
  let t : ∀ n : ℕ, Fin r × Fin N × Fin N →
      (EuclideanSpace ℂ (Fin (n + 1) → (Fin d × Fin N) × Fin r) →L[ℂ]
        EuclideanSpace ℂ (Fin (n + 1) → (Fin d × Fin N) × Fin r)) :=
    fun n i => cl _ (Gam n (E2 d i.1 i.2.1 i.2.2))
  let tV : ∀ n : ℕ, Fin N × Fin N →
      (EuclideanSpace ℂ (Fin (n + 1) → (Fin d × Fin N)) →L[ℂ]
        EuclideanSpace ℂ (Fin (n + 1) → (Fin d × Fin N))) :=
    fun n i => cl _ (Gam n (E1 d i.1 i.2))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n i, ‖t n i‖ ≤ C :=
    ⟨∑ i : Fin r × Fin N × Fin N, ‖cl _ (E2 d i.1 i.2.1 i.2.2)‖, fun n i =>
      (cl_norm _ n).trans (Finset.single_le_sum
        (f := fun i : Fin r × Fin N × Fin N => ‖cl _ (E2 d i.1 i.2.1 i.2.2)‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ i))⟩
  obtain ⟨C', hC'⟩ : ∃ C : ℝ, ∀ n i, ‖tV n i‖ ≤ C :=
    ⟨∑ i : Fin N × Fin N, ‖cl _ (E1 d i.1 i.2)‖, fun n i =>
      (cl_norm _ n).trans (Finset.single_le_sum
        (f := fun i : Fin N × Fin N => ‖cl _ (E1 d i.1 i.2)‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ i))⟩
  -- free algebra elements
  let wD := ∑ k, cas L (g k) (XM N r k)
  let wP := cas L h (∑ k, XM N r k)
  let wV := cas L h (XV N)
  have eXM : ∀ n k, (XM N r k).map (ev t n) = (TM d N r n k).map (cl _) := by
    intro n k; ext1 i j; simp [XM, TM, ev, t]
  have eD : ∀ n, ev t n wD = cl _ (DM d N r n L g) := by
    intro n
    simp only [wD, DM, map_sum, map_cas, eXM]
  have eP : ∀ n, ev t n wP = cl _ (cas L h (∑ k, TM d N r n k)) := by
    intro n
    simp only [wP, map_cas]
    congr 1
    ext1 i j
    simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => congrFun (congrFun (eXM n k) i) j
  have eV : ∀ n, ev tV n wV = cl _ (cas L h (TV d N n)) := by
    intro n
    simp only [wV, map_cas]
    congr 1
  -- approximate eigenvectors
  have lD := lln_free t C hC (fun n => WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => y)))
    (fun i => ((cut A kk i.1)ᴴ * cut A kk i.1) i.2.1 i.2.2) (fun i => by
      have := cl_lln (E2 d i.1 i.2.1 i.2.2) y hy1
      rw [hy', exp_E2 (cut A kk), ← hy'] at this
      exact this) wD
  have lV := lln_free tV C' hC' (fun n => WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => x)))
    (fun i => (Aᴴ * A) i.1 i.2) (fun i => by
      have := cl_lln (E1 d i.1 i.2) x hA
      rw [hx, exp_E1 A, ← hx] at this
      exact this) wV
  have zD : FreeAlgebra.lift ℂ (fun i : Fin r × Fin N × Fin N =>
      ((cut A kk i.1)ᴴ * cut A kk i.1) i.2.1 i.2.2) wD = 0 := by
    simp only [wD, map_sum, map_cas]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : (XM N r k).map (FreeAlgebra.lift ℂ (fun i : Fin r × Fin N × Fin N =>
      ((cut A kk i.1)ᴴ * cut A kk i.1) i.2.1 i.2.2)) = (cut A kk k)ᴴ * cut A kk k := by
      ext1 i j; simp only [XM, Matrix.map_apply, Matrix.of_apply, FreeAlgebra.lift_ι_apply]
    rw [this]
    exact cas_self _ (hB k) L
  have zV : FreeAlgebra.lift ℂ (fun i : Fin N × Fin N => (Aᴴ * A) i.1 i.2) wV = 0 := by
    simp only [wV, map_cas]
    have : (XV N).map (FreeAlgebra.lift ℂ (fun i : Fin N × Fin N => (Aᴴ * A) i.1 i.2)) = Aᴴ * A := by
      ext1 i j; simp only [XV, Matrix.map_apply, Matrix.of_apply, FreeAlgebra.lift_ι_apply]
    rw [this]
    exact cas_self _ hH L
  simp only [zD, zero_smul, sub_zero, eD] at lD
  simp only [zV, zero_smul, sub_zero, eV] at lV
  have hex : ∀ n : ℕ, ∃ u : EuclideanSpace ℂ (Fin (n + 1) → (Fin d × Fin N) × Fin r), ‖u‖ = 1 ∧
      ‖ev t n (wP + wD) u‖ ≤ 2 * (‖cl _ (cas L h (TV d N n)) (WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => x)))‖
        + ‖cl _ (DM d N r n L g) (WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => y)))‖) := by
    intro n
    have hJv : toEuclideanLin (tpow n (J1 kk)) (WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => x)))
        = WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => y)) := by
      change WithLp.toLp 2 (tpow n (J1 kk) *ᵥ pv (fun _ : Fin (n + 1) => x)) = _
      rw [tpow, tens_mulVec]
    have hsS : (∑ k, TM d N r n k)ᴴ = ∑ k, TM d N r n k := by
      rw [Matrix.conjTranspose_sum]; simp only [TM_star]
    have hcm : Commute (cas L h (∑ k, TM d N r n k)) (DM d N r n L g) := by
      refine (commute_cas_of _ _ (fun a b => ?_) L h).symm
      rw [Matrix.sum_apply]
      exact Commute.sum_right _ _ _ fun k _ => (TM_DM n L g k a b).symm
    obtain ⟨u, hu, hu'⟩ := lemBm (tpow n (J1 kk)) (tpow n (m1 d N r))
      (cas L h (∑ k, TM d N r n k)) (DM d N r n L g) (cas L h (TV d N n))
      (cas_psd _ _ _ hsS) (Matrix.posSemidef_sum _ fun k _ => cas_psd _ _ _ (TM_star n k))
      (cas_psd _ _ _ (TV_star n)) hcm.eq (tcomm n L h) (DM_J kk Ro Co hk n L g)
      (by rw [tpow, tpow, tens_mul]; simp only [m1_J1]; exact tens_one)
      (WithLp.toLp 2 (pv (fun _ : Fin (n + 1) => x))) (norm_pv x hA n)
      (by rw [hJv]; exact norm_pv y hy1 n)
    refine ⟨u, hu, ?_⟩
    rw [hJv] at hu'
    have e : ev t n (wP + wD) = cl _ (cas L h (∑ k, TM d N r n k) + DM d N r n L g) := by
      rw [map_add, eP, eD, ← map_add]
    rw [e]
    exact hu'
  choose u hu hu' using hex
  have hz : ∀ K : ℝ, Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * K) atTop (𝓝 0) := fun K => by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const K
  obtain ⟨c, hc1, hc2⟩ := classical_limit t C hC (fun i => (i.1, i.2.2, i.2.1))
    (fun n i => by
      change star (toEuclideanCLM (𝕜 := ℂ) (Gam n _)) = toEuclideanCLM (𝕜 := ℂ) (Gam n _)
      rw [← map_star, Gam_star, E2_star])
    (fun i j => by
      have e : ∀ n, t n i * t n j - t n j * t n i = ((n + 1 : ℕ) : ℂ)⁻¹ •
          cl _ (Gam n (E2 d i.1 i.2.1 i.2.2 * E2 d j.1 j.2.1 j.2.2
            - E2 d j.1 j.2.1 j.2.2 * E2 d i.1 i.2.1 i.2.2)) := by
        intro n
        rw [← map_smul, ← Gam_comm, map_sub, map_mul, map_mul]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (g := fun n : ℕ => (1 / ((n : ℝ) + 1)) * ‖cl _ (E2 d i.1 i.2.1 i.2.2 * E2 d j.1 j.2.1 j.2.2
            - E2 d j.1 j.2.1 j.2.2 * E2 d i.1 i.2.1 i.2.2)‖)
        (hz _)
      rw [e, norm_smul, norm_inv, Complex.norm_natCast]
      push_cast
      rw [one_div]
      exact mul_le_mul_of_nonneg_left (cl_norm _ n) (by positivity))
    (wP + wD) u hu
    (squeeze_zero (fun n => norm_nonneg _) hu' (by simpa using (lV.add lD).const_mul 2))
  let M : Fin r → Matrix (Fin N) (Fin N) ℂ := fun k => Matrix.of fun i j => c (k, i, j)
  have hM : ∀ k, (M k)ᴴ = M k := by
    intro k; ext i j
    have := hc1 (k, i, j)
    simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply]
    rw [this, star_star]
  have eM : ∀ k, (XM N r k).map (FreeAlgebra.lift ℂ c) = M k := by
    intro k; ext1 i j; simp only [XM, Matrix.map_apply, Matrix.of_apply, FreeAlgebra.lift_ι_apply, M]
  have hzero : cas L h (∑ k, M k) + ∑ k, cas L (g k) (M k) = 0 := by
    rw [← hc2, map_add]
    congr 1
    · simp only [wP, map_cas]
      congr 1
      ext1 i j
      simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => (congrFun (congrFun (eM k) i) j).symm
    · simp only [wD, map_sum, map_cas, eM]
  have := cas_zero M hM (Aᴴ * A) hH (fun k => (cut A kk k)ᴴ * cut A kk k) hB hzero
  exact ⟨M, hM, this⟩
end LemG

/-! ### Statement and conclusion -/
section Final
open scoped ComplexOrder MatrixOrder

/-- The absolute value `|X| = (X* X)^{1/2}` of a rectangular complex matrix `X`. -/
noncomputable def matAbs {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  CFC.sqrt (Xᴴ * X)

/-- `sv X j` is the `(j+1)`-st largest singular value `μ_{j+1}(X)` of `X` (with multiplicity);
it is `0` when `j` is at least the number of columns of `X`. -/
noncomputable def sv {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (j : ℕ) : ℝ :=
  (Matrix.toEuclideanLin X).singularValues j

/-- A partitioning of the index rectangle of a `d × d'` matrix into `r` rectangular blocks.
The block `k` has size `n k × m k` and occupies the consecutive rows
`rowStart k, …, rowStart k + n k - 1` and the consecutive columns
`colStart k, …, colStart k + m k - 1` (counted from `0`); every cell lies in exactly one block. -/
structure BlockPartition (d d' r : ℕ) where
  /-- number of rows of the blocks -/
  n : Fin r → ℕ
  /-- number of columns of the blocks -/
  m : Fin r → ℕ
  /-- first row of the blocks -/
  rowStart : Fin r → ℕ
  /-- first column of the blocks -/
  colStart : Fin r → ℕ
  row_le : ∀ k, rowStart k + n k ≤ d
  col_le : ∀ k, colStart k + m k ≤ d'
  cover : ∀ (i : Fin d) (j : Fin d'), ∃! k : Fin r,
    (rowStart k ≤ i ∧ (i : ℕ) < rowStart k + n k) ∧ (colStart k ≤ j ∧ (j : ℕ) < colStart k + m k)

/-- The block `A_k` of `A`. -/
def BlockPartition.block {d d' r : ℕ} (P : BlockPartition d d' r)
    (A : Matrix (Fin d) (Fin d') ℂ) (k : Fin r) : Matrix (Fin (P.n k)) (Fin (P.m k)) ℂ :=
  Matrix.of fun i j => A ⟨P.rowStart k + i, by have := P.row_le k; omega⟩
    ⟨P.colStart k + j, by have := P.col_le k; omega⟩

/-- Bourin–Lee, *A Journey into Matrix Analysis*, arXiv:2307.03064, Question 8.4.2 ("For which
partitionings does Theorem 8.2.1 hold? For which partitionings does Corollary 8.2.2 hold?") and
the open problem on five blocks just before it, answered as: for every partitioning.

For every partitioning of a complex `d × d'` matrix `A` into rectangular blocks `A_k` of size
`n_k × m_k`:
* (Theorem 8.2.1) there are isometries `U_k ∈ M_{d', m_k}` with `|A|² = ∑ U_k |A_k|² U_k*`;
* (Corollary 8.2.2) `μ_{j_1+⋯+j_r+1}(A)² ≤ ∑ μ_{j_k+1}(A_k)²` for all integers `j_k ≥ 0`. -/
def Statement : Prop :=
  ∀ (d d' r : ℕ) (P : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ),
    (∃ U : ∀ k : Fin r, Matrix (Fin d') (Fin (P.m k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
      matAbs A ^ 2 = ∑ k, U k * matAbs (P.block A k) ^ 2 * (U k)ᴴ) ∧
    ∀ j : Fin r → ℕ, sv A (∑ k, j k) ^ 2 ≤ ∑ k, sv (P.block A k) (j k) ^ 2

lemma matAbs_sq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : matAbs X ^ 2 = Xᴴ * X := by
  rw [matAbs, sq]
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_conjTranspose_mul_self X))

lemma unit_eq {N : ℕ} (M H : Matrix (Fin N) (Fin N) ℂ) (hM : Mᴴ = M) (hH : Hᴴ = H)
    (h : ∀ j < 2 * N + 1, trace (M ^ j) = trace (H ^ j)) :
    ∃ V : Matrix (Fin N) (Fin N) ℂ, Vᴴ * V = 1 ∧ M = V * H * Vᴴ := by
  have hM' : M.IsHermitian := hM
  have hH' : H.IsHermitian := hH
  have he := eig_eq M H hM' hH' h
  have s1 := hM'.spectral_theorem
  have s2 := hH'.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at s1 s2
  rw [he] at s1
  set P : Matrix (Fin N) (Fin N) ℂ := (hM'.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hP
  set Q : Matrix (Fin N) (Fin N) ℂ := (hH'.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hQ
  set D : Matrix (Fin N) (Fin N) ℂ := diagonal (RCLike.ofReal ∘ hH'.eigenvalues) with hD
  have p1 : Pᴴ * P = 1 := Unitary.coe_star_mul_self hM'.eigenvectorUnitary
  have q1 : Qᴴ * Q = 1 := Unitary.coe_star_mul_self hH'.eigenvectorUnitary
  have q2 : Q * Qᴴ = 1 := Unitary.coe_mul_star_self hH'.eigenvectorUnitary
  have s1' : M = P * D * Pᴴ := s1
  have s2' : H = Q * D * Qᴴ := s2
  refine ⟨P * Qᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show Q * Pᴴ * (P * Qᴴ) = Q * (Pᴴ * P) * Qᴴ by simp only [Matrix.mul_assoc], p1,
      Matrix.mul_one, q2]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    conv_rhs => rw [s2']
    rw [show P * Qᴴ * (Q * D * Qᴴ) * (Q * Pᴴ) = P * (Qᴴ * Q) * D * (Qᴴ * Q) * Pᴴ by
      simp only [Matrix.mul_assoc], q1, Matrix.mul_one, Matrix.mul_one, ← s1']

/-- coordinate isometry -/
def coord {m N : ℕ} (e : Fin m → Fin N) : Matrix (Fin N) (Fin m) ℂ :=
  Matrix.of fun i q => if e q = i then 1 else 0

lemma coord_iso {m N : ℕ} (e : Fin m → Fin N) (he : Function.Injective e) :
    (coord e)ᴴ * coord e = 1 := by
  ext p q
  simp only [coord, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e p)]
  · by_cases h : p = q
    · subst h; simp
    · simp [h, show ¬ e q = e p from fun h' => h (he h').symm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma cut_eq {d N r n m : ℕ} (A : Matrix (Fin d) (Fin N) ℂ) (kk : Fin d × Fin N → Fin r) (k : Fin r)
    (e : Fin n → Fin d) (f : Fin m → Fin N) (he : Function.Injective e) (hf : Function.Injective f)
    (h : ∀ a i, kk (a, i) = k ↔ (∃ p, e p = a) ∧ ∃ q, f q = i) :
    cut A kk k = coord e * (Matrix.of fun p q => A (e p) (f q)) * (coord f)ᴴ := by
  ext a i
  simp only [cut, coord, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hk : kk (a, i) = k
  · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := (h a i).1 hk
    rw [if_pos hk, Finset.sum_eq_single q, Finset.sum_eq_single p]
    · simp
    · intro b _ hb; simp [show ¬ e b = e p from fun h' => hb (he h')]
    · simp
    · intro b _ hb; simp [show ¬ f b = f q from fun h' => hb (hf h')]
    · simp
  · rw [if_neg hk]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : f q = i
    · rw [Finset.sum_eq_zero, zero_mul]
      intro p _
      rw [if_neg, zero_mul]
      intro h2
      exact hk ((h a i).2 ⟨⟨p, h2⟩, ⟨q, h1⟩⟩)
    · simp [h1]

theorem pythagoras {d d' r : ℕ} (P : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ) :
    ∃ U : ∀ k : Fin r, Matrix (Fin d') (Fin (P.m k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      Aᴴ * A = ∑ k, U k * ((P.block A k)ᴴ * P.block A k) * (U k)ᴴ := by
  classical
  let e : ∀ k, Fin (P.n k) → Fin d := fun k p => ⟨P.rowStart k + p, by have := P.row_le k; omega⟩
  let f : ∀ k, Fin (P.m k) → Fin d' := fun k q => ⟨P.colStart k + q, by have := P.col_le k; omega⟩
  have he : ∀ k, Function.Injective (e k) := by
    intro k p q h; have := congrArg Fin.val h; simp only [e] at this; ext; omega
  have hf : ∀ k, Function.Injective (f k) := by
    intro k p q h; have := congrArg Fin.val h; simp only [f] at this; ext; omega
  have hblock : ∀ (A : Matrix (Fin d) (Fin d') ℂ) k,
      P.block A k = Matrix.of fun p q => A (e k p) (f k q) := fun A k => rfl
  by_cases hA0 : A = 0
  · refine ⟨fun k => coord (f k), fun k => coord_iso _ (hf k), ?_⟩
    have : ∀ k, P.block A k = 0 := by intro k; ext i j; simp [BlockPartition.block, hA0]
    simp only [this]
    simp [hA0]
  -- normalisation
  set s : ℝ := ∑ p : Fin d × Fin d', ‖A p.1 p.2‖ ^ 2 with hs
  have hs0 : 0 < s := by
    obtain ⟨a, i, hai⟩ : ∃ a i, A a i ≠ 0 := by
      by_contra h; push Not at h; exact hA0 (by ext a i; exact h a i)
    refine Finset.sum_pos' (fun p _ => by positivity) ⟨(a, i), Finset.mem_univ _, ?_⟩
    have := norm_pos_iff.2 hai
    positivity
  have hsq : (((√s)⁻¹ : ℝ) : ℂ) * (((√s)⁻¹ : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hs0.le]
  set A' : Matrix (Fin d) (Fin d') ℂ := (((√s)⁻¹ : ℝ) : ℂ) • A with hA'
  have hscale : ∀ {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ),
      ((((√s)⁻¹ : ℝ) : ℂ) • X)ᴴ * ((((√s)⁻¹ : ℝ) : ℂ) • X) = ((s⁻¹ : ℝ) : ℂ) • (Xᴴ * X) := by
    intro n m X
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hsq]
    simp
  have hnorm : star (fun p : Fin d × Fin d' => A' p.1 p.2) ⬝ᵥ
      (fun p : Fin d × Fin d' => A' p.1 p.2) = 1 := by
    have h1 : ∀ p : Fin d × Fin d', star (A' p.1 p.2) * A' p.1 p.2
        = ((s⁻¹ : ℝ) : ℂ) * ((‖A p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
      intro p
      rw [hA', Matrix.smul_apply, smul_eq_mul, star_mul', ← hsq]
      have h2 : star (((√s)⁻¹ : ℝ) : ℂ) = (((√s)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
      have h3 : star (A p.1 p.2) * A p.1 p.2 = ((‖A p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; exact Complex.conj_mul' _
      rw [h2, ← h3]; ring
    simp only [dotProduct, Pi.star_apply, h1]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← hs, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hs0.ne', Complex.ofReal_one]
  choose kk hkk hkk' using fun p : Fin d × Fin d' => P.cover p.1 p.2
  have hk : ∀ (k : Fin r) (a : Fin d) (i : Fin d'), ((P.rowStart k ≤ a ∧ (a : ℕ) < P.rowStart k + P.n k) ∧
      (P.colStart k ≤ i ∧ (i : ℕ) < P.colStart k + P.m k)) ↔ kk (a, i) = k := by
    intro k a i
    refine ⟨fun h => (hkk' (a, i) k h).symm, fun h => ?_⟩
    rw [← h]; exact hkk (a, i)
  obtain ⟨M, hM, hM1, hM2⟩ := core A' hnorm kk
    (fun k a => P.rowStart k ≤ a ∧ (a : ℕ) < P.rowStart k + P.n k)
    (fun k i => P.colStart k ≤ i ∧ (i : ℕ) < P.colStart k + P.m k) hk (2 * d' + 1)
  have hsM : (∑ k, M k)ᴴ = ∑ k, M k := by rw [Matrix.conjTranspose_sum]; simp only [hM]
  obtain ⟨W, hW, hW'⟩ := unit_eq (A'ᴴ * A') (∑ k, M k) (by simp) hsM (fun j hj => (hM1 j hj).symm)
  choose V hV hV' using fun k => unit_eq (M k) _ (hM k) (by simp) (hM2 k)
  have hcut : ∀ k, (cut A' kk k)ᴴ * cut A' kk k
      = coord (f k) * ((P.block A' k)ᴴ * P.block A' k) * (coord (f k))ᴴ := by
    intro k
    rw [cut_eq A' kk k (e k) (f k) (he k) (hf k) (fun a i => ?_), ← hblock]
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [show coord (f k) * ((P.block A' k)ᴴ * (coord (e k))ᴴ) *
          (coord (e k) * P.block A' k * (coord (f k))ᴴ) = coord (f k) * ((P.block A' k)ᴴ *
          (((coord (e k))ᴴ * coord (e k)) * P.block A' k)) * (coord (f k))ᴴ by
        simp only [Matrix.mul_assoc], coord_iso _ (he k), Matrix.one_mul]
    · rw [← hk k a i]
      refine and_congr ⟨fun h => ⟨⟨a - P.rowStart k, by omega⟩, ?_⟩, ?_⟩
        ⟨fun h => ⟨⟨i - P.colStart k, by omega⟩, ?_⟩, ?_⟩
      · ext; simp only [e]; omega
      · rintro ⟨p, rfl⟩; simp only [e]; omega
      · ext; simp only [f]; omega
      · rintro ⟨p, rfl⟩; simp only [f]; omega
  have hbl : ∀ k, P.block A' k = (((√s)⁻¹ : ℝ) : ℂ) • P.block A k := by
    intro k; ext i j; simp [BlockPartition.block, hA']
  refine ⟨fun k => W * V k * coord (f k), fun k => ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul]
    rw [show (coord (f k))ᴴ * ((V k)ᴴ * Wᴴ) * (W * V k * coord (f k))
      = (coord (f k))ᴴ * ((V k)ᴴ * (Wᴴ * W) * V k) * coord (f k) by simp only [Matrix.mul_assoc],
      hW, Matrix.mul_one, hV, Matrix.mul_one, coord_iso _ (hf k)]
  · have h1 : ((s⁻¹ : ℝ) : ℂ) • (Aᴴ * A) = ((s⁻¹ : ℝ) : ℂ) • ∑ k, W * V k * coord (f k) *
        ((P.block A k)ᴴ * P.block A k) * (W * V k * coord (f k))ᴴ := by
      rw [← hscale, ← hA', hW', Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_lhs => rw [hV' k, hcut, hbl, hscale]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    have h2 : ((s⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hs0).ne'
    exact smul_right_injective _ h2 h1

/-- right singular basis -/
noncomputable def rsb {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) :
    OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)) :=
  (Matrix.toEuclideanLin X).isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin

lemma rsb_apply {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (i : Fin m) :
   (LinearMap.adjoint (toEuclideanLin X) ∘ₗ (toEuclideanLin X)) (rsb X i) = ((sv X i ^ 2 : ℝ) : ℂ) • rsb X i := by
  have h00 : sv X i ^ 2 = (toEuclideanLin X).isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace_fin i :=
      (toEuclideanLin X).sq_singularValues_fin finrank_euclideanSpace_fin i
  rw [h00]
  unfold rsb
  rw [LinearMap.IsSymmetric.apply_eigenvectorBasis]
  rfl

lemma sv_quad {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin m)) :
    ‖Matrix.toEuclideanLin X x‖ ^ 2 = ∑ i : Fin m, sv X i ^ 2 * ‖inner ℂ (rsb X i) x‖ ^ 2 := by
  set T := Matrix.toEuclideanLin X
  have hs := T.isSymmetric_adjoint_comp_self
  have he : ∀ i : Fin m, (LinearMap.adjoint T ∘ₗ T) (rsb X i) = ((sv X i ^ 2 : ℝ) : ℂ) • rsb X i := by
    intro i
    exact rsb_apply X i
  have h1 : ((‖T x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x ((LinearMap.adjoint T ∘ₗ T) x) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h2 : ((‖T x‖ ^ 2 : ℝ) : ℂ) = ((∑ i : Fin m, sv X i ^ 2 * ‖inner ℂ (rsb X i) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, ← OrthonormalBasis.sum_inner_mul_inner (rsb X) x, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hs, he, inner_smul_left, ← inner_conj_symm x (rsb X i), Complex.conj_ofReal,
      Complex.ofReal_mul]
    have : ((‖inner ℂ (rsb X i) x‖ ^ 2 : ℝ) : ℂ)
        = (starRingEnd ℂ) (inner ℂ (rsb X i) x) * inner ℂ (rsb X i) x := by
      rw [Complex.conj_mul']; push_cast; rfl
    rw [this]; ring
  exact_mod_cast h2

lemma sv_anti {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) {i j : ℕ} (h : i ≤ j) :
    sv X j ^ 2 ≤ sv X i ^ 2 :=
  pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_antitone _ h) 2

lemma sv_low {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (j : ℕ) (x : EuclideanSpace ℂ (Fin m))
    (h : ∀ i : Fin m, (i : ℕ) < j → inner ℂ (rsb X i) x = 0) :
    ‖Matrix.toEuclideanLin X x‖ ^ 2 ≤ sv X j ^ 2 * ‖x‖ ^ 2 := by
  rw [sv_quad, ← OrthonormalBasis.sum_sq_norm_inner_right (rsb X) x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : (i : ℕ) < j
  · simp [h i hi]
  · exact mul_le_mul_of_nonneg_right (sv_anti X (not_lt.1 hi)) (by positivity)

lemma sv_high {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (j : ℕ) (x : EuclideanSpace ℂ (Fin m))
    (h : ∀ i : Fin m, j < (i : ℕ) → inner ℂ (rsb X i) x = 0) :
    sv X j ^ 2 * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin X x‖ ^ 2 := by
  rw [sv_quad, ← OrthonormalBasis.sum_sq_norm_inner_right (rsb X) x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : j < (i : ℕ)
  · simp [h i hi]
  · exact mul_le_mul_of_nonneg_right (sv_anti X (not_lt.1 hi)) (by positivity)

lemma nrm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin m)) :
    ((‖Matrix.toEuclideanLin X x‖ ^ 2 : ℝ) : ℂ) = star x.ofLp ⬝ᵥ ((Xᴴ * X) *ᵥ x.ofLp) := by
  have h := nsq (X *ᵥ x.ofLp)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec] at h
  exact h

lemma contr {N m : ℕ} (U : Matrix (Fin N) (Fin m) ℂ) (hU : Uᴴ * U = 1)
    (x : EuclideanSpace ℂ (Fin N)) : ‖Matrix.toEuclideanLin Uᴴ x‖ ≤ ‖x‖ := by
  set y := Matrix.toEuclideanLin Uᴴ x with hy
  have h1 : ‖Matrix.toEuclideanLin U y‖ = ‖y‖ := by
    have h := nrm U y
    rw [hU, Matrix.one_mulVec, ← nsq] at h
    have h' : ‖Matrix.toEuclideanLin U y‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'
  have h2 : ((‖y‖ ^ 2 : ℝ) : ℂ) = inner ℂ (Matrix.toEuclideanLin U y) x := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← hy,
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h3 : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    have h4 : ‖((‖y‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖Matrix.toEuclideanLin U y‖ * ‖x‖ := by
      rw [h2]; exact norm_inner_le_norm _ _
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
    exact h4
  by_contra h
  push Not at h
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem weyl {d N r : ℕ} (A : Matrix (Fin d) (Fin N) ℂ) (n m : Fin r → ℕ)
    (B : ∀ k, Matrix (Fin (n k)) (Fin (m k)) ℂ) (U : ∀ k, Matrix (Fin N) (Fin (m k)) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (h : Aᴴ * A = ∑ k, U k * ((B k)ᴴ * B k) * (U k)ᴴ)
    (j : Fin r → ℕ) : sv A (∑ k, j k) ^ 2 ≤ ∑ k, sv (B k) (j k) ^ 2 := by
  set J := ∑ k, j k with hJ
  by_cases hJN : N ≤ J
  · have : sv A J = 0 := LinearMap.singularValues_of_finrank_le _ (by
      rw [finrank_euclideanSpace_fin]; exact hJN)
    rw [this]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  push Not at hJN
  -- the linear conditions
  let Λ : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] ((Fin (N - (J + 1)) ⊕ (Σ k, Fin (j k))) → ℂ) :=
    LinearMap.pi fun i => match i with
      | Sum.inl q => (innerSL ℂ (rsb A ⟨J + 1 + q, by omega⟩)).toLinearMap
      | Sum.inr q => if hq : (q.2 : ℕ) < m q.1 then
          (innerSL ℂ (rsb (B q.1) ⟨q.2, hq⟩)).toLinearMap ∘ₗ Matrix.toEuclideanLin (U q.1)ᴴ else 0
  have hker : LinearMap.ker Λ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin, Fintype.card_sum,
      Fintype.card_sigma]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hx' : ∀ i, Λ x i = 0 := fun i => congrFun (LinearMap.mem_ker.1 hx) i
  have h1 := sv_high A J x (fun i hi => by
    have := hx' (Sum.inl ⟨i - (J + 1), by omega⟩)
    have e : (⟨J + 1 + (i - (J + 1)), by omega⟩ : Fin N) = i := by ext; simp only; omega
    simp only [Λ, LinearMap.pi_apply] at this
    rw [e] at this
    exact this)
  have h2 : ∀ k, ‖Matrix.toEuclideanLin (B k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2
      ≤ sv (B k) (j k) ^ 2 * ‖x‖ ^ 2 := by
    intro k
    refine (sv_low (B k) (j k) _ (fun i hi => ?_)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (contr _ (hU k) x) 2)
        (sq_nonneg _))
    have := hx' (Sum.inr ⟨k, ⟨i, hi⟩⟩)
    simp only [Λ, LinearMap.pi_apply, i.2, dite_true] at this
    exact this
  have h3 : ‖Matrix.toEuclideanLin A x‖ ^ 2
      = ∑ k, ‖Matrix.toEuclideanLin (B k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 := by
    have : ((‖Matrix.toEuclideanLin A x‖ ^ 2 : ℝ) : ℂ)
        = ((∑ k, ‖Matrix.toEuclideanLin (B k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 : ℝ) : ℂ) := by
      rw [nrm, h, Complex.ofReal_sum, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [nrm]
      change _ = star ((U k)ᴴ *ᵥ x.ofLp) ⬝ᵥ (((B k)ᴴ * B k) *ᵥ ((U k)ᴴ *ᵥ x.ofLp))
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact_mod_cast this
  have h4 : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx0; positivity
  have h5 : sv A J ^ 2 * ‖x‖ ^ 2 ≤ (∑ k, sv (B k) (j k) ^ 2) * ‖x‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact h1.trans (h3.le.trans (Finset.sum_le_sum fun k _ => h2 k))
  exact le_of_mul_le_mul_right h5 h4

/-- Theorem 8.2.1 and Corollary 8.2.2 hold for every partitioning into rectangular blocks. -/
theorem solution : Statement := by
  intro d d' r P A
  obtain ⟨U, hU, h⟩ := pythagoras P A
  refine ⟨⟨U, hU, ?_⟩, fun j => weyl A P.n P.m (fun k => P.block A k) U hU h j⟩
  simp only [matAbs_sq]
  exact h
end Final

end Swarm
