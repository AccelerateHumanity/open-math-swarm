import Mathlib

namespace Swarm

open Matrix Finset Topology

/-- A framework `(G, p)` in `ℝ^d` is rigid if every continuous motion of the vertices (starting at
`p`) that preserves the lengths of the edges of `G` preserves all pairwise distances. -/
def FrameworkRigid {V : Type*} {d : ℕ} (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∀ γ : unitInterval → V → EuclideanSpace ℝ (Fin d), Continuous γ → γ 0 = p →
    (∀ t u v, G.Adj u v → dist (γ t u) (γ t v) = dist (p u) (p v)) →
    ∀ t u v, dist (γ t u) (γ t v) = dist (p u) (p v)

/-- A realisation `p : V → ℝ^d` is generic if its `d|V|` coordinates are algebraically
independent over `ℚ`. -/
def Generic {V : Type*} {d : ℕ} (p : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2)

/-- `G` is generically `d`-rigid if `(G, p)` is rigid for every generic `p : V → ℝ^d`.
(Generic `p` exist, see `exists_generic`; by Asimow and Roth "every" is equivalent to "some".) -/
def GenericallyRigid {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ p : V → EuclideanSpace ℝ (Fin d), Generic p → FrameworkRigid G p

/-- The rigidity dimension `rig(G)` of a graph `G` on `n` vertices: the largest `d ≤ n - 1` such
that `G` is generically `d`-rigid (every graph is generically `0`-rigid). -/
noncomputable def rig {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {d : ℕ | d ≤ n - 1 ∧ GenericallyRigid G d}

/-- Conjecture 1.7 of J. Haslegrave, P. Michaeli and A. Nixon, "Rigidity of complements of
bounded-degree graphs", arXiv:2609.05058. Let `D = D(n) = o(n)`. Then, uniformly over all
`n`-vertex graphs `F` with maximum degree `Δ(F) ≤ D`, the complement of `F` satisfies
`rig(Fᶜ) = (1 - o(1)) n`: there is an error term `η(n) → 0`, depending only on `D`, such that
`|rig(Fᶜ) - n| ≤ η(n) n` for all `n` and all such `F`. -/
def Statement : Prop :=
  ∀ D : ℕ → ℝ, D =o[Filter.atTop] (fun n : ℕ => (n : ℝ)) →
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (F.maxDegree : ℝ) ≤ D n →
        |(rig Fᶜ : ℝ) - n| ≤ η n * n

/-- Generic realisations exist. -/
theorem exists_generic (V : Type) [Finite V] (d : ℕ) :
    ∃ p : V → EuclideanSpace ℝ (Fin d), Generic p := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have h1 := hs.isAlgebraic
    have h2 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
    have h3 : Cardinal.mk (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ≤ Cardinal.aleph0 := by
      rw [← Cardinal.mk_congr hs.1.aevalEquiv.toEquiv]
      exact Cardinal.mk_le_aleph0
    rw [Cardinal.mk_real] at h2
    exact absurd (h2.trans (max_le h3 le_rfl)) (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨f⟩ : Nonempty (V × Fin d ↪ s) := by
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (V × Fin d)
    exact ⟨e.toEmbedding.trans ((Fin.valEmbedding).trans (Infinite.natEmbedding s))⟩
  exact ⟨fun v => WithLp.toLp 2 fun i => (f (v, i) : ℝ), hs.1.comp f f.injective⟩

section real

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The matrix `[1 p]`: row `u` is `(1, p u)`. -/
def aug {R : Type*} [One R] (p : V → Fin d → R) : Matrix V (Fin (d + 1)) R :=
  Matrix.of fun u => Fin.cons 1 (p u)

/-- The only matrix supported on `F` with `Y C Zᵀ = 0` is zero. -/
def Indep {R ι : Type*} [CommRing R] (F : SimpleGraph V) (Y Z : Matrix ι V R) : Prop :=
  ∀ C : Matrix V V R, (∀ u v, ¬ F.Adj u v → C u v = 0) → Y * C * Zᵀ = 0 → C = 0

/-- Infinitesimal rigidity: a velocity `w` preserving edge lengths preserves all lengths. -/
def InfRig (G : SimpleGraph V) (q : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w : V → EuclideanSpace ℝ (Fin d),
    (∀ u v, G.Adj u v → inner ℝ (q u - q v) (w u - w v) = 0) →
    ∀ u v, inner ℝ (q u - q v) (w u - w v) = 0

omit [DecidableEq V] in
lemma mul_aug_zero {ι R : Type*} [CommRing R] {Y : Matrix ι V R} {p : V → Fin d → R}
    (h : Y * aug p = 0) : (∀ i, ∑ u, Y i u = 0) ∧ ∀ i k, ∑ u, Y i u * p u k = 0 := by
  constructor
  · intro i
    have := congrFun (congrFun h i) 0
    simpa [Matrix.mul_apply, aug] using this
  · intro i k
    have := congrFun (congrFun h i) k.succ
    simpa [Matrix.mul_apply, aug] using this

omit [DecidableEq V] in
lemma mul_aug_zero' {ι R : Type*} [CommRing R] {Y : Matrix ι V R} {p : V → Fin d → R}
    (h1 : ∀ i, ∑ u, Y i u = 0) (h2 : ∀ i k, ∑ u, Y i u * p u k = 0) : Y * aug p = 0 := by
  ext i k
  refine Fin.cases ?_ (fun k => ?_) k
  · simpa [Matrix.mul_apply, aug] using h1 i
  · simpa [Matrix.mul_apply, aug] using h2 i k

/-- Key identity: if `Y [1 q] = 0 = Z [1 q]` and `Indep`, then the complement of `F` is
infinitesimally rigid at `q`. -/
lemma infRig_of {ι : Type*} (F : SimpleGraph V) (q : V → EuclideanSpace ℝ (Fin d))
    (Y Z : Matrix ι V ℝ) (hY : Y * aug (fun u => (q u : Fin d → ℝ)) = 0)
    (hZ : Z * aug (fun u => (q u : Fin d → ℝ)) = 0) (hI : Indep F Y Z) : InfRig Fᶜ q := by
  intro w hw
  obtain ⟨y1, y2⟩ := mul_aug_zero hY
  obtain ⟨z1, z2⟩ := mul_aug_zero hZ
  set C : Matrix V V ℝ := Matrix.of fun u v => inner ℝ (q u - q v) (w u - w v) with hC
  suffices C = 0 by
    intro u v
    exact congrFun (congrFun this u) v
  apply hI
  · intro u v huv
    by_cases h : u = v
    · subst h; simp [hC]
    · exact hw u v (by simp [SimpleGraph.compl_adj, h, huv])
  · ext i j
    have e : ∀ u v, C u v = ∑ k, (q u k * w u k + q v k * w v k - q u k * w v k - q v k * w u k) := by
      intro u v
      simp only [hC, Matrix.of_apply, PiLp.inner_apply, PiLp.sub_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp; ring
    have : (Y * C * Zᵀ) i j = ∑ k, ((∑ u, Y i u * (q u k * w u k)) * (∑ v, Z j v)
        + (∑ u, Y i u) * (∑ v, Z j v * (q v k * w v k))
        - (∑ u, Y i u * q u k) * (∑ v, Z j v * w v k)
        - (∑ u, Y i u * w u k) * (∑ v, Z j v * q v k)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, e, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin d)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      first
        | (refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_; ring1)
        | (rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_; ring1)
    rw [this]
    simp [y1, y2, z1, z2]

omit [Fintype V] [DecidableEq V] in
/-- The averaging trick. -/
lemma dist_eq_of_infRig (G : SimpleGraph V) (p q : V → EuclideanSpace ℝ (Fin d))
    (h : InfRig G (fun u => (2⁻¹ : ℝ) • (p u + q u)))
    (he : ∀ u v, G.Adj u v → dist (q u) (q v) = dist (p u) (p v)) (u v : V) :
    dist (q u) (q v) = dist (p u) (p v) := by
  have key : ∀ u v, inner ℝ ((2⁻¹ : ℝ) • (p u + q u) - (2⁻¹ : ℝ) • (p v + q v))
      ((q u - p u) - (q v - p v)) = 2⁻¹ * (dist (q u) (q v) ^ 2 - dist (p u) (p v) ^ 2) := by
    intro u v
    rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have e1 : (2⁻¹ : ℝ) • (p u + q u) - (2⁻¹ : ℝ) • (p v + q v)
        = (2⁻¹ : ℝ) • ((q u - q v) + (p u - p v)) := by
      rw [← smul_sub]; congr 1; abel
    have e2 : (q u - p u) - (q v - p v) = (q u - q v) - (p u - p v) := by abel
    rw [e1, e2]
    generalize q u - q v = a
    generalize p u - p v = b
    rw [real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_comm b a]
    ring
  have h2 := h (fun u => q u - p u) (fun u v huv => by
    simp only [key, he u v huv]; ring) u v
  simp only [key] at h2
  have h3 : dist (q u) (q v) ^ 2 = dist (p u) (p v) ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h3

omit [DecidableEq V] in
/-- Equal distances give the same affine dependencies. -/
lemma mul_aug_of_dist {ι : Type*} (p q : V → EuclideanSpace ℝ (Fin d)) (Y : Matrix ι V ℝ)
    (he : ∀ u v, dist (q u) (q v) = dist (p u) (p v))
    (hY : Y * aug (fun u => (p u : Fin d → ℝ)) = 0) :
    Y * aug (fun u => (q u : Fin d → ℝ)) = 0 := by
  obtain ⟨y1, y2⟩ := mul_aug_zero hY
  refine mul_aug_zero' y1 fun i k => ?_
  have hp : ∑ u, Y i u • p u = 0 := by
    ext k
    simpa using y2 i k
  have e1 := inner_sum_smul_sum_smul_of_sum_eq_zero (s₁ := Finset.univ) (s₂ := Finset.univ) p (y1 i) p (y1 i)
  have e2 := inner_sum_smul_sum_smul_of_sum_eq_zero (s₁ := Finset.univ) (s₂ := Finset.univ) q (y1 i) q (y1 i)
  simp only [← dist_eq_norm] at e1 e2
  simp only [he] at e2
  rw [← e1, hp, inner_zero_left, inner_self_eq_zero] at e2
  have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x k) e2
  simpa using this

lemma exists_left_inv {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (P : Matrix V ι K)
    (h : ∀ x, P *ᵥ x = 0 → x = 0) : ∃ L : Matrix ι V K, L * P = 1 := by
  obtain ⟨g, hg⟩ := (Matrix.toLin' P).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr (fun x hx => h x (by simpa using hx)))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hg, Matrix.toLin'_one]

/-- Having a left inverse is determined by the left kernel. -/
lemma left_inv_of_ker {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (P Q : Matrix V ι K)
    (h : ∀ x : V → K, x ᵥ* P = 0 ↔ x ᵥ* Q = 0) (L : Matrix ι V K) (hL : L * P = 1) :
    ∃ L' : Matrix ι V K, L' * Q = 1 := by
  have hk : LinearMap.ker (Pᵀ.mulVecLin) = LinearMap.ker (Qᵀ.mulVecLin) := by
    ext x; simp [h x]
  have r1 := Pᵀ.mulVecLin.finrank_range_add_finrank_ker
  have r2 := Qᵀ.mulVecLin.finrank_range_add_finrank_ker
  have hr : Q.rank = P.rank := by
    rw [← Matrix.rank_transpose Q, ← Matrix.rank_transpose P]
    unfold Matrix.rank
    rw [hk] at r1; omega
  have hP := P.mulVecLin.finrank_range_add_finrank_ker
  have hQ := Q.mulVecLin.finrank_range_add_finrank_ker
  have hP0 : LinearMap.ker P.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have : (L * P) *ᵥ x = 0 := by
      rw [← Matrix.mulVec_mulVec, show P *ᵥ x = 0 from hx, Matrix.mulVec_zero]
    simpa [hL] using this
  have hQ0 : LinearMap.ker Q.mulVecLin = ⊥ := by
    rw [← Submodule.finrank_eq_zero (R := K)]
    rw [hP0, finrank_bot] at hP
    unfold Matrix.rank at hr
    omega
  exact exists_left_inv Q fun x hx => (LinearMap.ker_eq_bot'.mp hQ0) x hx

/-- Projection of `M` to the matrices annihilating `P` (polynomial in `P`). -/
def proj {R ι κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] (L : Matrix κ V R)
    (M : Matrix ι V R) (P : Matrix V κ R) : Matrix ι V R :=
  (L * P).det • M - M * P * (L * P).adjugate * L

omit [DecidableEq V] in
lemma proj_mul {R ι κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] (L : Matrix κ V R)
    (M : Matrix ι V R) (P : Matrix V κ R) : proj L M P * P = 0 := by
  rw [proj, Matrix.sub_mul, Matrix.mul_assoc _ L P, Matrix.mul_assoc _ _ (L * P),
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]

/-- The matrix of products `Y i u * Z j v`, `uv` an arc of `F`. -/
def tens {R ι : Type*} [CommRing R] (F : SimpleGraph V) (Y Z : Matrix ι V R) :
    Matrix {e : V × V // F.Adj e.1 e.2} (ι × ι) R :=
  Matrix.of fun e x => Y x.1 e.1.1 * Z x.2 e.1.2

variable {ι : Type*} [Fintype ι] (F : SimpleGraph V) [DecidableRel F.Adj]

lemma vecMul_tens {R : Type*} [CommRing R] (Y Z : Matrix ι V R)
    (C : Matrix V V R) (hC : ∀ u v, ¬ F.Adj u v → C u v = 0) (x : ι × ι) :
    ((fun e : {e : V × V // F.Adj e.1 e.2} => C e.1.1 e.1.2) ᵥ* tens F Y Z) x
      = (Y * C * Zᵀ) x.1 x.2 := by
  simp only [Matrix.vecMul, dotProduct, tens, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have h1 := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun e : V × V => F.Adj e.1 e.2)
    (p := fun e : V × V => F.Adj e.1 e.2) (by simp)
    (fun e => C e.1 e.2 * (Y x.1 e.1 * Z x.2 e.2))
  refine h1.symm.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · ring
  · rw [hC _ _ h]; ring

lemma indep_of_det {R : Type*} [CommRing R] [IsDomain R] (Y Z : Matrix ι V R)
    (S : Matrix (ι × ι) {e : V × V // F.Adj e.1 e.2} R) (h : (tens F Y Z * S).det ≠ 0) :
    Indep F Y Z := by
  intro C hC h0
  have h1 : (fun e : {e : V × V // F.Adj e.1 e.2} => C e.1.1 e.1.2) ᵥ* tens F Y Z = 0 := by
    ext x; rw [vecMul_tens F Y Z C hC, h0]; rfl
  have h2 := Matrix.eq_zero_of_vecMul_eq_zero h (v := fun e => C e.1.1 e.1.2) (by
    rw [← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul])
  ext u v
  by_cases huv : F.Adj u v
  · exact congrFun h2 ⟨(u, v), huv⟩
  · exact hC u v huv

/-- A certificate for rigidity at `p` which is stable under perturbation and congruence. -/
def Good (ι : Type*) [Fintype ι] (p : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (Y Z : Matrix ι V ℝ) (S : Matrix (ι × ι) {e : V × V // F.Adj e.1 e.2} ℝ)
    (L : Matrix (Fin (d + 1)) V ℝ),
    Y * aug (fun u => (p u : Fin d → ℝ)) = 0 ∧ Z * aug (fun u => (p u : Fin d → ℝ)) = 0 ∧
    (tens F Y Z * S).det ≠ 0 ∧ L * aug (fun u => (p u : Fin d → ℝ)) = 1

lemma Good.congr {p q : V → EuclideanSpace ℝ (Fin d)} (h : Good F ι p)
    (he : ∀ u v, dist (q u) (q v) = dist (p u) (p v)) : Good F ι q := by
  obtain ⟨Y, Z, S, L, hY, hZ, hS, hL⟩ := h
  obtain ⟨L', hL'⟩ := left_inv_of_ker _ (aug (fun u => (q u : Fin d → ℝ))) (fun x => by
    have a := mul_aug_of_dist p q (Matrix.replicateRow Unit x) he
    have b := mul_aug_of_dist q p (Matrix.replicateRow Unit x) (fun u v => (he u v).symm)
    have c : ∀ P : Matrix V (Fin (d+1)) ℝ, Matrix.replicateRow Unit x * P = 0 ↔ x ᵥ* P = 0 := by
      intro P
      rw [← Matrix.replicateRow_vecMul]
      constructor
      · intro h; ext i; exact congrFun (congrFun h ()) i
      · intro h; rw [h]; rfl
    rw [c, c] at a b
    exact ⟨a, b⟩) L hL
  exact ⟨Y, Z, S, L', mul_aug_of_dist p q Y he hY, mul_aug_of_dist p q Z he hZ, hS, hL'⟩

lemma Good.eventually {p : V → EuclideanSpace ℝ (Fin d)} (h : Good F ι p) :
    ∀ᶠ q in 𝓝 p, InfRig Fᶜ q := by
  obtain ⟨Y, Z, S, L, hY, hZ, hS, hL⟩ := h
  let P : (V → EuclideanSpace ℝ (Fin d)) → Matrix V (Fin (d + 1)) ℝ :=
    fun q => aug (fun u => (q u : Fin d → ℝ))
  have cP : Continuous P := by
    refine continuous_matrix fun u k => ?_
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [P, aug, Matrix.of_apply, Fin.cons_zero]; fun_prop
    · simp only [P, aug, Matrix.of_apply, Fin.cons_succ]; fun_prop
  have cp : ∀ M : Matrix ι V ℝ, Continuous fun q => proj L M (P q) := by
    intro M
    unfold proj
    fun_prop
  have cT : Continuous fun q => (tens F (proj L Y (P q)) (proj L Z (P q)) * S).det := by
    refine Continuous.matrix_det (Continuous.matrix_mul (continuous_matrix fun e x => ?_) continuous_const)
    simp only [tens, Matrix.of_apply]
    exact ((cp Y).matrix_elem _ _).mul ((cp Z).matrix_elem _ _)
  have pr : ∀ M : Matrix ι V ℝ, M * P p = 0 → proj L M (P p) = M := by
    intro M hM
    simp only [proj, hM, show L * P p = 1 from hL]
    simp
  have h0 : (tens F (proj L Y (P p)) (proj L Z (P p)) * S).det ≠ 0 := by
    rw [pr Y hY, pr Z hZ]; exact hS
  filter_upwards [cT.continuousAt.eventually_ne h0] with q hq
  exact infRig_of F q _ _ (proj_mul L Y (P q)) (proj_mul L Z (P q)) (indep_of_det F _ _ S hq)

/-- A framework with a certificate is rigid. -/
lemma Good.rigid {p : V → EuclideanSpace ℝ (Fin d)} (h : Good F ι p) : FrameworkRigid Fᶜ p := by
  intro γ hγ h0 hG
  let U : Set unitInterval := {t | ∀ u v, dist (γ t u) (γ t v) = dist (p u) (p v)}
  have hcl : IsClosed U := by
    simp only [U, Set.ofPred_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq ?_ continuous_const
    fun_prop
  have hop : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have g := (h.congr F hs).eventually
    have c : Filter.Tendsto (fun t => fun u => (2⁻¹ : ℝ) • (γ s u + γ t u)) (𝓝 s) (𝓝 (γ s)) := by
      have : Continuous (fun t => fun u => (2⁻¹ : ℝ) • (γ s u + γ t u)) := by fun_prop
      have t := this.tendsto s
      have e : (fun u => (2⁻¹ : ℝ) • (γ s u + γ s u)) = γ s := by
        ext1 u; rw [← two_smul ℝ, smul_smul]; norm_num
      rwa [e] at t
    filter_upwards [c.eventually g] with t ht u v
    rw [dist_eq_of_infRig Fᶜ (γ s) (γ t) ht (fun u v huv => by rw [hG t u v huv, hG s u v huv]) u v]
    exact hs u v
  have hU : U = Set.univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, fun u v => by rw [h0]⟩
  intro t
  have : t ∈ U := hU ▸ Set.mem_univ t
  exact this

end real

end Swarm
