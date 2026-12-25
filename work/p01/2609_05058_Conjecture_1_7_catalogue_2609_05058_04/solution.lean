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

section finite

open Classical in
/-- A finite family contains a basis of its span. -/
lemma exists_basis {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Fintype ι]
    (v : ι → W) : ∃ J : Finset ι, LinearIndependent K (fun j : J => v j) ∧
      (∀ i, ∃ a : ι → K, v i = ∑ j ∈ J, a j • v j) ∧
      J.card = Module.finrank K (Submodule.span K (Set.range v)) := by
  obtain ⟨b, -, -, h2, h3⟩ := exists_linearIndepOn_extension (K := K) (v := v) (s := ∅)
    (t := Set.univ) (linearIndepOn_empty K v) (Set.empty_subset _)
  obtain ⟨J, rfl⟩ : ∃ J : Finset ι, (J : Set ι) = b := ⟨b.toFinset, by simp⟩
  have h3' : LinearIndependent K (fun j : J => v j) := h3
  refine ⟨J, h3', fun i => ?_, ?_⟩
  · have := h2 ⟨i, trivial, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun K).mp this
    refine ⟨fun j => if h : j ∈ J then c ⟨j, h⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun j _ => by simp
  · have e : Submodule.span K (Set.range v) = Submodule.span K (Set.range fun j : J => v j) := by
      have r : Set.range (fun j : J => v j) = v '' (J : Set ι) := by
        ext x; simp
      rw [r]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_subset_range _ _))
      rintro _ ⟨i, rfl⟩
      exact h2 ⟨i, trivial, rfl⟩
    rw [e, finrank_span_eq_card h3', Fintype.card_coe]

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

omit [Fintype V] [DecidableEq V] in
/-- A matrix is determined by a spanning set of rows and a spanning set of columns. -/
lemma eq_of_rows_cols (C C' : Matrix V V K) (I J : Finset V)
    (hI : ∀ u, ∃ a : V → K, C u = ∑ i ∈ I, a i • C i)
    (hI' : ∀ u, ∃ a : V → K, C' u = ∑ i ∈ I, a i • C' i)
    (hJ : ∀ v, ∃ b : V → K, Cᵀ v = ∑ j ∈ J, b j • Cᵀ j)
    (h1 : ∀ i ∈ I, ∀ v, C i v = C' i v) (h2 : ∀ u, ∀ j ∈ J, C u j = C' u j) : C = C' := by
  ext u v
  obtain ⟨a, ha⟩ := hI u
  obtain ⟨a', ha'⟩ := hI' u
  obtain ⟨b, hb⟩ := hJ v
  have ha : ∀ w, C u w = ∑ i ∈ I, a i * C i w := fun w => by
    simpa using congrFun ha w
  have ha' : ∀ w, C' u w = ∑ i ∈ I, a' i * C i w := fun w => by
    have := congrFun ha' w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun i hi => by rw [h1 i hi]
  have hb : ∀ w, C w v = ∑ j ∈ J, b j * C w j := fun w => by
    simpa using congrFun hb w
  have key : ∀ c : V → K, ∑ i ∈ I, c i * C i v = ∑ j ∈ J, b j * ∑ i ∈ I, c i * C i j := by
    intro c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [ha, ha', key, key]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← ha, ← ha', h2 u j hj]

variable [Fintype K]

open Classical in
/-- Matrices supported on `F` whose rows are spanned by the rows in `I` and whose columns are
spanned by the columns in `J`. -/
noncomputable def Cfam (K : Type*) [Field K] [Fintype K] (F : SimpleGraph V) (I J : Finset V) :
    Finset (Matrix V V K) :=
  Finset.univ.filter fun C => (∀ u v, ¬ F.Adj u v → C u v = 0) ∧
    (∀ u, ∃ a : V → K, C u = ∑ i ∈ I, a i • C i) ∧
    (∀ v, ∃ b : V → K, Cᵀ v = ∑ j ∈ J, b j • Cᵀ j)

/-- The arcs of `F` leaving `I` or entering `J`. -/
def arcs (F : SimpleGraph V) [DecidableRel F.Adj] (I J : Finset V) : Finset (V × V) :=
  Finset.univ.filter fun e => F.Adj e.1 e.2 ∧ (e.1 ∈ I ∨ e.2 ∈ J)

lemma card_Cfam_le (F : SimpleGraph V) [DecidableRel F.Adj] (I J : Finset V) :
    (Cfam K F I J).card ≤ Fintype.card K ^ (arcs F I J).card := by
  classical
  have : Fintype.card K ^ (arcs F I J).card
      = (Finset.univ : Finset (arcs F I J → K)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  rw [this]
  refine Finset.card_le_card_of_injOn (fun C e => C e.1.1 e.1.2) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro C hC C' hC' h
  simp only [Cfam, Finset.coe_filter, Finset.mem_univ, true_and] at hC hC'
  obtain ⟨s, i, j⟩ := hC
  obtain ⟨s', i', j'⟩ := hC'
  have k : ∀ u v, (u ∈ I ∨ v ∈ J) → C u v = C' u v := by
    intro u v huv
    by_cases hA : F.Adj u v
    · exact congrFun h ⟨(u, v), by simp [arcs, hA, huv]⟩
    · rw [s u v hA, s' u v hA]
  exact eq_of_rows_cols C C' I J i i' j (fun u hu v => k u v (Or.inl hu))
    (fun u v hv => k u v (Or.inr hv))

lemma card_arcs_le (F : SimpleGraph V) [DecidableRel F.Adj] (I J : Finset V) :
    (arcs F I J).card ≤ (I.card + J.card) * F.maxDegree := by
  have aux : ∀ I : Finset V, (I.sigma fun u => F.neighborFinset u).card ≤ I.card * F.maxDegree := by
    intro I
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ F.maxDegree fun u _ => ?_).trans (by simp)
    simpa using F.degree_le_maxDegree u
  have h : arcs F I J ⊆ ((I.sigma fun u => F.neighborFinset u).image fun x => (x.1, x.2)) ∪
      ((J.sigma fun u => F.neighborFinset u).image fun x => (x.2, x.1)) := by
    rintro ⟨u, v⟩ h
    simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sigma, SimpleGraph.mem_neighborFinset]
    rcases h.2 with hu | hv
    · exact Or.inl ⟨⟨u, v⟩, ⟨hu, h.1⟩, rfl⟩
    · exact Or.inr ⟨⟨v, u⟩, ⟨hv, h.1.symm⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card h
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ I.card * F.maxDegree + J.card * F.maxDegree :=
      add_le_add (Finset.card_image_le.trans (aux I)) (Finset.card_image_le.trans (aux J))
    _ = _ := by ring

lemma card_arcs_le' (F : SimpleGraph V) [DecidableRel F.Adj] (I J : Finset V) :
    (arcs F I J).card ≤ Fintype.card V * F.maxDegree := by
  have h : arcs F I J ⊆ arcs F Finset.univ ∅ := by
    intro e he
    simp only [arcs, Finset.mem_filter] at he ⊢
    simp [he.2.1]
  refine (Finset.card_le_card h).trans ((card_arcs_le F _ _).trans ?_)
  simp

open Classical in
lemma card_ker {ι : Type*} [Fintype ι] (M : Matrix ι V K) :
    Fintype.card (LinearMap.ker M.mulVecLin) = Fintype.card K ^ (Fintype.card V - M.rank) := by
  rw [Module.card_eq_pow_finrank (K := K)]
  congr 1
  have := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at this
  unfold Matrix.rank
  omega

variable {m : ℕ}

open Classical in
/-- `Y` such that the rows of `Y C` are spanned by those in `J`. -/
noncomputable def Yset (m : ℕ) (C : Matrix V V K) (J : Finset (Fin m)) :
    Finset (Matrix (Fin m) V K) :=
  Finset.univ.filter fun Y => ∀ i, ∃ a : Fin m → K, Y i ᵥ* C = ∑ j ∈ J, a j • (Y j ᵥ* C)

lemma card_Yset_le (C : Matrix V V K) (J : Finset (Fin m)) :
    (Yset m C J).card ≤ Fintype.card K ^
      (Fintype.card V * J.card + (J.card + (Fintype.card V - C.rank)) * (m - J.card)) := by
  classical
  let N := LinearMap.ker (Cᵀ.mulVecLin)
  let g : (J → V → K) × ({i // i ∉ J} → (J → K) × N) → Matrix (Fin m) V K := fun x i =>
    if h : i ∈ J then x.1 ⟨i, h⟩ else ∑ j : J, (x.2 ⟨i, h⟩).1 j • x.1 j + ((x.2 ⟨i, h⟩).2 : V → K)
  have hs : Yset m C J ⊆ Finset.univ.image g := by
    intro Y hY
    simp only [Yset, Finset.mem_filter, Finset.mem_univ, true_and] at hY
    choose a ha using hY
    refine Finset.mem_image.mpr ⟨⟨fun j => Y j, fun i => ⟨fun j => a i j,
      ⟨Y i - ∑ j : J, a i j • Y j, ?_⟩⟩⟩, Finset.mem_univ _, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.sub_vecMul,
        ha i, Matrix.sum_vecMul, sub_eq_zero, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ => (Matrix.smul_vecMul _ _ _).symm
    · funext i
      by_cases h : i ∈ J
      · simp [g, h]
      · simp only [g, h, dite_false]; abel
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  have hN : Fintype.card N = Fintype.card K ^ (Fintype.card V - C.rank) := by
    rw [← Matrix.rank_transpose C]; exact card_ker Cᵀ
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fun, hN, Fintype.card_coe]
  have : Fintype.card {i // i ∉ J} = m - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [this, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]

open Classical in
/-- `Z` whose rows are orthogonal to the rows of `Y C` in `J`. -/
noncomputable def Zset (C : Matrix V V K) (J : Finset (Fin m)) (Y : Matrix (Fin m) V K) :
    Finset (Matrix (Fin m) V K) :=
  Finset.univ.filter fun Z => ∀ i, ∀ j ∈ J, (Y j ᵥ* C) ⬝ᵥ Z i = 0

lemma card_Zset_le (C : Matrix V V K) (J : Finset (Fin m)) (Y : Matrix (Fin m) V K)
    (hY : LinearIndependent K fun j : J => Y j ᵥ* C) :
    (Zset C J Y).card ≤ Fintype.card K ^ ((Fintype.card V - J.card) * m) := by
  classical
  let M : Matrix J V K := Matrix.of fun j => Y j ᵥ* C
  have hr : M.rank = J.card := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := finrank_span_eq_card hY
    rw [Fintype.card_coe] at this
    exact this
  let g : (Fin m → LinearMap.ker M.mulVecLin) → Matrix (Fin m) V K := fun x i => (x i : V → K)
  have hs : Zset C J Y ⊆ Finset.univ.image g := by
    intro Z hZ
    simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
    refine Finset.mem_image.mpr ⟨fun i => ⟨Z i, ?_⟩, Finset.mem_univ _, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j
    exact hZ i j j.2
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, card_ker, hr, Fintype.card_fin, ← pow_mul]

/-- The numerical inequality behind the union bound. -/
lemma num_bound (n m D e p k : ℕ) (h1 : 4 * D < m) (h2 : n * D < m ^ 2) (hp : 1 ≤ p) (hpn : p ≤ n)
    (hkp : k ≤ p) (hkm : k ≤ m) (he : e ≤ (p + p) * D) (he' : e ≤ n * D) :
    e + (n * k + (k + (n - p)) * (m - k) + (n - k) * m) + 1 ≤ 2 * m * n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hpn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkp
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have e1 : k + b + a - (k + b) = a := by omega
  have e2 : k + c - k = c := by omega
  have e3 : k + b + a - k = b + a := by omega
  rw [e1, e2, e3]
  suffices e + 1 ≤ k * k + c * k + c * b by nlinarith
  rcases le_total b (k + 2 * c) with hb | hb
  · have h3 : (k + b) * (k + c) ≤ 2 * (k * k + c * k + c * b) := by
      rcases le_total b k with hbk | hbk
      · nlinarith [Nat.mul_le_mul_right k hbk]
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbk
        have : t ≤ 2 * c := by omega
        nlinarith [Nat.mul_le_mul_left k this]
    have h4 : (k + b) * (4 * D + 1) ≤ (k + b) * (k + c) := Nat.mul_le_mul_left _ h1
    nlinarith
  · have h3 : (k + c) ^ 2 ≤ k * k + c * k + c * b := by nlinarith [Nat.mul_le_mul_left c hb]
    omega

open Classical in
/-- Pairs `(Y, Z)` for which the rows of `Y C` indexed by `J` are a basis of the row space, and
which satisfy `Y C Zᵀ = 0`. -/
noncomputable def Bset (C : Matrix V V K) (J : Finset (Fin m)) :
    Finset (Matrix (Fin m) V K × Matrix (Fin m) V K) :=
  Finset.univ.filter fun x => x.1 ∈ Yset m C J ∧
    LinearIndependent K (fun j : J => x.1 j ᵥ* C) ∧ x.2 ∈ Zset C J x.1

lemma card_Bset_le (C : Matrix V V K) (J : Finset (Fin m)) :
    (Bset C J).card ≤ Fintype.card K ^
      (Fintype.card V * J.card + (J.card + (Fintype.card V - C.rank)) * (m - J.card)
        + (Fintype.card V - J.card) * m) := by
  classical
  let A := (Yset m C J).filter fun Y => LinearIndependent K (fun j : J => Y j ᵥ* C)
  have h : Bset C J ⊆ (A.sigma fun Y => Zset C J Y).image fun x => (x.1, x.2) := by
    rintro ⟨Y, Z⟩ h
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Finset.mem_image.mpr ⟨⟨Y, Z⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ _ fun Y hY =>
    card_Zset_le C J Y (Finset.mem_filter.mp hY).2).trans ?_
  rw [smul_eq_mul, pow_add]
  exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans
    (card_Yset_le C J))

lemma Bset_empty (C : Matrix V V K) (J : Finset (Fin m)) (h : C.rank < J.card) :
    Bset C J = ∅ := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  simp only [Bset, Finset.mem_filter] at hx
  have hli := hx.2.2.1
  have := finrank_span_eq_card hli
  rw [Fintype.card_coe] at this
  have h2 : Submodule.span K (Set.range fun j : J => x.1 j ᵥ* C)
      ≤ LinearMap.range Cᵀ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨x.1 j, by simp [Matrix.mulVec_transpose]⟩
  have h3 := Submodule.finrank_mono h2
  have h4 : Module.finrank K (LinearMap.range Cᵀ.mulVecLin) = C.rank := by
    rw [← Matrix.rank_transpose C]; rfl
  omega

open Classical in
/-- The union of the bad events with given index sets. -/
noncomputable def Uset (K : Type*) [Field K] [Fintype K] (m : ℕ) (F : SimpleGraph V)
    (t : (Finset V × Finset V) × Finset (Fin m)) :
    Finset (Matrix (Fin m) V K × Matrix (Fin m) V K) :=
  if t.1.1.card = t.1.2.card ∧ 1 ≤ t.1.1.card then
    ((Cfam K F t.1.1 t.1.2).filter fun C => C.rank = t.1.1.card).biUnion fun C => Bset C t.2
  else ∅

lemma card_Uset_le (F : SimpleGraph V) [DecidableRel F.Adj] (h1 : 4 * F.maxDegree < m)
    (h2 : Fintype.card V * F.maxDegree < m ^ 2) (t : (Finset V × Finset V) × Finset (Fin m)) :
    (Uset K m F t).card ≤ Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
  classical
  obtain ⟨⟨I, I'⟩, J⟩ := t
  unfold Uset
  split_ifs with h
  · obtain ⟨h, hp⟩ := h
    simp only at h hp ⊢
    have hq : 1 ≤ Fintype.card K := Fintype.card_pos
    by_cases hk : J.card ≤ I.card
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _
        (Fintype.card K ^ (Fintype.card V * J.card + (J.card + (Fintype.card V - I.card)) *
          (m - J.card) + (Fintype.card V - J.card) * m)) fun C hC => ?_).trans ?_)
      · have := card_Bset_le C J
        rwa [(Finset.mem_filter.mp hC).2] at this
      · rw [smul_eq_mul]
        refine (Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans
          (card_Cfam_le F I I'))).trans ?_
        rw [← pow_add]
        refine Nat.pow_le_pow_right hq ?_
        have a1 := card_arcs_le F I I'
        have a2 := card_arcs_le' F I I'
        rw [← h] at a1
        have := num_bound (Fintype.card V) m F.maxDegree _ I.card J.card h1 h2 hp
          (Finset.card_le_univ I) hk (by simpa using Finset.card_le_univ J) a1 a2
        omega
    · have : (((Cfam K F I I').filter fun C => C.rank = I.card).biUnion fun C => Bset C J) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨C, hC, hx⟩ := Finset.mem_biUnion.mp hx
        rw [Bset_empty C J (by rw [(Finset.mem_filter.mp hC).2]; omega)] at hx
        exact absurd hx (Finset.notMem_empty x)
      rw [this]; simp
  · simp

lemma mem_Uset (F : SimpleGraph V) (Y Z : Matrix (Fin m) V K) (h : ¬ Indep F Y Z) :
    ∃ t, (Y, Z) ∈ Uset K m F t := by
  classical
  unfold Indep at h
  push Not at h
  obtain ⟨C, hC, h0, hne⟩ := h
  obtain ⟨I, -, hI, cI⟩ := exists_basis (K := K) (fun u => C u)
  obtain ⟨I', -, hI', cI'⟩ := exists_basis (K := K) (fun u => Cᵀ u)
  obtain ⟨J, lJ, hJ, -⟩ := exists_basis (K := K) (fun j => Y j ᵥ* C)
  have r1 : I.card = C.rank := by rw [cI, Matrix.rank_eq_finrank_span_row]; rfl
  have r2 : I'.card = C.rank := by
    rw [cI', ← Matrix.rank_transpose C, Matrix.rank_eq_finrank_span_row]; rfl
  have r3 : 1 ≤ C.rank := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    have h' : LinearMap.range C.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    have h'' : C.mulVecLin = 0 := LinearMap.range_eq_bot.mp h'
    refine hne ?_
    ext u v
    have := congrFun (LinearMap.congr_fun h'' (Pi.single v 1)) u
    simpa using this
  refine ⟨((I, I'), J), ?_⟩
  unfold Uset
  rw [ite_eq_left ⟨by simp only [r1, r2], by simp only [r1, r3]⟩]
  refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨?_, r1.symm⟩, ?_⟩
  · simp only [Cfam, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hC, hI, hI'⟩
  · simp only [Bset, Yset, Zset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hJ, lJ, fun i j _ => ?_⟩
    have := congrFun (congrFun h0 j) i
    exact this

lemma card_coloop {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι < Fintype.card V)
    (u : V) (i : ι) (S : Finset (Matrix ι V K))
    (hS : ∀ X ∈ S, ∃ s : ι → K, s i ≠ 0 ∧ s ᵥ* X = Pi.single u 1) :
    S.card ≤ Fintype.card K ^ (Fintype.card ι * Fintype.card V - 1) := by
  classical
  let g : (ι → K) × ({j // j ≠ i} → V → K) → Matrix ι V K := fun x j =>
    if h : j = i then (x.1 i)⁻¹ • (Pi.single u 1 - ∑ k : {j // j ≠ i}, x.1 k • x.2 k) else x.2 ⟨j, h⟩
  have hs : S ⊆ Finset.univ.image g := by
    intro X hX
    obtain ⟨s, hi, hs⟩ := hS X hX
    refine Finset.mem_image.mpr ⟨⟨s, fun j => X j⟩, Finset.mem_univ _, ?_⟩
    funext j
    by_cases h : j = i
    · subst h
      simp only [g, dite_true]
      rw [inv_smul_eq_iff₀ hi, ← hs, Matrix.vecMul_eq_sum, sub_eq_iff_eq_add]
      rw [← Finset.sum_subtype (Finset.univ.erase j) (p := fun k => k ≠ j) (by simp)
        (fun k => s k • X k)]
      exact (Finset.add_sum_erase _ (fun k => s k • X k) (Finset.mem_univ j)).symm
    · simp [g, h]
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun]
  have : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [this, ← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right Fintype.card_pos ?_
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hι
  rw [ha, Nat.add_sub_cancel_left]
  have : (1 + a) * Fintype.card V = Fintype.card V + Fintype.card V * a := by ring
  omega

/-- Over a large finite field there is a good pair `(Y, Z)`. -/
lemma exists_pair (F : SimpleGraph V) [DecidableRel F.Adj] (h1 : 4 * F.maxDegree < m)
    (h2 : Fintype.card V * F.maxDegree < m ^ 2) (h3 : 2 * m < Fintype.card V)
    (hq : 2 ^ Fintype.card V * 2 ^ Fintype.card V * 2 ^ m + Fintype.card V * (2 * m)
      < Fintype.card K) :
    ∃ Y Z : Matrix (Fin m) V K, Indep F Y Z ∧
      ∀ u : V, ¬ ∃ s : Fin m ⊕ Fin m → K, s ᵥ* (Matrix.fromRows Y Z) = Pi.single u 1 := by
  classical
  by_contra hcon
  push Not at hcon
  let L : V × (Fin m ⊕ Fin m) → Finset (Matrix (Fin m) V K × Matrix (Fin m) V K) := fun x =>
    Finset.univ.filter fun y => ∃ s : Fin m ⊕ Fin m → K, s x.2 ≠ 0 ∧
      s ᵥ* (Matrix.fromRows y.1 y.2) = Pi.single x.1 1
  have hL : ∀ x, (L x).card ≤ Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
    rintro ⟨u, i⟩
    have c := card_coloop (K := K) (V := V) (ι := Fin m ⊕ Fin m) (by simp; omega) u i
      ((L (u, i)).image fun y => Matrix.fromRows y.1 y.2) (by
        intro X hX
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hX
        exact (Finset.mem_filter.mp hy).2)
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h := Matrix.fromRows_inj h
      exact Prod.ext h.1 h.2)] at c
    simpa [two_mul] using c
  have cover : (Finset.univ : Finset (Matrix (Fin m) V K × Matrix (Fin m) V K)) ⊆
      (Finset.univ.biUnion (Uset K m F)) ∪ (Finset.univ.biUnion L) := by
    rintro ⟨Y, Z⟩ -
    rw [Finset.mem_union]
    by_cases hI : Indep F Y Z
    · right
      obtain ⟨u, s, hs⟩ := hcon Y Z hI
      have : s ≠ 0 := by
        rintro rfl
        have := congrFun hs u
        simp at this
      obtain ⟨i, hi⟩ := Function.ne_iff.mp this
      exact Finset.mem_biUnion.mpr ⟨(u, i), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hi, hs⟩⟩
    · left
      obtain ⟨t, ht⟩ := mem_Uset F Y Z hI
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
  have c := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have c1 : (Finset.univ.biUnion (Uset K m F)).card ≤
      (2 ^ Fintype.card V * 2 ^ Fintype.card V * 2 ^ m) *
        Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      card_Uset_le F h1 h2 t).trans ?_)
    simp
  have c2 : (Finset.univ.biUnion L).card ≤
      (Fintype.card V * (2 * m)) * Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ => hL t).trans ?_)
    simp [two_mul]
  have tot : (Finset.univ : Finset (Matrix (Fin m) V K × Matrix (Fin m) V K)).card
      = Fintype.card K ^ (2 * m * Fintype.card V) := by
    have : Fintype.card (Matrix (Fin m) V K) = Fintype.card K ^ (Fintype.card V * m) := by
      change Fintype.card (Fin m → V → K) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, pow_mul]
    rw [Finset.card_univ, Fintype.card_prod, this, ← pow_add]
    congr 1; ring
  rw [tot] at c
  have hpos : 1 ≤ 2 * m * Fintype.card V := by
    have : 0 < m := by omega
    have : 0 < Fintype.card V := by omega
    exact Nat.succ_le_of_lt (by positivity)
  have e : Fintype.card K ^ (2 * m * Fintype.card V)
      = Fintype.card K * Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : 0 < Fintype.card K ^ (2 * m * Fintype.card V - 1) := pow_pos Fintype.card_pos _
  have := Nat.mul_lt_mul_of_pos_right hq hp
  rw [e] at c
  nlinarith

end finite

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

end Swarm
