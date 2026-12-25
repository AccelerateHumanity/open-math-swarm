import Mathlib

open Set Metric Topology Filter

namespace Swarm

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body of `E n`: a compact convex set with nonempty interior. -/
structure Body (n : ℕ) where
  /-- the underlying set of points -/
  carrier : Set (E n)
  convex : Convex ℝ carrier
  isCompact : IsCompact carrier
  interior_nonempty : (interior carrier).Nonempty

/-- The Banach-Mazur distance (Definition 1 of the source):
`d_BM(C, D) = inf {l : D ⊆ a(C) ⊆ h_l(D)}`, where `a` runs over the (invertible) affine
transformations of `E n` and `h_l` over the homotheties with an arbitrary centre `c` and ratio
`l > 0`.  The value is taken in `[0, ∞]`, so that no junk values can occur. -/
noncomputable def dBM {n : ℕ} (C D : Body n) : ENNReal :=
  ⨅ (a : E n ≃ᵃ[ℝ] E n) (c : E n) (l : ℝ) (_ : 0 < l)
    (_ : D.carrier ⊆ a '' C.carrier ∧
      a '' C.carrier ⊆ (AffineMap.homothety c l : E n →ᵃ[ℝ] E n) '' D.carrier),
    ENNReal.ofReal l

/-- `T` is an `n`-dimensional simplex: the convex hull of `n + 1` affinely independent points. -/
def IsSimplex {n : ℕ} (T : Body n) : Prop :=
  ∃ v : Fin (n + 1) → E n, AffineIndependent ℝ v ∧ T.carrier = convexHull ℝ (Set.range v)

/-- M. Lassak and S. J. Szarek, "Banach-Mazur distance and related methods of comparing convex
bodies", arXiv:2611.21947, Problem 12, first part: "Improve this estimate or show that it is
optimal", where the estimate is Novotny's `d_BM(C, T) ≤ 13/3` for every convex body `C` in
dimension three and the tetrahedron `T`.  The statement: the estimate can be improved, namely
`d_BM(C, T) ≤ 21/5 < 13/3` for every convex body `C` in dimension three.
The second part of Problem 12, about general dimension, is not addressed. -/
def Statement : Prop :=
  ∀ C T : Body 3, IsSimplex T → dBM C T ≤ ENNReal.ofReal (21 / 5)

variable {n : ℕ}

/-! ### The relation "distance at most `r`" for sets -/

/-- `K ⊆ a(L) ⊆ t + r K` for some affine bijection `a` and some translation vector `t`. -/
def Rel (K L : Set (E n)) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (t : E n),
    K ⊆ a '' L ∧ a '' L ⊆ (fun p => t + r • p) '' K

/-- The map `p ↦ t + r p` as an affine bijection. -/
noncomputable def scal (t : E n) (r : ℝ) (hr : r ≠ 0) : E n ≃ᵃ[ℝ] E n :=
  (LinearEquiv.smulOfNeZero ℝ (E n) r hr).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (E n) t)

lemma scal_apply (t : E n) (r : ℝ) (hr : r ≠ 0) (p : E n) : scal t r hr p = t + r • p := by
  simp [scal]

lemma affine_smul (a : E n →ᵃ[ℝ] E n) (t p : E n) (r : ℝ) :
    a (t + r • p) = (a t - r • a 0) + r • a p := by
  have h1 := a.map_vadd (0 : E n) (t + r • p)
  have h2 := a.map_vadd (0 : E n) t
  have h3 := a.map_vadd (0 : E n) p
  simp only [vadd_eq_add, add_zero, map_add, map_smul] at h1 h2 h3
  rw [h1, h2, h3]; module

lemma Rel.trans {K L M : Set (E n)} {r s : ℝ} (h1 : Rel K L r) (h2 : Rel L M s) :
    Rel K M (r * s) := by
  obtain ⟨hr, a, t, h1a, h1b⟩ := h1
  obtain ⟨hs, b, u, h2a, h2b⟩ := h2
  refine ⟨mul_pos hr hs, b.trans a, a u - s • a 0 + s • t, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := h1a hx
    obtain ⟨z, hz, rfl⟩ := h2a hy
    exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := h2b ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxy⟩ := h1b ⟨y, hy, rfl⟩
    refine ⟨x, hx, ?_⟩
    have := affine_smul (a : E n →ᵃ[ℝ] E n) u y s
    simp only [AffineEquiv.coe_toAffineMap] at this
    change _ = a (b z)
    rw [← hyz]
    change _ = a (u + s • y)
    rw [this, ← hxy]
    simp only
    module

lemma Rel.symm {K L : Set (E n)} {r : ℝ} (h : Rel K L r) : Rel L K r := by
  obtain ⟨hr, a, t, h1, h2⟩ := h
  refine ⟨hr, (scal t r hr.ne').trans a.symm, a.symm t - r • a.symm 0, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h2 ⟨x, hx, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp only [AffineEquiv.trans_apply, scal_apply]
    simp only at hxy
    rw [hxy]; simp
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h1 hx
    refine ⟨y, hy, ?_⟩
    have := affine_smul (a.symm : E n →ᵃ[ℝ] E n) t (a y) r
    simp only [AffineEquiv.coe_toAffineMap] at this
    simp only [AffineEquiv.trans_apply, scal_apply]
    rw [this]; simp

lemma Rel.mono {K L : Set (E n)} (hK : Convex ℝ K) (hne : K.Nonempty) {r s : ℝ}
    (h : Rel K L r) (hrs : r ≤ s) : Rel K L s := by
  obtain ⟨hr, a, t, h1, h2⟩ := h
  obtain ⟨k, hk⟩ := hne
  have hs : 0 < s := hr.trans_le hrs
  refine ⟨hs, a, t - (s - r) • k, h1, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h2 hx
  refine ⟨(r / s) • y + ((s - r) / s) • k, hK hy hk (by positivity)
    (div_nonneg (by linarith) hs.le) (by field_simp; ring), ?_⟩
  simp only [smul_add, smul_smul]
  rw [mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  module

/-- Images under affine bijections are at distance one. -/
lemma Rel.image (L : Set (E n)) (a : E n ≃ᵃ[ℝ] E n) : Rel (a '' L) L 1 :=
  ⟨one_pos, a, 0, subset_rfl, fun x hx => ⟨x, hx, by simp⟩⟩

lemma dBM_le {K L : Body n} {r : ℝ} (hr : 1 < r) (h : Rel L.carrier K.carrier r) :
    dBM K L ≤ ENNReal.ofReal r := by
  obtain ⟨h0, a, t, h1, h2⟩ := h
  refine iInf_le_of_le a (iInf_le_of_le ((1 - r)⁻¹ • t) (iInf_le_of_le r
    (iInf_le_of_le h0 (iInf_le_of_le ⟨h1, ?_⟩ le_rfl))))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h2 hx
  refine ⟨y, hy, ?_⟩
  have h3 : (1 - r) ≠ 0 := by linarith
  rw [AffineMap.homothety_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  have : t = (1 - r) • ((1 - r)⁻¹ • t) := by rw [smul_smul, mul_inv_cancel₀ h3, one_smul]
  conv_rhs => rw [this]
  module

/-! ### Families of maximal determinant -/

/-- Determinant of a family of `N` vectors (as rows). -/
noncomputable def dt {N : ℕ} (v : Fin N → Fin N → ℝ) : ℝ := (Matrix.of v).det

lemma dt_cont {N : ℕ} : Continuous (dt (N := N)) :=
  Continuous.matrix_det (continuous_id)

lemma cramer {N : ℕ} (v : Fin N → Fin N → ℝ) (y : Fin N → ℝ) :
    ∑ i, dt (Function.update v i y) • v i = dt v • y := by
  have h := Matrix.mulVec_cramer (Matrix.of v).transpose y
  rw [Matrix.det_transpose] at h
  rw [dt, ← h]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cramer_transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; rfl

lemma dt_indep {N : ℕ} {v : Fin N → Fin N → ℝ} : dt v ≠ 0 ↔ LinearIndependent ℝ v := by
  rw [dt, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of v)).symm

/-! ### Simplices and barycentric coordinates -/

/-- Homogeneous coordinates `(1, x)`. -/
def lft (x : E n) : Fin (n + 1) → ℝ := Fin.cons 1 fun i => x i

lemma lft_cont : Continuous (lft (n := n)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [lft] using continuous_const
  · simp only [lft, Fin.cons_succ]; fun_prop

/-- The determinant of the lifted family. -/
noncomputable def dd (p : Fin (n + 1) → E n) : ℝ := dt fun i => lft (p i)

/-- Barycentric coordinates with respect to `p`. -/
noncomputable def bc (p : Fin (n + 1) → E n) (i : Fin (n + 1)) (x : E n) : ℝ :=
  dt (Function.update (fun i => lft (p i)) i (lft x)) / dd p

lemma bc_lft {p : Fin (n + 1) → E n} (hp : dd p ≠ 0) (x : E n) :
    ∑ i, bc p i x • lft (p i) = lft x := by
  have h := congrArg (fun z => (dd p)⁻¹ • z) (cramer (fun i => lft (p i)) (lft x))
  rw [Finset.smul_sum] at h
  change _ = (dd p)⁻¹ • dd p • lft x at h
  rw [smul_smul, inv_mul_cancel₀ hp, one_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, bc, div_eq_inv_mul]

lemma bc_sum {p : Fin (n + 1) → E n} (hp : dd p ≠ 0) (x : E n) : ∑ i, bc p i x = 1 := by
  have h := congrFun (bc_lft hp x) 0
  simpa [lft, Finset.sum_apply] using h

lemma bc_comb {p : Fin (n + 1) → E n} (hp : dd p ≠ 0) (x : E n) : ∑ i, bc p i x • p i = x := by
  ext k
  have h := congrFun (bc_lft hp x) k.succ
  simpa [lft, Finset.sum_apply] using h

lemma dd_iff {p : Fin (n + 1) → E n} : dd p ≠ 0 ↔ AffineIndependent ℝ p := by
  rw [dd, dt_indep, affineIndependent_iff, linearIndependent_iff']
  refine forall_congr' fun s => forall_congr' fun w => ?_
  have h1 : (∑ i ∈ s, w i • lft (p i) = 0) ↔ (s.sum w = 0 ∧ ∑ i ∈ s, w i • p i = 0) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := congrFun h 0
        simpa [lft, Finset.sum_apply] using this
      · ext k
        have := congrFun h k.succ
        simpa [lft, Finset.sum_apply] using this
    · rintro ⟨h, h'⟩
      ext k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa [lft, Finset.sum_apply] using h
      · have := congrArg (fun z : E n => z k) h'
        simpa [lft, Finset.sum_apply] using this
  rw [h1, and_imp]

lemma dd_cont : Continuous (dd (n := n)) :=
  dt_cont.comp (continuous_pi fun i => lft_cont.comp (continuous_apply i))

lemma bc_num_cont (i : Fin (n + 1)) : Continuous fun q : (Fin (n + 1) → E n) × E n =>
    dt (Function.update (fun i => lft (q.1 i)) i (lft q.2)) := by
  refine dt_cont.comp ?_
  refine Continuous.update (continuous_pi fun j => ?_) i (lft_cont.comp continuous_snd)
  exact lft_cont.comp ((continuous_apply j).comp continuous_fst)

/-- If the simplex with vertices `p i` in `D` has barycentric coordinates at least `-m i` on `D`,
then `D` is covered by a copy of size `1 + ∑ m i`. -/
lemma good_rel {D : Set (E n)} {c : ℝ} {p : Fin (n + 1) → E n} {m : Fin (n + 1) → ℝ}
    (hp : ∀ i, p i ∈ D) (hd : dd p ≠ 0) (hm : ∀ i, ∀ x ∈ D, -m i ≤ bc p i x)
    (h0 : 0 < 1 + ∑ i, m i) (hc : 1 + ∑ i, m i ≤ c) (hD : Convex ℝ D) :
    Rel (convexHull ℝ (range p)) D c := by
  refine Rel.mono (convex_convexHull ℝ _) ((range_nonempty p).convexHull)
    ⟨h0, AffineEquiv.refl ℝ _, -∑ i, m i • p i, ?_, ?_⟩ hc
  · intro x hx
    exact ⟨x, convexHull_min (by rintro _ ⟨i, rfl⟩; exact hp i) hD hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨∑ i, ((bc p i x + m i) / (1 + ∑ i, m i)) • p i, ?_, ?_⟩
    · refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_
        fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
      · exact div_nonneg (by linarith [hm i x hx]) h0.le
      · rw [← Finset.sum_div, Finset.sum_add_distrib, bc_sum hd, div_self h0.ne']
    · simp only [AffineEquiv.refl_apply]
      conv_rhs => rw [← bc_comb hd x]
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ h0.ne']
      module

/-! ### Affine normalisation -/

lemma affine_comb (a : E n →ᵃ[ℝ] E n) {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∑ i, w i = 1)
    (p : ι → E n) : a (∑ i, w i • p i) = ∑ i, w i • a (p i) := by
  have h : ∀ x, a x = a.linear x + a 0 := fun x => congrFun a.decomp x
  rw [h, map_sum]
  simp_rw [h (p _), smul_add, map_smul]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]

lemma exists_equiv {p q : Fin (n + 1) → E n} (hp : AffineIndependent ℝ p)
    (hq : AffineIndependent ℝ q) : ∃ a : E n ≃ᵃ[ℝ] E n, ∀ i, a (p i) = q i := by
  have aux : ∀ {p : Fin (n + 1) → E n}, AffineIndependent ℝ p →
      ∃ b : Module.Basis (Fin n) ℝ (E n), ∀ i, b i = p i.succ - p 0 := by
    intro p hp
    have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).1 hp
    have h2 : LinearIndependent ℝ fun i : Fin n => p i.succ - p 0 :=
      h1.comp (fun i : Fin n => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin (n + 1) // x ≠ 0}))
        (fun i k h => Fin.succ_injective _ (congrArg Subtype.val h))
    by_cases hn : n = 0
    · subst hn
      exact ⟨(EuclideanSpace.basisFun (Fin 0) ℝ).toBasis, fun i => i.elim0⟩
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact ⟨basisOfLinearIndependentOfCardEqFinrank h2 (by simp), fun i => by simp⟩
  obtain ⟨b, hb⟩ := aux hp
  obtain ⟨b', hb'⟩ := aux hq
  let e := b.equiv b' (Equiv.refl _)
  refine ⟨((AffineEquiv.constVAdd ℝ (E n) (-p 0)).trans e.toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ (E n) (q 0)), fun i => ?_⟩
  have h3 : ∀ x, (((AffineEquiv.constVAdd ℝ (E n) (-p 0)).trans e.toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ (E n) (q 0))) x = q 0 + e (x - p 0) := fun x => by
      simp [sub_eq_neg_add]
  rw [h3]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [← hb i, Module.Basis.equiv_apply, Equiv.refl_apply, hb']; abel

lemma exists_std (n : ℕ) : ∃ s : Fin (n + 1) → E n, AffineIndependent ℝ s := by
  refine ⟨Fin.cons 0 fun i => EuclideanSpace.basisFun (Fin n) ℝ i, dd_iff.1 ?_⟩
  rw [dd, dt_indep, Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∀ k : Fin n, g k.succ = 0 := by
    intro k
    have := congrFun hg k.succ
    simpa [lft, Finset.sum_apply, Fin.sum_univ_succ, Pi.single_apply] using this
  have h0 := congrFun hg 0
  simp [lft, Finset.sum_apply, Fin.sum_univ_succ, h1] at h0
  exact fun i => Fin.cases h0 h1 i


lemma exists_fam (C : Body n) {s : Fin (n + 1) → E n} (hs : AffineIndependent ℝ s) :
    ∃ p : Fin (n + 1) → E n, (∀ i, p i ∈ C.carrier) ∧ AffineIndependent ℝ p := by
  obtain ⟨c, hc⟩ := C.interior_nonempty
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hR : 0 ≤ ∑ i, ‖s i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  set R := ∑ i, ‖s i‖
  have hr : 0 < ε / (R + 1) := by positivity
  refine ⟨fun i => scal c (ε / (R + 1)) hr.ne' (s i), fun i => ?_, ?_⟩
  · refine interior_subset (hb ?_)
    change dist (scal c (ε / (R + 1)) hr.ne' (s i)) c < ε
    rw [scal_apply, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    have : ‖s i‖ ≤ R := Finset.single_le_sum (f := fun i => ‖s i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · exact (AffineEquiv.affineIndependent_iff (scal c (ε / (R + 1)) hr.ne')).2 hs

/-! ### The new estimate -/

/-- A simplex of maximal volume in `C`: all barycentric coordinates are at most one on `C`. -/
lemma max_simplex (C : Body n) : ∃ p : Fin (n + 1) → E n, (∀ i, p i ∈ C.carrier) ∧ dd p ≠ 0 ∧
    ∀ i, ∀ x ∈ C.carrier, |bc p i x| ≤ 1 := by
  obtain ⟨s, hs⟩ := exists_std n
  obtain ⟨p0, hp0, hi0⟩ := exists_fam C hs
  have h2 : IsCompact (Set.univ.pi fun _ : Fin (n + 1) => C.carrier) :=
    isCompact_univ_pi fun _ => C.isCompact
  obtain ⟨p, hp, hmax⟩ := h2.exists_isMaxOn ⟨p0, fun i _ => hp0 i⟩ dd_cont.abs.continuousOn
  have hp' : ∀ i, p i ∈ C.carrier := fun i => hp i (mem_univ i)
  have hd : dd p ≠ 0 := abs_pos.1 ((abs_pos.2 (dd_iff.2 hi0)).trans_le
    (hmax (fun i _ => hp0 i)))
  refine ⟨p, hp', hd, fun i x hx => ?_⟩
  rw [bc, abs_div, div_le_one (abs_pos.2 hd)]
  have h5 : Function.update (fun i => lft (p i)) i (lft x) =
      fun k => lft (Function.update p i x k) := by
    ext1 k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [h5]
  refine hmax (a := Function.update p i x) fun k _ => ?_
  by_cases hk : k = i
  · subst hk; simpa using hx
  · simpa [hk] using hp' k

/-- The most negative value `-m i` of each barycentric coordinate is attained. -/
lemma exists_min (C : Body n) (p : Fin (n + 1) → E n) (i : Fin (n + 1)) :
    ∃ y ∈ C.carrier, ∀ x ∈ C.carrier, bc p i y ≤ bc p i x := by
  have hc : Continuous fun x => bc p i x :=
    ((bc_num_cont i).comp (Continuous.prodMk_right p)).div_const _
  exact C.isCompact.exists_isMinOn (C.interior_nonempty.mono interior_subset) hc.continuousOn

/-- Comparison with a homothetic copy of `-T`. -/
lemma neg_rel (hn : 2 ≤ n) (C : Body n) (p : Fin (n + 1) → E n) (hp : ∀ i, p i ∈ C.carrier)
    (hd : dd p ≠ 0) (hb : ∀ i, ∀ x ∈ C.carrier, bc p i x ≤ 1)
    (y : Fin (n + 1) → E n) (hy : ∀ i, y i ∈ C.carrier) (m : Fin (n + 1) → ℝ)
    (hm : ∀ i, bc p i (y i) = - m i) (hm1 : ∀ i, m i ≤ 1) :
    Rel (convexHull ℝ (range p)) C.carrier (n * (n - (∑ i, m i) / 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : ∑ i, m i ≤ n + 1 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm1 i
    simpa using this
  set S := ∑ i, m i with hSdef
  have hq : 0 < n - S / 2 := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (n - S / 2)⁻¹ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ * (n - S / 2) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hq.ne'
  have hρ2 : ρ ≤ 2 := by nlinarith
  obtain ⟨g, hg⟩ : ∃ g : E n, g = ∑ j, (ρ * (1 - m j / 2)) • p j := ⟨_, rfl⟩
  -- the vertices of the inner copy of `-T`
  have hu : ∀ k, g + (-ρ) • p k ∈ C.carrier := by
    intro k
    let w : Fin (n + 1) → ℝ := fun j =>
      ρ * (1 - m j / 2) - (if j = k then ρ else 0) - ρ / 2 * bc p j (y k)
    have hw0 : ∀ j, 0 ≤ w j := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp only [w, ite_true, hm]
        nlinarith
      · simp only [w, ite_eq_right hj]
        have h1 := hb j (y k) (hy k)
        have h2 := hm1 j
        nlinarith
    have hw1 : ∑ j, w j + ρ / 2 = 1 := by
      simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, bc_sum hd,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ← hSdef]
      push_cast
      linarith
    have hcomb : g + (-ρ) • p k = ∑ j, w j • p j + (ρ / 2) • y k := by
      have h3 : (ρ / 2) • y k = ∑ j, (ρ / 2 * bc p j (y k)) • p j := by
        conv_lhs => rw [← bc_comb hd (y k)]
        rw [Finset.smul_sum]
        simp only [smul_smul]
      have h4 : (-ρ) • p k = ∑ j, (-(if j = k then ρ else 0)) • p j := by
        simp [ite_smul]
      rw [h3, h4, hg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w]
      module
    rw [hcomb]
    have h5 := C.convex.sum_mem (t := (Finset.univ : Finset (Option (Fin (n + 1)))))
      (w := fun o => o.elim (ρ / 2) w) (z := fun o => o.elim (y k) p)
      (fun o _ => by cases o with
        | none => exact (half_pos hρ0).le
        | some j => exact hw0 j)
      (by rw [Fintype.sum_option]; simp only [Option.elim]; linarith)
      (fun o _ => by cases o with
        | none => exact hy k
        | some j => exact hp j)
    rw [Fintype.sum_option] at h5
    simpa only [Option.elim, add_comm] using h5
  let b := scal g (-ρ) (neg_ne_zero.2 hρ0.ne')
  have hbC : b '' convexHull ℝ (range p) ⊆ C.carrier := by
    have h1 := AffineMap.image_convexHull (b : E n →ᵃ[ℝ] E n) (range p)
    rw [AffineEquiv.coe_toAffineMap] at h1
    rw [h1]
    refine convexHull_min ?_ C.convex
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [scal_apply]
    exact hu k
  have hR : 0 < (n : ℝ) * (n - S / 2) := by positivity
  have hRρ : (n : ℝ) * (n - S / 2) * ρ = n := by linear_combination (n : ℝ) * hρ1
  have key : Rel (b '' convexHull ℝ (range p)) C.carrier (n * (n - S / 2)) := by
    refine ⟨hR, AffineEquiv.refl ℝ _, ∑ i, p i - ((n : ℝ) * (n - S / 2)) • g, ?_, ?_⟩
    · intro x hx; exact ⟨x, hbC hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hz : ∑ k, ((1 - bc p k x) / n) • p k ∈ convexHull ℝ (range p) := by
        refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_
          fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
        · exact div_nonneg (by linarith [hb i x hx]) (by linarith)
        · rw [← Finset.sum_div, Finset.sum_sub_distrib, bc_sum hd]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          push_cast
          rw [add_sub_cancel_right, div_self (by linarith)]
      refine ⟨_, ⟨_, hz, rfl⟩, ?_⟩
      have h6 : (n : ℝ) • ∑ k, ((1 - bc p k x) / n) • p k = ∑ k, p k - x := by
        conv_rhs => rw [← bc_comb hd x]
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ (by linarith : (n : ℝ) ≠ 0)]
        module
      simp only [AffineEquiv.refl_apply, b, scal_apply]
      rw [smul_add, smul_smul, mul_neg, hRρ, neg_smul, h6]
      abel
  simpa using (Rel.image _ b).symm.trans key

/-- In every dimension `n ≥ 2`, `d_BM(C, T) ≤ n (2 n + 1) / (n + 2)`. -/
theorem bound (hn : 2 ≤ n) (C T : Body n) (hTs : IsSimplex T) :
    dBM C T ≤ ENNReal.ofReal (n * (2 * n + 1) / (n + 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨q, hq, hT⟩ := hTs
  obtain ⟨p, hp, hd, hb⟩ := max_simplex C
  choose y hy hmin using exists_min C p
  have hTne : T.carrier.Nonempty := T.interior_nonempty.mono interior_subset
  have hself : ∀ i k, k ≠ i → bc p i (p k) = 0 := by
    intro i k hk
    rw [bc, div_eq_zero_iff]
    left
    exact Matrix.det_zero_of_row_eq hk (by
      ext l
      simp [Function.update_of_ne hk])
  have hm0 : ∀ i, bc p i (y i) ≤ 0 := by
    intro i
    have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨k, hk⟩ := exists_ne i
    exact (hmin i _ (hp k)).trans (hself i k hk).le
  have hne : (n : ℝ) + 2 ≠ 0 := by linarith
  have hrel : Rel (convexHull ℝ (range p)) C.carrier (n * (2 * n + 1) / (n + 2)) := by
    set S := ∑ i, -bc p i (y i) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => neg_nonneg.2 (hm0 i)
    by_cases h : S ≤ 2 * (n ^ 2 - 1) / (n + 2)
    · refine good_rel (m := fun i => -bc p i (y i)) hp hd
        (fun i x hx => by rw [neg_neg]; exact hmin i x hx) (by linarith) ?_ C.convex
      have : (n : ℝ) * (2 * n + 1) / (n + 2) = 1 + 2 * (n ^ 2 - 1) / (n + 2) := by
        field_simp; ring
      rw [this]; linarith
    · have h1 := neg_rel hn C p hp hd (fun i x hx => (abs_le.1 (hb i x hx)).2) y hy
        (fun i => -bc p i (y i)) (fun i => by ring)
        (fun i => by linarith [(abs_le.1 (hb i _ (hy i))).1])
      refine h1.mono (convex_convexHull ℝ _) (range_nonempty p).convexHull ?_
      rw [← hS]
      have h2 : 2 * ((n : ℝ) ^ 2 - 1) / (n + 2) ≤ S := (not_le.1 h).le
      have h3 : (n : ℝ) * (2 * n + 1) / (n + 2) = n * (n - 2 * (n ^ 2 - 1) / (n + 2) / 2) := by
        field_simp; ring
      rw [h3]
      refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  obtain ⟨b, hbq⟩ := exists_equiv (dd_iff.1 hd) hq
  have hTb : T.carrier = b '' convexHull ℝ (range p) := by
    rw [hT]
    have h1 := AffineMap.image_convexHull (b : E n →ᵃ[ℝ] E n) (range p)
    rw [AffineEquiv.coe_toAffineMap] at h1
    rw [h1, ← range_comp]
    congr 2
    ext1 i
    exact (hbq i).symm
  have h1 : Rel T.carrier C.carrier (n * (2 * n + 1) / (n + 2)) := by
    rw [hTb]
    simpa using (Rel.image _ b).trans hrel
  refine dBM_le ?_ h1
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

theorem solution : Statement := by
  intro C T hT
  have h := bound (n := 3) (by norm_num) C T hT
  norm_num at h
  exact h

end Swarm
