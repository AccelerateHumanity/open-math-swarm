import Mathlib

namespace Swarm

open Set
open scoped MatrixOrder ComplexOrder

/-- The Euclidean space `E^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Banach-Mazur distance, formula (1) of the paper:
`d_BM(C, D) = inf {l : D ⊆ a(C) ⊆ h_l(D)}`, where `a` runs over the (invertible) affine
transformations and `h_l` over the homotheties of positive ratio `l` (with any centre `p`). -/
noncomputable def dBM {n : ℕ} (C D : Set (E n)) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (p : E n),
    D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety p l '' D}

/-- `K` is centrally symmetric: it is symmetric about some point `c`. -/
def CentrallySymmetric {n : ℕ} (K : Set (E n)) : Prop :=
  ∃ c : E n, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K

/-- The unit ball `B_1^n` of the `ℓ_1` norm (for `n = 3` the octahedron). -/
def octahedron (n : ℕ) : Set (E n) := {x | ∑ i, |x i| ≤ 1}

/-- The unit ball `B_∞^n` of the `ℓ_∞` norm, `max_i |x_i| ≤ 1` (for `n = 3` the cube). -/
def cube (n : ℕ) : Set (E n) := {x | ∀ i, |x i| ≤ 1}

/-- Problem 50 of M. Lassak and S. J. Szarek, "Banach-Mazur distance and related methods of comparing
convex bodies", arXiv:2611.21947, in its first (strongest) form, read as an assertion: there is a
constant `C` such that for every `ε ≥ 0` and every centrally symmetric convex body `K` of `E^3`
(compact, convex, nonempty interior) with `d_BM(K, B) ≥ √3 - ε`, where `B` is the Euclidean unit ball,
`min {d_BM(K, B_1^3), d_BM(K, B_∞^3)} - 1 ≤ C ε`. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ K : Set (E 3),
    Convex ℝ K → IsCompact K → (interior K).Nonempty → CentrallySymmetric K →
      √3 - ε ≤ dBM K (Metric.closedBall (0 : E 3) 1) →
        min (dBM K (octahedron 3)) (dBM K (cube 3)) - 1 ≤ C * ε

/-- coordinates of `E^3` (auxiliary, for the proof) -/
abbrev V := Fin 3 → ℝ

/-- the standard inner product in coordinates -/
def ip (x y : V) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- the `ℓ_1` norm in coordinates -/
def n1 (x : V) : ℝ := |x 0| + |x 1| + |x 2|

/-- unit ball in coordinates -/
def Ball : Set V := {x | ip x x ≤ 1}
/-- octahedron in coordinates -/
def Oct : Set V := {x | n1 x ≤ 1}
/-- cube in coordinates -/
def Cub : Set V := {x | ∀ i, |x i| ≤ 1}

/-- origin-symmetric convex body -/
structure Body (K : Set V) : Prop where
  conv : Convex ℝ K
  comp : IsCompact K
  symm : ∀ x ∈ K, -x ∈ K
  int : (0 : V) ∈ interior K

/-- `l` is admissible for the linear Banach-Mazur distance -/
def Adm (K D : Set V) (l : ℝ) : Prop :=
  ∃ T : V ≃ₗ[ℝ] V, (∀ x ∈ D, ∃ y ∈ K, T y = x) ∧ ∀ y ∈ K, ∃ x ∈ D, T y = l • x

lemma ip_comm (x y : V) : ip x y = ip y x := by simp only [ip]; ring
lemma ip_add (x y z : V) : ip x (y + z) = ip x y + ip x z := by simp only [ip, Pi.add_apply]; ring
lemma add_ip (x y z : V) : ip (x + y) z = ip x z + ip y z := by simp only [ip, Pi.add_apply]; ring
lemma ip_smul (a : ℝ) (x y : V) : ip x (a • y) = a * ip x y := by
  simp only [ip, Pi.smul_apply, smul_eq_mul]; ring
lemma smul_ip (a : ℝ) (x y : V) : ip (a • x) y = a * ip x y := by
  simp only [ip, Pi.smul_apply, smul_eq_mul]; ring
lemma ip_neg (x y : V) : ip x (-y) = - ip x y := by simp only [ip, Pi.neg_apply]; ring
lemma neg_ip (x y : V) : ip (-x) y = - ip x y := by simp only [ip, Pi.neg_apply]; ring
lemma ip_self_nonneg (x : V) : 0 ≤ ip x x := by
  simp only [ip]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

lemma ip_self_eq_zero {x : V} (h : ip x x = 0) : x = 0 := by
  simp only [ip] at h
  have h0 : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  ext i; fin_cases i <;> simp [h0, h1, h2]

lemma ip_cs (x y : V) : ip x y ^ 2 ≤ ip x x * ip y y := by
  simp only [ip]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

lemma cont_ip : Continuous fun p : V × V => ip p.1 p.2 := by unfold ip; fun_prop

lemma Adm.trans {K D F : Set V} {a b : ℝ} (h : Adm K D a) (h' : Adm D F b) : Adm K F (a * b) := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨S, h3, h4⟩ := h'
  refine ⟨T.trans S, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h3 x hx
    obtain ⟨z, hz, rfl⟩ := h1 y hy
    exact ⟨z, hz, rfl⟩
  · obtain ⟨x, hx, e⟩ := h2 y hy
    obtain ⟨z, hz, e'⟩ := h4 x hx
    exact ⟨z, hz, by simp [e, e', smul_smul]⟩

lemma Adm.symm {K D : Set V} {a : ℝ} (ha : 0 < a) (h : Adm K D a) : Adm D K a := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T.symm.trans (LinearEquiv.smulOfNeZero ℝ V a ha.ne'), fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, e⟩ := h2 x hx
    refine ⟨y, hy, ?_⟩
    have : T.symm (a • y) = x := by rw [← e]; simp
    simpa using this
  · obtain ⟨x, hx, e⟩ := h1 y hy
    exact ⟨x, hx, by rw [← e]; simp⟩

/-- monotonicity: targets star-shaped -/
lemma Adm.mono {K D : Set V} {a b : ℝ} (hD : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • x ∈ D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (h : Adm K D a) : Adm K D b := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T, h1, fun y hy => ?_⟩
  obtain ⟨x, hx, e⟩ := h2 y hy
  refine ⟨(a / b) • x, hD x hx _ (by positivity) ((div_le_one hb).2 hab), ?_⟩
  rw [e, smul_smul]; congr 1; field_simp

lemma Ball_star : ∀ x ∈ Ball, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • x ∈ Ball := by
  intro x hx t h0 h1
  simp only [Ball, mem_ofPred_eq, ip_smul, smul_ip] at *
  have := ip_self_nonneg x
  have h2 : t * t ≤ 1 := by nlinarith
  nlinarith [mul_nonneg h0 h0]

lemma n1_smul (t : ℝ) (x : V) : n1 (t • x) = |t| * n1 x := by
  simp only [n1, Pi.smul_apply, smul_eq_mul, abs_mul]; ring

lemma n1_nonneg (x : V) : 0 ≤ n1 x := by unfold n1; positivity

lemma n1_add (x y : V) : n1 (x + y) ≤ n1 x + n1 y := by
  simp only [n1, Pi.add_apply]
  linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1), abs_add_le (x 2) (y 2)]

lemma Oct_star : ∀ x ∈ Oct, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • x ∈ Oct := by
  intro x hx t h0 h1
  simp only [Oct, mem_ofPred_eq, n1_smul, abs_of_nonneg h0] at *
  nlinarith [n1_nonneg x]

lemma Cub_star : ∀ x ∈ Cub, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • x ∈ Cub := by
  intro x hx t h0 h1 i
  have := hx i
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg (x i)]

lemma Body.star {K : Set V} (hK : Body K) : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • x ∈ K := by
  intro x hx t h0 h1
  have := hK.conv hx (interior_subset hK.int) h0 (by linarith : 0 ≤ 1 - t) (by ring)
  simpa using this

lemma Body.image {K : Set V} (hK : Body K) (T : V ≃ₗ[ℝ] V) : Body (T '' K) where
  conv := hK.conv.linear_image T.toLinearMap
  comp := hK.comp.image (T.toLinearMap.continuous_of_finiteDimensional)
  symm := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hK.symm x hx, by simp⟩
  int := by
    let e : V ≃L[ℝ] V := T.toContinuousLinearEquiv
    have : T '' K = e.toHomeomorph '' K := rfl
    rw [this, ← e.toHomeomorph.image_interior]
    exact ⟨0, hK.int, by simp [e]⟩

lemma adm_image {K D : Set V} (T : V ≃ₗ[ℝ] V) {l : ℝ} (h : Adm (T '' K) D l) : Adm K D l := by
  obtain ⟨S, h1, h2⟩ := h
  refine ⟨T.trans S, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h1 x hx
    exact ⟨z, hz, e⟩
  · exact h2 _ ⟨y, hy, rfl⟩

lemma adm_image' {K D : Set V} (T : V ≃ₗ[ℝ] V) {l : ℝ} (h : Adm K D l) : Adm (T '' K) D l := by
  apply adm_image T.symm
  have : T.symm '' (T '' K) = K := by ext x; simp
  rwa [this]

lemma pd_factor (H : Matrix (Fin 3) (Fin 3) ℝ) (hs : H.PosDef) :
    ∃ S : V ≃ₗ[ℝ] V, ∀ x, ip (S x) (S x) = ip x (H.mulVec x) := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 3) (Fin 3) ℝ, H = B.conjTranspose * B := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hs.posSemidef.nonneg
    exact ⟨B, hB⟩
  have hdet : IsUnit (LinearMap.det (Matrix.toLin' B)) := by
    rw [LinearMap.det_toLin']
    have := hs.det_pos
    rw [hB, Matrix.det_mul] at this
    exact isUnit_iff_ne_zero.2 (fun h => by simp [h] at this)
  refine ⟨LinearEquiv.ofIsUnitDet (f := Matrix.toLin' B) (v := Pi.basisFun ℝ (Fin 3)) (v' := Pi.basisFun ℝ (Fin 3)) (by simpa using hdet), fun x => ?_⟩
  have e : ∀ a b : V, ip a b = a ⬝ᵥ b := by intro a b; simp [ip, dotProduct, Fin.sum_univ_three]
  rw [e, e, hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose]
  rfl

lemma adm_of_quad {K : Set V} (H : Matrix (Fin 3) (Fin 3) ℝ) (hs : H.PosDef) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (h1 : ∀ x, ip x (H.mulVec x) ≤ a → x ∈ K) (h2 : ∀ x ∈ K, ip x (H.mulVec x) ≤ b) :
    Adm K Ball (√(b / a)) := by
  obtain ⟨S, hS⟩ := pd_factor H hs
  have hra : 0 < √a := Real.sqrt_pos.2 ha
  have hrb : 0 < √b := Real.sqrt_pos.2 hb
  have ea := Real.mul_self_sqrt ha.le
  have eb := Real.mul_self_sqrt hb.le
  refine ⟨S.trans (LinearEquiv.smulOfNeZero ℝ V (√a)⁻¹ (by positivity)), fun x hx => ?_, fun y hy => ?_⟩
  · refine ⟨S.symm (√a • x), h1 _ ?_, by simp [smul_smul, hra.ne']⟩
    rw [← hS]
    simp only [LinearEquiv.apply_symm_apply, ip_smul, smul_ip, ← mul_assoc, ea]
    simp only [Ball, mem_ofPred_eq] at hx
    nlinarith
  · refine ⟨(√b)⁻¹ • S y, ?_, ?_⟩
    · have := h2 y hy
      rw [← hS] at this
      simp only [Ball, mem_ofPred_eq, ip_smul, smul_ip, ← mul_assoc, ← mul_inv, eb]
      rw [inv_mul_le_iff₀ hb]; simpa using this
    · rw [Real.sqrt_div hb.le]
      simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, smul_smul]
      congr 1; field_simp

/-- perturbation lemma -/
lemma perturb {X : Type*} [TopologicalSpace X] {Z : Set X} (hZ : IsCompact Z) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h0 : ∀ x ∈ Z, 0 ≤ f x) (h1 : ∀ x ∈ Z, f x = 0 → 0 < g x) :
    ∃ t0 > 0, ∀ t, 0 < t → t ≤ t0 → ∀ x ∈ Z, 0 < f x + t * g x := by
  have hW : IsCompact (Z ∩ {x | g x ≤ 0}) := hZ.inter_right (isClosed_le hg continuous_const)
  rcases (Z ∩ {x | g x ≤ 0}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun t ht _ x hx => ?_⟩
    have : 0 < g x := by
      by_contra h
      have : x ∈ Z ∩ {x | g x ≤ 0} := ⟨hx, not_lt.1 h⟩
      simp [he] at this
    have := h0 x hx; positivity
  · obtain ⟨a, ha, hamin⟩ := hW.exists_isMinOn hne hf.continuousOn
    obtain ⟨b, hb, hbmin⟩ := hW.exists_isMinOn hne hg.continuousOn
    have hfa : 0 < f a := lt_of_le_of_ne (h0 a ha.1) (fun h => by
      have := h1 a ha.1 h.symm; have := ha.2; simp only [mem_ofPred_eq] at this; linarith)
    have hgb : g b ≤ 0 := hb.2
    refine ⟨f a / (1 - g b), by apply div_pos hfa; linarith, fun t ht htt x hx => ?_⟩
    rw [le_div_iff₀ (by linarith)] at htt
    rcases le_or_gt (g x) 0 with h | h
    · have e1 : f a ≤ f x := hamin ⟨hx, h⟩
      have e2 : g b ≤ g x := hbmin ⟨hx, h⟩
      nlinarith
    · have := h0 x hx; positivity

lemma compact_convexHull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s : Set F} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  set d := Module.finrank ℝ F + 1
  have key : convexHull ℝ s = (fun p : (Fin d → ℝ) × (Fin d → F) => ∑ i, p.1 i • p.2 i) ''
      (stdSimplex ℝ (Fin d) ×ˢ Set.pi univ fun _ => s) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ι, hι, z, w, hz, haff, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hc : Fintype.card ι ≤ d := by
        have := haff.card_le_finrank_succ
        exact this.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      have hne : Nonempty ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        simp at hw1
      obtain ⟨i0⟩ := hne
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin d) (by simpa using hc)
      have hz' : ∀ i, z i ∈ s := fun i => hz ⟨i, rfl⟩
      refine ⟨⟨Function.extend e w 0, Function.extend e z (fun _ => z i0)⟩, ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
      · by_cases h : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := h
          simp only [e.injective.extend_apply]; exact (hw i).le
        · simp only [Function.extend_apply' _ _ _ h]; exact le_rfl
      · rw [← hw1]
        symm
        apply Fintype.sum_of_injective e e.injective
        · intro j hj; exact Function.extend_apply' _ _ _ (by simpa using hj)
        · intro i; simp only [e.injective.extend_apply]
      · by_cases h : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := h
          simp only [e.injective.extend_apply]; exact hz' i
        · simp only [Function.extend_apply' _ _ _ h]; exact hz' i0
      · rw [← hx]
        symm
        apply Fintype.sum_of_injective e e.injective
        · intro j hj
          simp only [Function.extend_apply' w _ j (by simpa using hj)]; simp
        · intro i; simp only [e.injective.extend_apply]
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i (mem_univ i)) rfl
  rw [key]
  apply ((isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi fun _ => hs)).image
  fun_prop
