import Mathlib

namespace Swarm

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)


/-! ### Norms on `E` and the optimal position -/

/-- `g` is a norm on `E` (as a bare function). -/
structure Nrm (g : E → ℝ) : Prop where
  cont : Continuous g
  add : ∀ x y, g (x + y) ≤ g x + g y
  smul : ∀ (t : ℝ) x, g (t • x) = |t| * g x
  pos : ∀ x, x ≠ 0 → 0 < g x

lemma Nrm.zero {g : E → ℝ} (h : Nrm g) : g 0 = 0 := by
  have := h.smul 0 0; simpa using this

lemma Nrm.nonneg {g : E → ℝ} (h : Nrm g) (x : E) : 0 ≤ g x := by
  by_cases hx : x = 0
  · rw [hx, h.zero]
  · exact (h.pos x hx).le

lemma Nrm.neg {g : E → ℝ} (h : Nrm g) (x : E) : g (-x) = g x := by
  have := h.smul (-1) x; simpa using this

lemma sphere_ne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one

lemma exists_opt {g : E → ℝ} (hg : Nrm g) : ∃ (T : E →L[ℝ] E) (d : ℝ),
    (∀ x, g x ≤ ‖T x‖ ∧ ‖T x‖ ≤ d * g x) ∧
    ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r := by
  sorry

lemma inner3 (u v : E) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma main_norm {g : E → ℝ} (hg : Nrm g) {d : ℝ} (hd : 0 < d) (h : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x)
    (hopt : ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r) :
    d ^ 2 ≤ 3 ∧ ∀ κ, 0 < κ → κ ≤ 1/10000 → 3 ≤ d ^ 2 * (1 + 3 * κ) →
      (∃ z : Fin 3 → E, (∀ i x, |⟪z i, x⟫| ≤ g x) ∧ ∀ t : Fin 3 → ℝ, ∃ q, g q ≤ 1 ∧
        (1 - 100 * κ) * ∑ i, |t i| ≤ |∑ i, t i * ⟪z i, q⟫|) ∨
      (∃ y : Fin 3 → E, (∀ i, g (y i) ≤ 1) ∧ ∀ t : Fin 3 → ℝ,
        (1 - 100 * κ) * ∑ i, |t i| ≤ g (∑ i, t i • y i)) := by
  sorry


/-! ### Convex bodies and the Banach-Mazur distance -/

/-- `K ∈ M³`: a convex body (compact, convex, nonempty interior) of three-space which is
centrally symmetric about some point `c`. -/
def IsSymBody (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ ∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K

/-- The Banach-Mazur distance (Definition 1 of the source): the infimum of the ratios `l > 0` such
that `D ⊆ a(C) ⊆ h(D)` for an affine transformation `a` and a homothety `h` with ratio `l` (and any
centre `z`). -/
noncomputable def bmDist (C D : Set E) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ ∃ (a : E ≃ᵃ[ℝ] E) (z : E),
    D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety z l '' D}

/-- The Euclidean unit ball `B`. -/
def ball : Set E := {x | ‖x‖ ≤ 1}

/-- The cube, the unit ball of the maximum norm. -/
def cube : Set E := {x | ∀ i, |x i| ≤ 1}

/-- The octahedron (cross-polytope), the unit ball of the `ℓ₁` norm. -/
def octahedron : Set E := {x | ∑ i, |x i| ≤ 1}

lemma bmDist_le {K D : Set E} (S : E ≃ₗ[ℝ] E) (c : E) {l : ℝ} (hl : 0 < l)
    (h1 : ∀ d ∈ D, ∃ x, x + c ∈ K ∧ S x = d) (h2 : ∀ x, x + c ∈ K → ∃ d ∈ D, S x = l • d) :
    bmDist K D ≤ l := by
  apply csInf_le ⟨0, by rintro x ⟨hx, _⟩; exact hx.le⟩
  refine ⟨hl, (AffineEquiv.constVAdd ℝ E (-c)).trans S.toAffineEquiv, 0, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, h⟩ := h1 d hd
    refine ⟨x + c, hx, ?_⟩
    rw [← h]; simp
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hd, h⟩ := h2 (x - c) (by simpa using hx)
    refine ⟨d, hd, ?_⟩
    simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    rw [← h]; simp [sub_eq_neg_add]

/-- A point outside a closed convex set containing `0` is separated from it. -/
lemma sep {K : Set E} (hc : Convex ℝ K) (hcl : IsClosed K) (h0 : (0:E) ∈ K) {x : E}
    (hx : x ∉ K) : ∃ u : E, (∀ k ∈ K, ⟪k, u⟫ ≤ 1) ∧ 1 < ⟪x, u⟫ := by
  obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_closed_point hc hcl hx
  have hc0 : 0 < c := by simpa using h1 0 h0
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hv : ∀ y, ⟪y, v⟫ = f y := fun y => by
    rw [real_inner_comm]; simp [v]
  refine ⟨c⁻¹ • v, fun k hk => ?_, ?_⟩
  · rw [inner_smul_right, hv, inv_mul_le_iff₀ hc0]; linarith [h1 k hk]
  · rw [inner_smul_right, hv, lt_inv_mul_iff₀ hc0]; linarith

lemma cube_case {K : Set E} (c : E) {g : E → ℝ} (hg : Nrm g) (hK : ∀ x, x + c ∈ K ↔ g x ≤ 1)
    (hcomp : IsCompact {x | g x ≤ 1}) (L : E →ₗ[ℝ] E) {η : ℝ} (hη : 0 < η)
    (h1 : ∀ x i, |L x i| ≤ g x)
    (h2 : ∀ t : Fin 3 → ℝ, ∃ q, g q ≤ 1 ∧ η * ∑ i, |t i| ≤ |∑ i, t i * L q i|) :
    bmDist K cube ≤ 1 / η := by
  have hconv : Convex ℝ {x | g x ≤ 1} := by
    intro x hx y hy a b ha hb hab
    have h1 := hg.add (a • x) (b • y)
    rw [hg.smul, hg.smul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    have h2 := mul_le_mul_of_nonneg_left (show g x ≤ 1 from hx) ha
    have h3 := mul_le_mul_of_nonneg_left (show g y ≤ 1 from hy) hb
    show g _ ≤ 1
    linarith
  have key : ∀ x ∈ cube, ∃ p, g p ≤ 1 ∧ L p = η • x := by
    intro x hx
    by_contra hcon
    have hLc : Continuous L := L.continuous_of_finiteDimensional
    obtain ⟨u, hu, hu1⟩ := sep (K := L '' {x | g x ≤ 1}) (hconv.linear_image L)
      (hcomp.image hLc).isClosed ⟨0, by simp [hg.zero], by simp⟩ (x := η • x)
      (by rintro ⟨p, hp, hp2⟩; exact hcon ⟨p, hp, hp2⟩)
    obtain ⟨q, hq, hq2⟩ := h2 u
    have e : ∑ i, u i * L q i = ⟪L q, u⟫ := by rw [inner3, Fin.sum_univ_three]; ring
    have a1 := hu (L q) ⟨q, hq, rfl⟩
    have a2 := hu (L (-q)) ⟨-q, by simpa [hg.neg] using hq, rfl⟩
    rw [map_neg, inner_neg_left] at a2
    have a3 : |∑ i, u i * L q i| ≤ 1 := by rw [e, abs_le]; constructor <;> linarith
    have a4 : ⟪x, u⟫ ≤ ∑ i, |u i| := by
      rw [inner3, Fin.sum_univ_three]
      have t : ∀ i, x i * u i ≤ |u i| := fun i => by
        calc x i * u i ≤ |x i * u i| := le_abs_self _
          _ = |x i| * |u i| := abs_mul _ _
          _ ≤ 1 * |u i| := mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
          _ = _ := one_mul _
      linarith [t 0, t 1, t 2]
    rw [inner_smul_left] at hu1
    simp only [conj_trivial] at hu1
    linarith [mul_le_mul_of_nonneg_left a4 hη.le]
  have hsurj : Function.Surjective (η⁻¹ • L) := by
    intro v
    set s := 1 + ∑ i, |v i| with hs
    have hs0 : 0 < s := by have : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
                           linarith
    obtain ⟨p, -, hp⟩ := key (s⁻¹ • v) fun i => by
      have : |v i| ≤ ∑ i, |v i| := Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs0]
      rw [inv_mul_le_iff₀ hs0]; linarith
    refine ⟨s • p, ?_⟩
    rw [LinearMap.smul_apply, map_smul, hp, smul_comm s η, inv_smul_smul₀ hη.ne', smul_inv_smul₀ hs0.ne']
  have hinj := LinearMap.injective_iff_surjective.2 hsurj
  let S := LinearEquiv.ofBijective (η⁻¹ • L) ⟨hinj, hsurj⟩
  have hS : ∀ x, S x = η⁻¹ • L x := fun x => rfl
  refine bmDist_le S c (by positivity) ?_ ?_
  · intro x hx
    obtain ⟨p, hp, hp2⟩ := key x hx
    refine ⟨p, (hK p).2 hp, ?_⟩
    rw [hS, hp2, inv_smul_smul₀ hη.ne']
  · intro x hx
    refine ⟨L x, fun i => (h1 x i).trans ((hK x).1 hx), ?_⟩
    rw [hS, one_div]

lemma oct_case {K : Set E} (c : E) {g : E → ℝ} (hg : Nrm g) (hK : ∀ x, x + c ∈ K ↔ g x ≤ 1)
    (y : Fin 3 → E) {η : ℝ} (hη : 0 < η) (h1 : ∀ i, g (y i) ≤ 1)
    (h2 : ∀ t : Fin 3 → ℝ, η * ∑ i, |t i| ≤ g (∑ i, t i • y i)) :
    bmDist K octahedron ≤ 1 / η := by
  let M : E →ₗ[ℝ] E :=
    { toFun := fun x => ∑ i, x i • y i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hM : ∀ x, M x = ∑ i, x i • y i := fun x => rfl
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := h2 x
    rw [← hM, hx, hg.zero] at this
    have h0 : ∑ i, |x i| ≤ 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos hη h]
    ext i
    have : |x i| ≤ ∑ i, |x i| := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    exact abs_nonpos_iff.1 (this.trans h0)
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  let S := LinearEquiv.ofBijective M ⟨hinj, hsurj⟩
  have hS : ∀ x, S x = M x := fun x => rfl
  refine bmDist_le S.symm c (by positivity) ?_ ?_
  · intro x hx
    refine ⟨S x, (hK _).2 ?_, by simp⟩
    rw [hS, hM, Fin.sum_univ_three]
    have a1 := hg.add (x 0 • y 0 + x 1 • y 1) (x 2 • y 2)
    have a2 := hg.add (x 0 • y 0) (x 1 • y 1)
    simp only [hg.smul] at a1 a2
    have b : ∀ i, |x i| * g (y i) ≤ |x i| := fun i => mul_le_of_le_one_right (abs_nonneg _) (h1 i)
    have hx' : ∑ i, |x i| ≤ 1 := hx
    rw [Fin.sum_univ_three] at hx'
    linarith [b 0, b 1, b 2]
  · intro x hx
    refine ⟨η • S.symm x, ?_, ?_⟩
    · have := h2 (S.symm x)
      rw [← hM, ← hS, LinearEquiv.apply_symm_apply] at this
      show ∑ i, |(η • S.symm x) i| ≤ 1
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hη, ← Finset.mul_sum]
      exact this.trans ((hK x).1 hx)
    · rw [one_div, inv_smul_smul₀ hη.ne']

/-- The gauge of the centred body is a norm. -/
lemma exists_nrm {K : Set E} (h : IsSymBody K) : ∃ (c : E) (g : E → ℝ), Nrm g ∧
    (∀ x, x + c ∈ K ↔ g x ≤ 1) ∧ IsCompact {x | g x ≤ 1} := by
  obtain ⟨hK, hc, hi, c, hs⟩ := h
  set K0 : Set E := (fun x => x + c) ⁻¹' K with hK0
  have hK0i : K0 = (fun x => x + (-c)) '' K := by
    ext x; constructor
    · intro hx; exact ⟨x + c, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa [hK0] using hy
  have c0 : IsCompact K0 := by rw [hK0i]; exact hK.image (by fun_prop)
  have v0 : Convex ℝ K0 := by
    intro x hx y hy a b ha hb hab
    have := hc hx hy ha hb hab
    show a • x + b • y + c ∈ K
    have e : a • (x + c) + b • (y + c) = a • x + b • y + c := by
      have : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
      rw [smul_add, smul_add, add_add_add_comm, this]
    rw [← e]; exact this
  have s0 : ∀ x ∈ K0, -x ∈ K0 := by
    intro x hx
    have := hs _ hx
    show -x + c ∈ K
    have e : (2 : ℝ) • c - (x + c) = -x + c := by rw [two_smul]; abel
    rw [← e]; exact this
  have n0 : K0 ∈ nhds (0 : E) := by
    have hopen : IsOpen ((fun x => x + c) ⁻¹' interior K) := isOpen_interior.preimage (by fun_prop)
    have hsub : (fun x => x + c) ⁻¹' interior K ⊆ interior K0 :=
      interior_maximal (Set.preimage_mono interior_subset) hopen
    obtain ⟨p, hp⟩ := hi
    have hp' : p - c ∈ interior K0 := hsub (by simpa using hp)
    have := v0.combo_interior_self_mem_interior hp' (s0 _ (interior_subset hp')) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [smul_neg, add_neg_cancel] at this
    exact mem_interior_iff_mem_nhds.1 this
  have ab0 : Absorbent ℝ K0 := absorbent_nhds_zero n0
  have le1 : ∀ x, x ∈ K0 ↔ gauge K0 x ≤ 1 := fun x => by
    rw [gauge_le_one_iff_mem_closure v0 n0, c0.isClosed.closure_eq]
  refine ⟨c, gauge K0, ⟨continuous_gauge v0 n0, gauge_add_le v0 ab0, fun t x => ?_, fun x hx => ?_⟩,
    fun x => le1 x, ?_⟩
  · rcases le_total 0 t with ht | ht
    · rw [gauge_smul_of_nonneg ht, abs_of_nonneg ht, smul_eq_mul]
    · have : t • x = -((-t) • x) := by simp
      rw [this, gauge_neg s0, gauge_smul_of_nonneg (by linarith), abs_of_nonpos ht, smul_eq_mul]
  · exact (gauge_pos ab0 ((NormedSpace.isVonNBounded_iff ℝ).2 c0.isBounded)).2 hx
  · have : {x | gauge K0 x ≤ 1} = K0 := by ext x; exact (le1 x).symm
    rw [this]; exact c0

/-- **Problem 50 (second form)** of "Banach-Mazur distance and related methods of comparing convex
bodies", arXiv:2611.21947, in the stronger, linear form: there are universal constants `M` and
`ε₀ > 0` such that for `0 < ε ≤ ε₀` every centrally symmetric convex body `K` in three-space with
`d(K, B) ≥ √3 - ε` satisfies `min (d(K, octahedron)) (d(K, cube)) - 1 ≤ M ε`. -/
def Statement : Prop :=
  ∃ M ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : Set E, IsSymBody K →
    √3 - ε ≤ bmDist K ball → min (bmDist K octahedron) (bmDist K cube) - 1 ≤ M * ε

theorem solution : Statement := by
  refine ⟨200, 1/10000, by norm_num, fun ε hε hε1 K hKb hdist => ?_⟩
  obtain ⟨c, g, hg, hK, hcomp⟩ := exists_nrm hKb
  obtain ⟨T, d, hT, hopt⟩ := exists_opt hg
  have hinj : Function.Injective (T : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have h1 := (hT x).1
    have h2 := hg.pos x hx0
    have h3 : T x = 0 := hx
    rw [h3, norm_zero] at h1
    linarith
  let S := LinearEquiv.ofBijective (T : E →ₗ[ℝ] E) ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hS : ∀ x, S x = T x := fun x => rfl
  have hST : ∀ x, T (S.symm x) = x := fun x => by rw [← hS, LinearEquiv.apply_symm_apply]
  have hd : 0 < d := by
    have hx : (EuclideanSpace.single 0 1 : E) ≠ 0 := by simp
    have h1 := hg.pos _ hx
    have h2 := (hT (EuclideanSpace.single 0 1)).1.trans (hT (EuclideanSpace.single 0 1)).2
    nlinarith
  have hdK : bmDist K ball ≤ d := by
    refine bmDist_le S c hd ?_ ?_
    · intro x hx
      refine ⟨S.symm x, (hK _).2 ((hT _).1.trans ?_), by simp⟩
      rw [hST]; exact hx
    · intro x hx
      refine ⟨d⁻¹ • S x, ?_, by rw [smul_inv_smul₀ hd.ne']⟩
      show ‖d⁻¹ • S x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hd, hS]
      exact (hT x).2.trans (mul_le_mul_of_nonneg_left ((hK x).1 hx) hd.le)
  have hg' : Nrm fun x => g (S.symm x) :=
    ⟨hg.cont.comp (LinearMap.continuous_of_finiteDimensional (S.symm : E →ₗ[ℝ] E)),
      fun x y => by simpa using hg.add (S.symm x) (S.symm y),
      fun t x => by simpa using hg.smul t (S.symm x),
      fun x hx => hg.pos _ (by simpa using hx)⟩
  obtain ⟨-, hmain⟩ := main_norm hg' hd
    (fun x => by simpa only [hST] using hT (S.symm x))
    (fun T' r h => hopt (T'.comp T) r fun x => by
      have := h (S x)
      simpa only [LinearEquiv.symm_apply_apply] using this)
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg _
  have hs2 : √3 ≤ 2 := by nlinarith
  have hs1 : 1 ≤ √3 := by nlinarith
  have hd3 : 3 ≤ d ^ 2 * (1 + 3 * ε) := by
    have h1 : (√3 - ε) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by linarith) (hdist.trans hdK) 2
    have h2 : 3 ≤ (√3 - ε) ^ 2 * (1 + 3 * ε) := by
      have : (√3 - ε) ^ 2 * (1 + 3 * ε) = 3 + ε * (9 - 2 * √3 + ε - 6 * √3 * ε + 3 * ε ^ 2) := by
        linear_combination (1 + 3 * ε) * hs3
      rw [this]
      have : 0 ≤ 9 - 2 * √3 + ε - 6 * √3 * ε + 3 * ε ^ 2 := by nlinarith
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hη : (0:ℝ) < 1 - 100 * ε := by linarith
  have fin : 1 / (1 - 100 * ε) ≤ 1 + 200 * ε := by
    rw [div_le_iff₀ hη]; nlinarith
  rcases hmain ε hε hε1 hd3 with ⟨z, hz, hz2⟩ | ⟨y, hy, hy2⟩
  · let L : E →ₗ[ℝ] E :=
      { toFun := fun x => !₂[⟪z 0, T x⟫, ⟪z 1, T x⟫, ⟪z 2, T x⟫]
        map_add' := fun a b => by ext i; fin_cases i <;> simp [inner_add_right]
        map_smul' := fun r a => by ext i; fin_cases i <;> simp [inner_smul_right] }
    have hL : ∀ x i, L x i = ⟪z i, T x⟫ := fun x i => by fin_cases i <;> simp [L]
    have := cube_case c hg hK hcomp L hη
      (fun x i => by
        have := hz i (S x)
        simpa only [hL, LinearEquiv.symm_apply_apply] using this)
      (fun t => by
        obtain ⟨q, hq, hq2⟩ := hz2 t
        exact ⟨S.symm q, hq, by simpa only [hL, hST] using hq2⟩)
    linarith [min_le_right (bmDist K octahedron) (bmDist K cube)]
  · have := oct_case c hg hK (fun i => S.symm (y i)) hη hy (fun t => by
      have := hy2 t
      simpa only [map_sum, map_smul] using this)
    linarith [min_le_left (bmDist K octahedron) (bmDist K cube)]

end Swarm
