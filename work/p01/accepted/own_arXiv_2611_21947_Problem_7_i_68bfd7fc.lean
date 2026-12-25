import Mathlib

namespace Swarm

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Filter Topology Set Metric
open scoped RealInnerProductSpace ENNReal

/-- `n`-dimensional Euclidean space `R^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A centrally symmetric convex body in `R^n`: a compact convex set with non-empty interior which
is mapped to itself by the reflection in some point `c`. -/
structure IsSymBody {n : ℕ} (K : Set (Euc n)) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  interior_nonempty : (interior K).Nonempty
  symmetric : ∃ c : Euc n, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K

/-- The Banach-Mazur distance of the paper: the infimum of the `λ ≥ 1` such that
`D ⊆ a(C) ⊆ h(D)` for an affine bijection `a` of `R^n` and a homothety `h` of ratio `λ`
(with an arbitrary centre `p`). It is valued in `[0, ∞]`. -/
noncomputable def dBM {n : ℕ} (C D : Set (Euc n)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ l : ℝ, r = ENNReal.ofReal l ∧ 1 ≤ l ∧
    ∃ (a : Euc n ≃ᵃ[ℝ] Euc n) (p : Euc n),
      D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety p l '' D}

/-- The radius of the class `M^n` of centrally symmetric convex bodies in `R^n`: the infimum over
the possible centres `K` of the supremum over `L` of the Banach-Mazur distance of `K` and `L`.
(By compactness of `M^n` up to affine equivalence these are a minimum and a maximum; the bound
proved below is uniform in `L`, so the statement does not depend on this.) -/
noncomputable def radius (n : ℕ) : ℝ≥0∞ :=
  ⨅ K : {K : Set (Euc n) // IsSymBody K}, ⨆ L : {L : Set (Euc n) // IsSymBody L}, dBM K.1 L.1

/-- arXiv:2611.21947, Problem 7 (i), in the affirmative form: for every `n ≥ 3` the radius of the
class of centrally symmetric convex bodies in `R^n` is strictly smaller than `√n`. -/
def Statement : Prop := ∀ n : ℕ, 3 ≤ n → radius n < ENNReal.ofReal (Real.sqrt n)

/-! ### Convex hulls of compact sets -/

theorem isCompact_hull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set V} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  set d := Module.finrank ℝ V + 1
  have hc : IsCompact ((fun p : (Fin d → ℝ) × (Fin d → V) => ∑ i, p.1 i • p.2 i) ''
      (stdSimplex ℝ (Fin d) ×ˢ Set.pi univ (fun _ => K))) := by
    refine ((isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi fun _ => hK)).image ?_
    fun_prop
  convert hc using 1
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin d) := by
      simpa using hai.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _))
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨(Function.extend e w 0, Function.extend e z (fun _ => x0)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro k
      by_cases h : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := h
        simpa [e.injective.extend_apply] using (hw i).le
      · simp [Function.extend_apply' _ _ _ h]
    · rw [← hw1]
      symm
      apply Fintype.sum_of_injective e e.injective
      · intro k hk
        simp [Function.extend_apply' _ _ _ (by simpa using hk)]
      · intro i; simp [e.injective.extend_apply]
    · intro k _
      by_cases h : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := h
        simpa [e.injective.extend_apply] using hz ⟨i, rfl⟩
      · simpa [Function.extend_apply' _ _ _ h] using hx0
    · rw [← hx]
      symm
      apply Fintype.sum_of_injective e e.injective
      · intro k hk
        simp [Function.extend_apply' _ _ _ (by simpa using hk)]
      · intro i; simp [e.injective.extend_apply]
  · rintro _ ⟨⟨w, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ K).sum_mem (fun i _ => h0 i) h1
      (fun i _ => subset_convexHull ℝ K (hz i (mem_univ i)))

/-! ### Ultralimits of sequences of bounded sets -/

section Lim
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The limit set of a sequence of sets along the hyperfilter. -/
def LimS (A : ℕ → Set F) : Set F :=
  {x | ∀ V ∈ 𝓝 x, ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), (A j ∩ V).Nonempty}

theorem isClosed_LimS (A : ℕ → Set F) : IsClosed (LimS A) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [LimS, mem_compl_iff, mem_ofPred_eq, not_forall] at hx
  obtain ⟨V, hV, h⟩ := hx
  obtain ⟨U, hUV, hU, hxU⟩ := _root_.mem_nhds_iff.1 hV
  filter_upwards [hU.mem_nhds hxU] with y hy hyL
  exact h ((hyL U (hU.mem_nhds hy)).mono fun j hj => hj.mono (inter_subset_inter_right _ hUV))

theorem exists_lim_seq {R : ℝ} {y : ℕ → F}
    (hy : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), y j ∈ closedBall (0 : F) R) :
    ∃ x ∈ closedBall (0 : F) R, Tendsto y (hyperfilter ℕ) (𝓝 x) := by
  have hc : IsCompact (closedBall (0 : F) R) := by
    have := FiniteDimensional.proper ℝ F
    exact isCompact_closedBall _ _
  obtain ⟨x, hx, h⟩ := hc.ultrafilter_le_nhds' ((hyperfilter ℕ).map y) hy
  exact ⟨x, hx, h⟩

theorem mem_LimS {A : ℕ → Set F} {y : ℕ → F} {x : F}
    (hy : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), y j ∈ A j)
    (h : Tendsto y (hyperfilter ℕ) (𝓝 x)) : x ∈ LimS A := by
  intro V hV
  filter_upwards [hy, h hV] with j h1 h2 using ⟨y j, h1, h2⟩

theorem LimS_subset {A : ℕ → Set F} {C : Set F} (hC : IsClosed C) (h : ∀ j, A j ⊆ C) :
    LimS A ⊆ C := by
  intro x hx
  by_contra hxC
  obtain ⟨j, y, hy, hy'⟩ := (hx Cᶜ (hC.isOpen_compl.mem_nhds hxC)).exists
  exact hy' (h j hy)

theorem eventually_subset {A : ℕ → Set F} {R : ℝ} (hA : ∀ j, A j ⊆ closedBall 0 R)
    {U : Set F} (hU : IsOpen U) (h : LimS A ⊆ U) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), A j ⊆ U := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have : ∀ j, ∃ y, ¬ A j ⊆ U → (y ∈ A j ∧ y ∉ U) := by
    intro j
    by_cases hj : A j ⊆ U
    · exact ⟨0, fun h => absurd hj h⟩
    · obtain ⟨y, hy⟩ := not_subset.1 hj
      exact ⟨y, fun _ => hy⟩
  choose y hy using this
  have h1 : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), y j ∈ A j ∧ y j ∉ U :=
    hcon.mono fun j hj => hy j hj
  obtain ⟨x, -, hx⟩ := exists_lim_seq (h1.mono fun j hj => hA j hj.1)
  have hxU := h (mem_LimS (h1.mono fun j hj => hj.1) hx)
  obtain ⟨j, hj, hj'⟩ := ((hx.eventually (hU.mem_nhds hxU)).and h1).exists
  exact hj'.2 hj

end Lim

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem LimS_inner {A B : ℕ → Set E} {c : ℝ} (h : ∀ j, ∀ a ∈ A j, ∀ b ∈ B j, |⟪a, b⟫| ≤ c)
    {x u : E} (hx : x ∈ LimS A) (hu : u ∈ LimS B) : |⟪x, u⟫| ≤ c := by
  by_contra hcon
  push Not at hcon
  have ho : IsOpen {p : E × E | c < |⟪p.1, p.2⟫|} := isOpen_lt (by fun_prop) (by fun_prop)
  have := ho.mem_nhds (show (x, u) ∈ {p : E × E | c < |⟪p.1, p.2⟫|} from hcon)
  rw [nhds_prod_eq, mem_prod_iff] at this
  obtain ⟨V, hV, W, hW, hVW⟩ := this
  obtain ⟨j, ⟨a, ha, haV⟩, ⟨b, hb, hbW⟩⟩ := ((hx V hV).and (hu W hW)).exists
  have h1 : c < |⟪a, b⟫| := hVW (mk_mem_prod haV hbW)
  exact absurd (h j a ha b hb) (not_le.2 h1)

/-- Bipolar separation. -/
theorem exists_sep {M : Set E} (hc : Convex ℝ M) (hcl : IsClosed M) (h0 : (0 : E) ∈ M)
    (hs : ∀ x ∈ M, -x ∈ M) {v : E} (hv : v ∉ M) :
    ∃ u : E, (∀ m ∈ M, |⟪m, u⟫| ≤ 1) ∧ 1 < ⟪v, u⟫ := by
  obtain ⟨f, s, h1, h2⟩ := geometric_hahn_banach_closed_point hc hcl hv
  have hs0 : 0 < s := by simpa using h1 0 h0
  have key : ∀ x, ⟪x, s⁻¹ • (InnerProductSpace.toDual ℝ E).symm f⟫ = s⁻¹ * f x := by
    intro x
    rw [inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  refine ⟨s⁻¹ • (InnerProductSpace.toDual ℝ E).symm f, ?_, ?_⟩
  · intro m hm
    rw [key, abs_le]
    have a1 := h1 m hm
    have a2 := h1 _ (hs m hm)
    rw [map_neg] at a2
    have : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0.ne'
    have hi := inv_pos.2 hs0
    constructor <;> nlinarith
  · rw [key]
    have : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0.ne'
    have hi := inv_pos.2 hs0
    nlinarith

end Inner

/-! ### Rank-one operators and decompositions of the identity -/

section Dec
variable {n : ℕ}

/-- The operator `x ⊗ x`. -/
noncomputable def tens (x : Euc n) : Euc n →L[ℝ] Euc n := InnerProductSpace.rankOne ℝ x x

theorem tens_apply (x v : Euc n) : tens x v = ⟪x, v⟫ • x := by simp [tens]

theorem continuous_tens : Continuous (tens : Euc n → _) := by
  exact (InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id

/-- The standard orthonormal basis. -/
noncomputable def bas (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Euc n) := EuclideanSpace.basisFun _ ℝ

theorem sum_bas (A : Euc n →ₗ[ℝ] Euc n) (x y : Euc n) :
    ∑ k, ⟪x, bas n k⟫ * ⟪y, A (bas n k)⟫ = ⟪y, A x⟫ := by
  conv_rhs => rw [← (bas n).sum_repr x]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_right, (bas n).repr_apply_apply, real_inner_comm]

/-- A family of points of `X` with positive weights decomposing `(1/n) Id`. -/
def Dec (X : Set (Euc n)) {ι : Type} [Fintype ι] (z : ι → Euc n) (w : ι → ℝ) : Prop :=
  (∀ i, z i ∈ X) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∀ v, (n : ℝ) • ∑ i, (w i * ⟪z i, v⟫) • z i = v

theorem Dec.trace {X : Set (Euc n)} {ι : Type} [Fintype ι] {z : ι → Euc n} {w : ι → ℝ}
    (h : Dec X z w) (A : Euc n →ₗ[ℝ] Euc n) (hA : ∀ x ∈ X, ‖A x‖ = 1) :
    ∑ k, ⟪A (bas n k), A (bas n k)⟫ = n := by
  obtain ⟨h1, -, h3, h4⟩ := h
  have e : ∀ k, ⟪A (bas n k), A (bas n k)⟫ =
      ∑ i, (n * w i) * (⟪z i, bas n k⟫ * ⟪A (z i), A (bas n k)⟫) := by
    intro k
    conv_lhs => arg 2; rw [← h4 (bas n k)]
    rw [map_smul, map_sum, inner_smul_left, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left]
    simp
    ring
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_bas, real_inner_self_eq_norm_sq]
  simp_rw [fun i => hA (z i) (h1 i)]
  simp [← Finset.mul_sum, h3]

theorem Dec.eq_of_le {X : Set (Euc n)} {ι : Type} [Fintype ι] {z : ι → Euc n} {w : ι → ℝ}
    (h : Dec X z w) {u : Euc n} (hu : ‖u‖ = 1) (hle : ∀ x ∈ X, n * ⟪x, u⟫ ^ 2 ≤ 1) (i : ι) :
    n * ⟪z i, u⟫ ^ 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ∑ i, w i * (1 - n * ⟪z i, u⟫ ^ 2) = 0 := by
    have : ⟪(n : ℝ) • ∑ i, (w i * ⟪z i, u⟫) • z i, u⟫ = 1 := by
      rw [h4 u, real_inner_self_eq_norm_sq, hu]; norm_num
    rw [inner_smul_left, sum_inner] at this
    simp only [inner_smul_left, conj_trivial] at this
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one, h3]
    rw [← this, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (h2 i).le (sub_nonneg.2 (hle _ (h1 i))))).1 e i (Finset.mem_univ i)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (h2 i).ne'
  · linarith

theorem Dec.exists_basis {X : Set (Euc n)} {ι : Type} [Fintype ι] {z : ι → Euc n} {w : ι → ℝ}
    (h : Dec X z w) : ∃ p : Module.Basis (Fin n) ℝ (Euc n), ∀ j, ∃ i, p j = z i := by
  have hs : Submodule.span ℝ (range z) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← h.2.2.2 v]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨f, hf, hf1, hf2⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range z)
  have hn : Module.finrank ℝ (Submodule.span ℝ (range z)) = n := by rw [hs]; simp
  have hli : LinearIndependent ℝ (f ∘ Fin.cast hn.symm) :=
    hf2.comp _ (Fin.cast_injective _)
  have hsp : ⊤ ≤ Submodule.span ℝ (range (f ∘ Fin.cast hn.symm)) := by
    rw [(finCongr hn.symm).surjective.range_comp f |> (fun h => (h : range (f ∘ Fin.cast hn.symm) = range f)), hf1, hs]
  refine ⟨Module.Basis.mk hli hsp, fun j => ?_⟩
  obtain ⟨i, hi⟩ := hf (Fin.cast hn.symm j)
  exact ⟨i, by simp [hi]⟩

/-- A pair of sets of unit vectors as arising from the contact points of an extremal body. -/
structure Good (X T : Set (Euc n)) : Prop where
  nX : ∀ x ∈ X, ‖x‖ = 1
  nT : ∀ t ∈ T, ‖t‖ = 1
  le : ∀ x ∈ X, ∀ t ∈ T, n * ⟪x, t⟫ ^ 2 ≤ 1
  hull : ∃ G, G ∈ convexHull ℝ (tens '' X) ∧ G ∈ convexHull ℝ (tens '' T)

theorem hull_decomp {X : Set (Euc n)} {G : Euc n →L[ℝ] Euc n} (h : G ∈ convexHull ℝ (tens '' X)) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → Euc n) (w : ι → ℝ), (∀ i, z i ∈ X) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∀ v, G v = ∑ i, (w i * ⟪z i, v⟫) • z i := by
  obtain ⟨ι, hι, z, w, hz, -, hw, hw1, hG⟩ := eq_pos_convex_span_of_mem_convexHull h
  have : ∀ i, ∃ x ∈ X, tens x = z i := fun i => hz ⟨i, rfl⟩
  choose y hy hyz using this
  refine ⟨ι, hι, y, w, hy, hw, hw1, fun v => ?_⟩
  rw [← hG]
  simp [← hyz, tens_apply, smul_smul]

theorem Good.dec {X T : Set (Euc n)} (h : Good X T) (hn : 0 < n) :
    (∃ (ι : Type) (_ : Fintype ι) (z : ι → Euc n) (w : ι → ℝ), Dec X z w) ∧
    (∃ (ι : Type) (_ : Fintype ι) (z : ι → Euc n) (w : ι → ℝ), Dec T z w) := by
  obtain ⟨G, hX, hT⟩ := h.hull
  obtain ⟨ι, hι, x, c, hx, hc, hc1, hGx⟩ := hull_decomp hX
  obtain ⟨κ, hκ, t, d, ht, hd, hd1, hGt⟩ := hull_decomp hT
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have t1 : ∑ k, ⟪G (bas n k), bas n k⟫ = 1 := by
    have e : ∀ k, ⟪G (bas n k), bas n k⟫ =
        ∑ i, c i * (⟪x i, bas n k⟫ * ⟪x i, (LinearMap.id : Euc n →ₗ[ℝ] Euc n) (bas n k)⟫) := by
      intro k
      rw [hGx, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left]; simp; ring
    simp_rw [e]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_bas]
    simp [h.nX _ (hx _), hc1]
  have t2 : ∑ k, ⟪G (bas n k), G (bas n k)⟫ ≤ 1 / n := by
    have e : ∀ k, ⟪G (bas n k), G (bas n k)⟫ =
        ∑ i, c i * (⟪x i, bas n k⟫ * ⟪x i, (G : Euc n →ₗ[ℝ] Euc n) (bas n k)⟫) := by
      intro k
      conv_lhs => arg 2; rw [hGx]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left]; simp; ring
    simp_rw [e]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_bas]
    rw [show (1 / n : ℝ) = ∑ i, c i * (1 / n) by rw [← Finset.sum_mul, hc1, one_mul]]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hc i).le
    rw [ContinuousLinearMap.coe_coe, hGt, inner_sum,
      show (1 / n : ℝ) = ∑ i, d i * (1 / n) by rw [← Finset.sum_mul, hd1, one_mul]]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [inner_smul_right, mul_assoc, real_inner_comm (x i) (t j)]
    refine mul_le_mul_of_nonneg_left ?_ (hd j).le
    rw [le_div_iff₀ hn']
    have := h.le _ (hx i) _ (ht j)
    nlinarith
  have t3 : ∑ k, ‖G (bas n k) - (1 / n : ℝ) • bas n k‖ ^ 2 ≤ 0 := by
    have e : ∀ k, ‖G (bas n k) - (1 / n : ℝ) • bas n k‖ ^ 2 =
        ⟪G (bas n k), G (bas n k)⟫ - (2 / n) * ⟪G (bas n k), bas n k⟫ + (1 / n) ^ 2 := by
      intro k
      rw [@norm_sub_sq_real, inner_smul_right, norm_smul, (bas n).norm_eq_one,
        real_inner_self_eq_norm_sq, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, t1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) * (1 / n) ^ 2 = 1 / n := by field_simp
    rw [this]
    have : (2 / n : ℝ) = 2 * (1 / n) := by ring
    linarith
  have hG : ∀ v, (n : ℝ) • G v = v := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1
      (le_antisymm t3 (Finset.sum_nonneg fun k _ => by positivity))
    have : ((n : ℝ) • (G : Euc n →ₗ[ℝ] Euc n)) = LinearMap.id := by
      refine (bas n).toBasis.ext fun k => ?_
      have h1 := h0 k (Finset.mem_univ k)
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h1
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        LinearMap.id_apply]
      rw [h1, smul_smul, mul_one_div_cancel hn'.ne', one_smul]
    intro v
    exact LinearMap.congr_fun this v
  exact ⟨⟨ι, hι, x, c, hx, hc, hc1, fun v => by rw [← hGx, hG]⟩,
    ⟨κ, hκ, t, d, ht, hd, hd1, fun v => by rw [← hGt, hG]⟩⟩

/-- A good pair with chosen bases. -/
structure Cfg (X T : Set (Euc n)) (p q : Module.Basis (Fin n) ℝ (Euc n)) : Prop where
  nX : ∀ x ∈ X, ‖x‖ = 1
  nT : ∀ t ∈ T, ‖t‖ = 1
  le : ∀ x ∈ X, ∀ t ∈ T, n * ⟪x, t⟫ ^ 2 ≤ 1
  hp : ∀ i, p i ∈ X
  hq : ∀ i, q i ∈ T
  eX : ∀ x ∈ X, ∀ j, n * ⟪x, q j⟫ ^ 2 = 1
  eT : ∀ t ∈ T, ∀ i, n * ⟪p i, t⟫ ^ 2 = 1
  tX : ∀ A : Euc n →ₗ[ℝ] Euc n, (∀ x ∈ X, ‖A x‖ = 1) → ∑ k, ⟪A (bas n k), A (bas n k)⟫ = n
  tT : ∀ A : Euc n →ₗ[ℝ] Euc n, (∀ x ∈ T, ‖A x‖ = 1) → ∑ k, ⟪A (bas n k), A (bas n k)⟫ = n

theorem Good.cfg {X T : Set (Euc n)} (h : Good X T) (hn : 0 < n) : ∃ p q, Cfg X T p q := by
  obtain ⟨⟨ι, _, x, c, hx⟩, ⟨κ, _, t, d, ht⟩⟩ := h.dec hn
  obtain ⟨p, hp⟩ := hx.exists_basis
  obtain ⟨q, hq⟩ := ht.exists_basis
  refine ⟨p, q, h.nX, h.nT, h.le, ?_, ?_, ?_, ?_, hx.trace, ht.trace⟩
  · intro i; obtain ⟨j, hj⟩ := hp i; rw [hj]; exact hx.1 j
  · intro i; obtain ⟨j, hj⟩ := hq i; rw [hj]; exact ht.1 j
  · intro y hy j
    obtain ⟨i, hi⟩ := hq j
    rw [hi, real_inner_comm]
    exact ht.eq_of_le (h.nX y hy) (fun s hs => by rw [real_inner_comm]; exact h.le y hy s hs) i
  · intro y hy j
    obtain ⟨i, hi⟩ := hp j
    rw [hi]
    exact hx.eq_of_le (h.nT y hy) (fun s hs => h.le s hs y hy) i

/-- The combinatorial code of a configuration. -/
noncomputable def code (X T : Set (Euc n)) (p q : Module.Basis (Fin n) ℝ (Euc n)) :
    Set (Fin n → ℝ) × Set (Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  ((fun x j => ⟪x, q j⟫) '' X, (fun t i => ⟪p i, t⟫) '' T, fun i j => ⟪p i, q j⟫)

theorem Cfg.rigid {X T X' T' : Set (Euc n)} {p q p' q' : Module.Basis (Fin n) ℝ (Euc n)}
    (h : Cfg X T p q) (h' : Cfg X' T' p' q') (hc : code X T p q = code X' T' p' q') :
    ∃ R : Euc n ≃ₗᵢ[ℝ] Euc n, (∀ x ∈ X, R x ∈ X') ∧ (∀ t ∈ T, R t ∈ T') := by
  simp only [code, Prod.mk.injEq] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  set P := p.equiv p' (Equiv.refl _) with hP
  set S := q.equiv q' (Equiv.refl _) with hS
  have hPp : ∀ i, P (p i) = p' i := by simp [hP]
  have hSq : ∀ i, S (q i) = q' i := by simp [hS]
  have key : ∀ x t, ⟪P x, S t⟫ = ⟪x, t⟫ := by
    intro x t
    conv_lhs => rw [← p.sum_repr x, ← q.sum_repr t]
    conv_rhs => rw [← p.sum_repr x, ← q.sum_repr t]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hPp, hSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← congr_fun (congr_fun c3 _) _]
  have hPX : ∀ x ∈ X, P x ∈ X' := by
    intro x hx
    obtain ⟨x', hx', he⟩ : (fun j => ⟪x, q j⟫) ∈ (fun x j => ⟪x, q' j⟫) '' X' := by
      rw [← c1]; exact ⟨x, hx, rfl⟩
    have : P x = x' := by
      refine InnerProductSpace.ext_inner_right_basis q' fun j => ?_
      rw [← hSq, key, hSq]
      exact (congr_fun he j).symm
    rwa [this]
  have hST : ∀ x ∈ T, S x ∈ T' := by
    intro x hx
    obtain ⟨x', hx', he⟩ : (fun j => ⟪p j, x⟫) ∈ (fun x j => ⟪p' j, x⟫) '' T' := by
      rw [← c2]; exact ⟨x, hx, rfl⟩
    have : S x = x' := by
      refine InnerProductSpace.ext_inner_left_basis p' fun j => ?_
      rw [← hPp, key, hPp]
      exact (congr_fun he j).symm
    rwa [this]
  have e1 := h.tX P fun x hx => h'.nX _ (hPX x hx)
  have e2 := h.tT S fun x hx => h'.nT _ (hST x hx)
  have e3 : ∑ k, ‖P (bas n k) - S (bas n k)‖ ^ 2 = 0 := by
    have e : ∀ k, ‖P (bas n k) - S (bas n k)‖ ^ 2 =
        ⟪P (bas n k), P (bas n k)⟫ - 2 + ⟪S (bas n k), S (bas n k)⟫ := by
      intro k
      rw [@norm_sub_sq_real, key, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, (bas n).norm_eq_one]
      norm_num
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [LinearEquiv.coe_coe] at e1 e2
    rw [e1, e2]
    simp
    ring
  have hPS : ∀ v, P v = S v := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1 e3
    have : (P : Euc n →ₗ[ℝ] Euc n) = S := by
      refine (bas n).toBasis.ext fun k => ?_
      have h1 := h0 k (Finset.mem_univ k)
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h1
      simpa using h1
    intro v
    exact LinearMap.congr_fun this v
  refine ⟨⟨P, fun v => ?_⟩, hPX, fun t ht => ?_⟩
  · have := key v v
    rw [← hPS, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  · change P t ∈ T'
    rw [hPS]; exact hST t ht

theorem finite_signs (hn : 0 < n) : {t : ℝ | n * t ^ 2 = 1}.Finite := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (Set.toFinite {1 / √n, -(1 / √n)}).subset fun t ht => ?_
  have h1 : t ^ 2 = (1 / √n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn'.le, one_pow, eq_div_iff hn'.ne', mul_comm]; exact ht
  simpa using sq_eq_sq_iff_eq_or_eq_neg.1 h1

theorem finite_signvecs (hn : 0 < n) : {f : Fin n → ℝ | ∀ j, n * f j ^ 2 = 1}.Finite := by
  have := Set.Finite.pi' (fun _ : Fin n => finite_signs hn)
  exact this

theorem Cfg.finite {X T : Set (Euc n)} {p q} (h : Cfg X T p q) (hn : 0 < n) :
    X.Finite ∧ T.Finite := by
  constructor
  · refine Set.Finite.of_finite_image (f := fun x j => ⟪x, q j⟫)
      ((finite_signvecs hn).subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact h.eX x hx
    · intro x _ y _ hxy
      exact InnerProductSpace.ext_inner_right_basis q fun j => congr_fun hxy j
  · refine Set.Finite.of_finite_image (f := fun x j => ⟪p j, x⟫)
      ((finite_signvecs hn).subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact h.eT x hx
    · intro x _ y _ hxy
      exact InnerProductSpace.ext_inner_left_basis p fun j => congr_fun hxy j

theorem lt_one_of (hn : 2 ≤ n) {x t : Euc n} (h : n * ⟪x, t⟫ ^ 2 ≤ 1) : |⟪x, t⟫| < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [sq_nonneg ⟪x, t⟫]

/-- Up to rotation there are only finitely many good pairs. -/
theorem finite_classes (hn : 2 ≤ n) : ∃ F : Set (Set (Euc n) × Set (Euc n)), F.Finite ∧
    (∀ a ∈ F, a.1.Finite ∧ a.2.Finite ∧ (∀ x ∈ a.1, ‖x‖ = 1) ∧ (∀ x ∈ a.2, ‖x‖ = 1) ∧
      ∀ x ∈ a.1, ∀ t ∈ a.2, |⟪x, t⟫| < 1) ∧
    ∀ X T : Set (Euc n), Good X T → ∃ a ∈ F, ∃ R : Euc n ≃ₗᵢ[ℝ] Euc n,
      (∀ x ∈ X, R x ∈ a.1) ∧ (∀ t ∈ T, R t ∈ a.2) := by
  classical
  have hn0 : 0 < n := by lia
  set D : Set (Set (Euc n) × Set (Euc n)) := {a | Good a.1 a.2} with hD
  have hD' : ∀ a : Set (Euc n) × Set (Euc n), ∃ p q, a ∈ D → Cfg a.1 a.2 p q := by
    intro a
    by_cases ha : a ∈ D
    · obtain ⟨p, q, h⟩ := Good.cfg ha hn0
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨(bas n).toBasis, (bas n).toBasis, fun h => absurd h ha⟩
  choose p q hpq using hD'
  set κ := fun a : Set (Euc n) × Set (Euc n) => code a.1 a.2 (p a) (q a) with hκ
  have hfin : (κ '' D).Finite := by
    have h1 := finite_signvecs hn0
    refine (h1.finite_subsets.prod (h1.finite_subsets.prod
      (Set.Finite.pi' (fun _ : Fin n => h1)))).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    have h := hpq a ha
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact h.eX x hx
    · rintro _ ⟨x, hx, rfl⟩; exact h.eT x hx
    · intro i j; exact h.eX _ (h.hp i) j
  obtain ⟨F, hFD, hF⟩ := exists_subset_bijOn D κ
  refine ⟨F, hF.finite_iff_finite.2 hfin, fun a ha => ?_, fun X T hXT => ?_⟩
  · have h := hpq a (hFD ha)
    exact ⟨(h.finite hn0).1, (h.finite hn0).2, h.nX, h.nT,
      fun x hx t ht => lt_one_of hn (h.le x hx t ht)⟩
  · have hm : (X, T) ∈ D := hXT
    obtain ⟨a, ha, hae⟩ := hF.surjOn (mem_image_of_mem κ hm)
    exact ⟨a, ha, (hpq _ hm).rigid (hpq a (hFD ha)) hae.symm⟩

/-! ### General position -/

theorem exists_rotation (hn : 2 ≤ n) {F : Set (Euc n × Euc n)} (hF : F.Finite)
    (hu : ∀ a ∈ F, ‖a.1‖ = 1 ∧ ‖a.2‖ = 1) :
    ∃ R : Euc n ≃ₗᵢ[ℝ] Euc n, ∀ a ∈ F, |⟪R a.1, a.2⟫| < 1 := by
  have := hF.to_subtype
  let bad : F × Fin 3 → Submodule ℝ (Euc n) := fun b =>
    if b.2 = 0 then ℝ ∙ (b.1.1.1 + b.1.1.2) else if b.2 = 1 then ℝ ∙ (b.1.1.1 - b.1.1.2)
      else (ℝ ∙ b.1.1.1)ᗮ
  have hline : ∀ u : Euc n, (ℝ ∙ u) ≠ ⊤ := by
    intro u h
    have h1 := finrank_span_le_card (R := ℝ) ({u} : Set (Euc n))
    rw [h] at h1
    simp at h1
    lia
  have hbad : ∀ b, bad b ≠ ⊤ := by
    rintro ⟨⟨a, ha⟩, i⟩
    simp only [bad]
    split_ifs
    · exact hline _
    · exact hline _
    · intro h
      have h1 : a.1 ∈ (ℝ ∙ a.1)ᗮ := by rw [h]; trivial
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq,
        (hu a ha).1] at h1
      norm_num at h1
  have hv : ∃ v, ∀ b, v ∉ bad b := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := bad)
      (by rw [eq_univ_iff_forall]; intro v; simpa using hcon v)
    exact hbad b hb
  obtain ⟨v, hv⟩ := hv
  refine ⟨(ℝ ∙ v).reflection, fun a ha => ?_⟩
  have b0 : v ∉ ℝ ∙ (a.1 + a.2) := by simpa [bad] using hv (⟨a, ha⟩, 0)
  have b1 : v ∉ ℝ ∙ (a.1 - a.2) := by simpa [bad] using hv (⟨a, ha⟩, 1)
  have b2 : ⟪a.1, v⟫ ≠ 0 := by
    have := hv (⟨a, ha⟩, 2)
    simpa [bad, Submodule.mem_orthogonal_singleton_iff_inner_right] using this
  have hv0 : v ≠ 0 := by rintro rfl; simp at b2
  have hc : 2 * (⟪v, a.1⟫ / ‖v‖ ^ 2) ≠ 0 := by
    rw [real_inner_comm] at b2
    have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    positivity
  have hR : (ℝ ∙ v).reflection a.1 = (2 * (⟪v, a.1⟫ / ‖v‖ ^ 2)) • v - a.1 := by
    rw [Submodule.reflection_singleton_apply, mul_smul, two_smul, two_smul]; rfl
  set c := 2 * (⟪v, a.1⟫ / ‖v‖ ^ 2)
  have nR : ‖(ℝ ∙ v).reflection a.1‖ = 1 := by rw [LinearIsometryEquiv.norm_map, (hu a ha).1]
  have hle : |⟪(ℝ ∙ v).reflection a.1, a.2⟫| ≤ 1 := by
    have := abs_real_inner_le_norm ((ℝ ∙ v).reflection a.1) a.2
    rwa [nR, (hu a ha).2, one_mul] at this
  refine lt_of_le_of_ne hle fun h => ?_
  rcases (abs_eq zero_le_one).1 h with h | h
  · rw [inner_eq_one_iff_of_norm_eq_one nR (hu a ha).2, hR] at h
    apply b0
    rw [Submodule.mem_span_singleton]
    exact ⟨c⁻¹, by rw [← h, add_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  · have h : ⟪(ℝ ∙ v).reflection a.1, -a.2⟫ = 1 := by rw [inner_neg_right, h, neg_neg]
    rw [inner_eq_one_iff_of_norm_eq_one nR (by rw [norm_neg, (hu a ha).2]), hR] at h
    apply b1
    rw [Submodule.mem_span_singleton]
    refine ⟨c⁻¹, ?_⟩
    rw [sub_eq_add_neg, ← h, add_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem exists_WZ (hn : 2 ≤ n) {F : Set (Set (Euc n) × Set (Euc n))} (hF : F.Finite)
    (h : ∀ a ∈ F, a.1.Finite ∧ a.2.Finite ∧ (∀ x ∈ a.1, ‖x‖ = 1) ∧ (∀ x ∈ a.2, ‖x‖ = 1) ∧
      ∀ x ∈ a.1, ∀ t ∈ a.2, |⟪x, t⟫| < 1) :
    ∃ W Z : Set (Euc n), W.Finite ∧ Z.Finite ∧ (∀ x ∈ W, ‖x‖ = 1) ∧ (∀ x ∈ Z, ‖x‖ = 1) ∧
      (∀ x ∈ W, ∀ t ∈ Z, |⟪x, t⟫| < 1) ∧ ∀ a ∈ F, ∃ R : Euc n ≃ₗᵢ[ℝ] Euc n,
      (∀ x ∈ a.1, R x ∈ W) ∧ (∀ t ∈ a.2, R t ∈ Z) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨∅, ∅, by simp⟩
  | @insert a F _ _ ih =>
    obtain ⟨W, Z, fW, fZ, nW, nZ, hWZ, hR⟩ := ih fun b hb => h b (mem_insert_of_mem _ hb)
    obtain ⟨f1, f2, n1, n2, h12⟩ := h a (mem_insert _ _)
    obtain ⟨R, hRR⟩ := exists_rotation hn ((f1.prod fZ).union (f2.prod fW)) (by
      rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨n1 x hx, nZ y hy⟩
      · exact ⟨n2 x hx, nW y hy⟩)
    refine ⟨W ∪ R '' a.1, Z ∪ R '' a.2, fW.union (f1.image _), fZ.union (f2.image _),
      ?_, ?_, ?_, ?_⟩
    · rintro x (hx | ⟨x, hx, rfl⟩)
      · exact nW x hx
      · rw [LinearIsometryEquiv.norm_map, n1 x hx]
    · rintro x (hx | ⟨x, hx, rfl⟩)
      · exact nZ x hx
      · rw [LinearIsometryEquiv.norm_map, n2 x hx]
    · rintro x (hx | ⟨x, hx, rfl⟩) t (ht | ⟨t, ht, rfl⟩)
      · exact hWZ x hx t ht
      · rw [real_inner_comm]; exact hRR (t, x) (Or.inr ⟨ht, hx⟩)
      · exact hRR (x, t) (Or.inl ⟨hx, ht⟩)
      · rw [LinearIsometryEquiv.inner_map_map]; exact h12 x hx t ht
    · rintro b (rfl | hb)
      · exact ⟨R, fun x hx => Or.inr ⟨x, hx, rfl⟩, fun x hx => Or.inr ⟨x, hx, rfl⟩⟩
      · obtain ⟨R', h1, h2⟩ := hR b hb
        exact ⟨R', fun x hx => Or.inl (h1 x hx), fun x hx => Or.inl (h2 x hx)⟩

/-- One symmetric compact set of caps which works for all good pairs, after a rotation. -/
theorem exists_caps (hn : 2 ≤ n) : ∃ C O : Set (Euc n), IsCompact C ∧ C ⊆ closedBall 0 1 ∧
    (∀ x ∈ C, -x ∈ C) ∧ IsOpen O ∧ O ∩ closedBall 0 1 ⊆ C ∧
    ∀ X T : Set (Euc n), Good X T → ∃ R : Euc n ≃ₗᵢ[ℝ] Euc n,
      (∀ x ∈ X, R x ∈ O) ∧ (∀ t ∈ T, R t ∉ C) := by
  obtain ⟨F, hF, hF1, hF2⟩ := finite_classes hn
  obtain ⟨W, Z, fW, fZ, nW, nZ, hWZ, hR⟩ := exists_WZ hn hF hF1
  obtain ⟨m, hm1, hm⟩ : ∃ m < (1 : ℝ), ∀ x ∈ W, ∀ t ∈ Z, |⟪x, t⟫| < m := by
    have hfin := ((fW.prod fZ).image fun a : Euc n × Euc n => |⟪a.1, a.2⟫|)
    have : ∀ᶠ m in 𝓝[<] (1 : ℝ), ∀ b ∈ (fun a : Euc n × Euc n => |⟪a.1, a.2⟫|) '' (W ×ˢ Z), b < m := by
      rw [eventually_all_finite hfin]
      rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hWZ x hx t ht))
    obtain ⟨m, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨m, h2, fun x hx t ht => h1 _ ⟨(x, t), ⟨hx, ht⟩, rfl⟩⟩
  refine ⟨closedBall 0 1 ∩ ⋃ w ∈ W, {y | m ≤ |⟪w, y⟫|}, ⋃ w ∈ W, {y | m < |⟪w, y⟫|},
    ?_, inter_subset_left, ?_, ?_, ?_, ?_⟩
  · exact (isCompact_closedBall _ _).inter_right
      (fW.isClosed_biUnion fun w _ => isClosed_le (by fun_prop) (by fun_prop))
  · rintro x ⟨h1, h2⟩
    simp only [mem_iUnion, mem_inter_iff] at h2 ⊢
    refine ⟨by simpa using h1, ?_⟩
    obtain ⟨w, hw, h⟩ := h2
    exact ⟨w, hw, by simpa [inner_neg_right] using h⟩
  · exact isOpen_biUnion fun w _ => isOpen_lt (by fun_prop) (by fun_prop)
  · rintro x ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    simp only [mem_iUnion] at h1 ⊢
    obtain ⟨w, hw, h⟩ := h1
    exact ⟨w, hw, (show m < |⟪w, x⟫| from h).le⟩
  · intro X T hXT
    obtain ⟨a, ha, R, h1, h2⟩ := hF2 X T hXT
    obtain ⟨R', h3, h4⟩ := hR a ha
    refine ⟨R.trans R', fun x hx => ?_, fun t ht => ?_⟩
    · have hw := h3 _ (h1 x hx)
      simp only [mem_iUnion]
      refine ⟨_, hw, ?_⟩
      change m < |⟪R' (R x), R' (R x)⟫|
      rw [real_inner_self_eq_norm_sq, nW _ hw]
      simpa using hm1
    · rintro ⟨-, h⟩
      simp only [mem_iUnion] at h
      obtain ⟨w, hw, h⟩ := h
      exact absurd (hm w hw _ (h4 _ (h2 t ht))) (not_lt.2 h)
end Dec

/-! ### Loewner position -/

section Pos
variable {n : ℕ}

/-- A convex body between the balls of radius `1/√n` and `1`. -/
structure Pos (M : Set (Euc n)) : Prop where
  convex : Convex ℝ M
  compact : IsCompact M
  symm : ∀ x ∈ M, -x ∈ M
  sub : M ⊆ closedBall 0 1
  sup : closedBall 0 (1 / √n) ⊆ M

theorem symm_contains_ball {L : Set (Euc n)} (hc : Convex ℝ L) (hs : ∀ x ∈ L, -x ∈ L)
    (hi : (interior L).Nonempty) : ∃ r > 0, closedBall (0 : Euc n) r ⊆ L := by
  obtain ⟨z, hz⟩ := hi
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  refine ⟨r, hr, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  have h1 : z + x ∈ L := hb (by simpa [dist_eq_norm] using hx)
  have h2 : -(z - x) ∈ L := hs _ (hb (by simpa [dist_eq_norm] using hx))
  have := hc h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert this using 1
  module

theorem exists_maxdet {L : Set (Euc n)} (hcp : IsCompact L) {r : ℝ} (hr : 0 < r)
    (hb : closedBall (0 : Euc n) r ⊆ L) :
    ∃ A : Euc n →L[ℝ] Euc n, 0 < A.det ∧ (∀ x ∈ L, ‖A x‖ ≤ 1) ∧
      ∀ B : Euc n →L[ℝ] Euc n, (∀ x ∈ L, ‖B x‖ ≤ 1) → B.det ≤ A.det := by
  set S : Set (Euc n →L[ℝ] Euc n) := {A | ∀ x ∈ L, ‖A x‖ ≤ 1} with hS
  have hcl : IsClosed S := by
    have : S = ⋂ x ∈ L, {A : Euc n →L[ℝ] Euc n | ‖A x‖ ≤ 1} := by ext; simp [hS]
    rw [this]
    exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) continuous_const
  have hbd : S ⊆ closedBall 0 (1 / r) := by
    intro A hA
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have := hA ((r / ‖x‖) • x) (hb (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp; exact le_rfl))
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hx'] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  have hSc : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hcl hbd
  obtain ⟨R, hR, hLR⟩ : ∃ R > 0, ∀ x ∈ L, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hcp.isBounded.exists_norm_le
    exact ⟨max R 1, by positivity, fun x hx => (hR x hx).trans (le_max_left _ _)⟩
  have hmem : (1 / R) • ContinuousLinearMap.id ℝ (Euc n) ∈ S := by
    intro x hx
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
      ContinuousLinearMap.id_apply, div_mul_eq_mul_div, div_le_iff₀ hR]
    linarith [hLR x hx]
  obtain ⟨A, hA, hmax⟩ := hSc.exists_isMaxOn ⟨_, hmem⟩
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨A, ?_, hA, fun B hB => hmax hB⟩
  refine lt_of_lt_of_le ?_ (hmax hmem)
  change 0 < LinearMap.det (((1 / R) • ContinuousLinearMap.id ℝ (Euc n) : Euc n →L[ℝ] Euc n) :
    Euc n →ₗ[ℝ] Euc n)
  rw [ContinuousLinearMap.coe_smul, LinearMap.det_smul]
  simp
  positivity

theorem ball_sub_of_maxdet (hn : 0 < n) {M : Set (Euc n)} (hc : Convex ℝ M) (hcl : IsClosed M)
    (h0 : (0 : Euc n) ∈ M) (hs : ∀ x ∈ M, -x ∈ M) (h1 : ∀ x ∈ M, ‖x‖ ≤ 1)
    (hmax : ∀ B : Euc n →ₗ[ℝ] Euc n, (∀ x ∈ M, ‖B x‖ ≤ 1) → LinearMap.det B ≤ 1) :
    closedBall 0 (1 / √n) ⊆ M := by
  intro v hv
  by_contra hvM
  rw [mem_closedBall_zero_iff] at hv
  obtain ⟨u, hu1, hu2⟩ := exists_sep hc hcl h0 hs hvM
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hκ : (n : ℝ) < ‖u‖ ^ 2 := by
    have h2 := hu2.trans_le (real_inner_le_norm v u)
    have h3 : ‖v‖ * ‖u‖ ≤ 1 / √n * ‖u‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    have h4 := h2.trans_le h3
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hsn, one_mul] at h4
    calc (n : ℝ) = √n ^ 2 := (Real.sq_sqrt hn'.le).symm
      _ < _ := by gcongr
  set κ := ‖u‖ ^ 2 with hκdef
  have hκ0 : 0 < κ := hn'.trans hκ
  set δ := (κ - n) / (κ * n) with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hκ) (by positivity)
  have hδκ : δ * (κ * n) = κ - n := div_mul_cancel₀ _ (by positivity)
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]; nlinarith
  set β := √(1 - δ) with hβ
  set α := √(1 + δ * (κ - 1)) with hα
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by linarith)
  have hκ1 : 1 < κ := lt_of_le_of_lt hn1 hκ
  have hα2 : α ^ 2 = 1 + δ * (κ - 1) := Real.sq_sqrt (by nlinarith)
  have hβ2 : β ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  let f : Module.Dual ℝ (Euc n) := (InnerProductSpace.toDual ℝ (Euc n) u : Euc n →ₗ[ℝ] ℝ)
  have hf : ∀ x, f x = ⟪u, x⟫ := fun x => rfl
  let w : Euc n := ((α / β - 1) / κ) • u
  have hBx : ∀ x, (β • LinearMap.transvection f w) x = β • x + ((α - β) / κ * ⟪u, x⟫) • u := by
    intro x
    rw [LinearMap.smul_apply, LinearMap.transvection.apply, hf, smul_add]
    simp only [w, smul_smul]
    congr 2
    field_simp
  have := hmax (β • LinearMap.transvection f w) (by
    intro x hx
    rw [hBx]
    have e : ‖β • x + ((α - β) / κ * ⟪u, x⟫) • u‖ ^ 2 =
        β ^ 2 * ‖x‖ ^ 2 + (α ^ 2 - β ^ 2) / κ * ⟪u, x⟫ ^ 2 := by
      rw [@norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, mul_pow,
        mul_pow, ← hκdef, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_comm u x]
      simp only [conj_trivial]
      field_simp
      ring
    have e2 : (α ^ 2 - β ^ 2) / κ = δ := by rw [hα2, hβ2]; field_simp; ring
    rw [e2, hβ2] at e
    have h3 : ⟪u, x⟫ ^ 2 ≤ 1 := by
      rw [real_inner_comm, sq_le_one_iff_abs_le_one]; exact hu1 x hx
    have h4 : ‖x‖ ^ 2 ≤ 1 := by
      have := h1 x hx
      nlinarith [norm_nonneg x]
    have : ‖β • x + ((α - β) / κ * ⟪u, x⟫) • u‖ ^ 2 ≤ 1 := by rw [e]; nlinarith
    nlinarith [norm_nonneg (β • x + ((α - β) / κ * ⟪u, x⟫) • u)])
  rw [LinearMap.det_smul, LinearMap.transvection.det, hf] at this
  have hw : 1 + ⟪u, w⟫ = α / β := by
    simp only [w, inner_smul_right, real_inner_self_eq_norm_sq, ← hκdef]
    field_simp
    ring
  rw [hw] at this
  simp only [finrank_euclideanSpace, Fintype.card_fin] at this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have e3 : β ^ (m + 1) * (α / β) = β ^ m * α := by
    have : β * (α / β) = α := by field_simp
    rw [pow_succ, mul_assoc, this]
  rw [e3] at this
  have h5 : (β ^ m * α) ^ 2 ≤ 1 := by
    have : 0 ≤ β ^ m * α := by positivity
    nlinarith
  have e4 : (β ^ m * α) ^ 2 = (1 + -δ) ^ m * (1 + δ * (κ - 1)) := by
    rw [mul_pow, hα2, ← pow_mul, mul_comm m 2, pow_mul, hβ2, sub_eq_add_neg]
  rw [e4] at h5
  have h6 := one_add_mul_le_pow (a := -δ) (by linarith) m
  have h7 : (1 + (m : ℝ) * -δ) * (1 + δ * (κ - 1)) ≤ (1 + -δ) ^ m * (1 + δ * (κ - 1)) :=
    mul_le_mul_of_nonneg_right h6 (by nlinarith)
  push_cast at hδκ hκ
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h8 : 0 < δ * (κ - (m + 1)) - δ * δ * (m * (κ - 1)) := by
    have : δ * (m * (κ - 1)) < κ - (m + 1) := by
      rw [← hδκ]; exact mul_lt_mul_of_pos_left (by nlinarith) hδ0
    have h9 := mul_lt_mul_of_pos_left this hδ0
    linarith [mul_assoc δ δ (m * (κ - 1))]
  have h10 : (1 + (m : ℝ) * -δ) * (1 + δ * (κ - 1)) =
      1 + (δ * (κ - (m + 1)) - δ * δ * (m * (κ - 1))) := by ring
  linarith

theorem exists_pos (hn : 0 < n) {L : Set (Euc n)} (hL : IsSymBody L) :
    ∃ a : Euc n ≃ᵃ[ℝ] Euc n, Pos (a '' L) := by
  obtain ⟨c, hc⟩ := hL.symmetric
  let τ : Euc n ≃ᵃ[ℝ] Euc n := AffineEquiv.constVAdd ℝ (Euc n) (-c)
  have hτ : ∀ x, τ x = x - c := fun x => by simp [τ, sub_eq_neg_add]
  set L' := τ '' L with hL'
  have cL : Convex ℝ L' := hL.convex.affine_image τ.toAffineMap
  have kL : IsCompact L' := hL.compact.image τ.continuous_of_finiteDimensional
  have sL : ∀ x ∈ L', -x ∈ L' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, hc x hx, ?_⟩
    rw [hτ, hτ]; module
  have iL : (interior L').Nonempty := by
    have := (τ.toHomeomorphOfFiniteDimensional).image_interior L
    have h2 : interior L' = τ '' interior L := this.symm
    rw [h2]
    exact hL.interior_nonempty.image _
  obtain ⟨r, hr, hb⟩ := symm_contains_ball cL sL iL
  obtain ⟨A, hA, hA1, hA2⟩ := exists_maxdet kL hr hb
  let e : Euc n ≃ₗ[ℝ] Euc n := LinearEquiv.ofIsUnitDet (f := (A : Euc n →ₗ[ℝ] Euc n))
    (v := (bas n).toBasis) (v' := (bas n).toBasis)
    (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hA.ne')
  have he : ∀ x, e x = A x := fun x => rfl
  refine ⟨τ.trans e.toAffineEquiv, ?_⟩
  have hM : (τ.trans e.toAffineEquiv) '' L = A '' L' := by
    rw [hL', image_image]; rfl
  rw [hM]
  have cM : Convex ℝ (A '' L') := cL.linear_image (A : Euc n →ₗ[ℝ] Euc n)
  have kM : IsCompact (A '' L') := kL.image A.continuous
  have sM : ∀ x ∈ A '' L', -x ∈ A '' L' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, sL x hx, by simp⟩
  refine ⟨cM, kM, sM, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff]; exact hA1 x hx
  · refine ball_sub_of_maxdet hn cM kM.isClosed
      ⟨0, hb (by simp [hr.le]), by simp⟩ sM ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hA1 x hx
    · intro B hB
      have := hA2 (B.toContinuousLinearMap ∘L A) (fun x hx => hB _ ⟨x, hx, rfl⟩)
      have e : (B.toContinuousLinearMap ∘L A).det = LinearMap.det B * A.det := by
        change LinearMap.det (B ∘ₗ (A : Euc n →ₗ[ℝ] Euc n)) = _
        rw [LinearMap.det_comp]
      rw [e] at this
      exact le_of_mul_le_mul_right (by linarith) hA

/-- Criterion for an upper bound of the Banach-Mazur distance. -/
theorem dBM_le {K L : Set (Euc n)} {a : Euc n ≃ᵃ[ℝ] Euc n} (T : Euc n ≃ₗ[ℝ] Euc n) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (h1 : ∀ x ∈ a '' L, T x ∈ K) (h2 : ∀ k ∈ K, ρ⁻¹ • T.symm k ∈ a '' L) :
    dBM K L ≤ ENNReal.ofReal ρ := by
  refine sInf_le ⟨ρ, rfl, hρ, (a.trans T.toAffineEquiv).symm, (a.trans T.toAffineEquiv).symm 0,
    ?_, ?_⟩
  · intro l hl
    exact ⟨T (a l), h1 _ ⟨l, hl, rfl⟩, AffineEquiv.symm_apply_apply (a.trans T.toAffineEquiv) l⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨l, hl, hl'⟩ := h2 k hk
    refine ⟨l, hl, ?_⟩
    rw [AffineMap.homothety_eq_lineMap]
    have hl2 : l = (a.trans T.toAffineEquiv).symm (T (a l)) :=
      (AffineEquiv.symm_apply_apply (a.trans T.toAffineEquiv) l).symm
    rw [hl2, ← AffineEquiv.apply_lineMap, hl']
    congr 1
    rw [AffineMap.lineMap_apply]
    have : ρ ≠ 0 := by positivity
    simp [smul_smul, mul_inv_cancel₀ this]

/-- The rescaled polar body. -/
def pol (M : Set (Euc n)) : Set (Euc n) := {u | ∀ m ∈ M, |⟪m, u⟫| ≤ 1 / √n}

theorem Pos.pol_sub (hn : 0 < n) {M : Set (Euc n)} (h : Pos M) : pol M ⊆ closedBall 0 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  intro u hu
  rw [mem_closedBall_zero_iff]
  by_cases hu0 : u = 0
  · simp [hu0]
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have := hu ((1 / √n / ‖u‖) • u) (h.sup (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp; exact le_rfl))
  rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial, abs_of_nonneg (by positivity)]
    at this
  have e : 1 / √n / ‖u‖ * ‖u‖ ^ 2 = 1 / √n * ‖u‖ := by field_simp
  rw [e] at this
  have h3 : 0 < 1 / √(n : ℝ) := by positivity
  nlinarith

theorem Pos.exists_pol (hn : 0 < n) {M : Set (Euc n)} (h : Pos M) {v : Euc n} (hv : v ∉ M) :
    ∃ u ∈ pol M, 1 / √n < ⟪v, u⟫ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h3 : 0 < 1 / √(n : ℝ) := by positivity
  obtain ⟨u, h1, h2⟩ := exists_sep h.convex h.compact.isClosed (h.sup (by simp)) h.symm hv
  refine ⟨(1 / √n) • u, fun m hm => ?_, ?_⟩
  · rw [inner_smul_right, abs_mul, abs_of_pos h3]
    nlinarith [h1 m hm]
  · rw [inner_smul_right]; nlinarith

end Pos

/-! ### The better centre -/

section Main
variable {n : ℕ}

theorem ev_forall {A : ℕ → Set (Euc n)} {R : ℝ} (hA : ∀ j, A j ⊆ closedBall 0 R)
    (P : ℕ → Euc n → Prop)
    (h : ∀ (y : ℕ → Euc n) (x : Euc n), (∀ᶠ j in (hyperfilter ℕ : Filter ℕ), y j ∈ A j) →
      Tendsto y (hyperfilter ℕ) (𝓝 x) → (∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ¬ P j (y j)) → False) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ y ∈ A j, P j y := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have : ∀ j, ∃ y, (¬ ∀ y ∈ A j, P j y) → (y ∈ A j ∧ ¬ P j y) := by
    intro j
    by_cases hj : ∀ y ∈ A j, P j y
    · exact ⟨0, fun h => absurd hj h⟩
    · push Not at hj
      obtain ⟨y, hy⟩ := hj
      exact ⟨y, fun _ => hy⟩
  choose y hy using this
  have h1 : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), y j ∈ A j ∧ ¬ P j (y j) :=
    hcon.mono fun j hj => hy j hj
  obtain ⟨x, -, hx⟩ := exists_lim_seq (h1.mono fun j hj => hA j hj.1)
  exact h y x (h1.mono fun j hj => hj.1) hx (h1.mono fun j hj => hj.2)

/-- The operator representing a functional on rank-one operators. -/
theorem exists_op (f : (Euc n →L[ℝ] Euc n) →L[ℝ] ℝ) :
    ∃ A : Euc n →L[ℝ] Euc n, ∀ x, f (tens x) = ⟪A x, x⟫ := by
  let B : Euc n →ₗ[ℝ] Euc n :=
    { toFun := fun x => ∑ k, f (InnerProductSpace.rankOne ℝ x (bas n k)) • bas n k
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, smul_smul] }
  refine ⟨B.toContinuousLinearMap, fun x => ?_⟩
  change _ = ⟪∑ k, f (InnerProductSpace.rankOne ℝ x (bas n k)) • bas n k, x⟫
  rw [sum_inner]
  simp only [inner_smul_left, conj_trivial]
  conv_lhs => rw [tens]; arg 2; arg 2; rw [← (bas n).sum_repr x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smulₛₗ, map_smul, (bas n).repr_apply_apply]
  simp [mul_comm]

theorem quad_bound {Y : Set (Euc n)} (hY : IsClosed Y) (hY1 : Y ⊆ closedBall 0 1)
    (A : Euc n →L[ℝ] Euc n) {α : ℝ} (h : ∀ y ∈ Y, ‖y‖ = 1 → ⟪A y, y⟫ < α) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ Y, ‖y‖ ^ 2 + 2 * t * ⟪A y, y⟫ < 1 + 2 * t * α := by
  have hY2 : ∀ y ∈ Y, ‖y‖ ≤ 1 := fun y hy => by simpa using hY1 hy
  have hc : IsCompact (Y ∩ {y | α ≤ ⟪A y, y⟫}) :=
    ((isCompact_closedBall (0 : Euc n) 1).of_isClosed_subset hY hY1).inter_right
      (isClosed_le (by fun_prop) (by fun_prop))
  have easy : ∀ t > 0, ∀ y ∈ Y, ⟪A y, y⟫ < α →
      ‖y‖ ^ 2 + 2 * t * ⟪A y, y⟫ < 1 + 2 * t * α := by
    intro t ht y hy hlt
    have h1 := hY2 y hy
    have h2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    nlinarith
  rcases (Y ∩ {y | α ≤ ⟪A y, y⟫}).eq_empty_or_nonempty with he | hne
  · filter_upwards [self_mem_nhdsWithin] with t ht y hy
    refine easy t ht y hy (not_le.1 fun hle => ?_)
    have : y ∈ (∅ : Set (Euc n)) := he ▸ ⟨hy, hle⟩
    exact this
  · obtain ⟨y0, hy0, hmax⟩ := hc.exists_isMaxOn hne (f := fun y => ‖y‖) (by fun_prop)
    have hm : ‖y0‖ < 1 := lt_of_le_of_ne (hY2 _ hy0.1) fun h1 =>
      absurd (h y0 hy0.1 h1) (not_lt.2 hy0.2)
    have hm2 : ‖y0‖ ^ 2 < 1 := by nlinarith [norm_nonneg y0]
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖y0‖ ^ 2 + 2 * t * ‖A‖ < 1 + 2 * t * α := by
      apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      simpa using hm2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev] with t ht ht2 y hy
    by_cases hlt : ⟪A y, y⟫ < α
    · exact easy t ht y hy hlt
    have h1 : ‖y‖ ≤ ‖y0‖ := hmax ⟨hy, not_lt.1 hlt⟩
    have h2 : ‖y‖ ^ 2 ≤ ‖y0‖ ^ 2 := by gcongr
    have h3 : ⟪A y, y⟫ ≤ ‖A‖ := by
      calc ⟪A y, y⟫ ≤ ‖A y‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖y‖) * ‖y‖ := by gcongr; exact A.le_opNorm y
        _ ≤ (‖A‖ * 1) * 1 := by gcongr <;> exact hY2 y hy
        _ = ‖A‖ := by ring
    have ht' : (0 : ℝ) < t := ht
    have : 2 * t * ⟪A y, y⟫ ≤ 2 * t * ‖A‖ := by gcongr
    change ‖y0‖ ^ 2 + 2 * t * ‖A‖ < 1 + 2 * t * α at ht2
    linarith

theorem small_t {α β a : ℝ} (h : α < β) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    t * a ≤ 1 / 2 ∧ 0 < 1 + 2 * t * α + t ^ 2 * a ^ 2 ∧ 0 < 1 - 2 * t * β + 8 * t ^ 2 * a ^ 2 ∧
      (1 + 2 * t * α + t ^ 2 * a ^ 2) * (1 - 2 * t * β + 8 * t ^ 2 * a ^ 2) < 1 := by
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), t * a < 1 / 2 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + 2 * t * α + t ^ 2 * a ^ 2 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num)
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 - 2 * t * β + 8 * t ^ 2 * a ^ 2 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num)
  have e4 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * α + t * a ^ 2 + (-2 * β + 8 * t * a ^ 2) +
      t * (2 * α + t * a ^ 2) * (-2 * β + 8 * t * a ^ 2) < 0 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num; linarith)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds e1,
    mem_nhdsWithin_of_mem_nhds e2, mem_nhdsWithin_of_mem_nhds e3,
    mem_nhdsWithin_of_mem_nhds e4] with t ht h1 h2 h3 h4
  refine ⟨le_of_lt h1, h2, h3, ?_⟩
  have := mul_neg_of_pos_of_neg (show (0 : ℝ) < t from ht) h4
  linarith [show (1 + 2 * t * α + t ^ 2 * a ^ 2) * (1 - 2 * t * β + 8 * t ^ 2 * a ^ 2) = 1 +
    t * (2 * α + t * a ^ 2 + (-2 * β + 8 * t * a ^ 2) +
      t * (2 * α + t * a ^ 2) * (-2 * β + 8 * t * a ^ 2)) by ring]

/-- The perturbation `I + tA` and the inverse of its adjoint. -/
theorem exists_pert (A : Euc n →L[ℝ] Euc n) {t : ℝ} (ht : 0 < t) (hta : t * ‖A‖ ≤ 1 / 2) :
    ∃ T : Euc n ≃ₗ[ℝ] Euc n,
      (∀ x, ‖x‖ ≤ 1 → ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * t * ⟪A x, x⟫ + t ^ 2 * ‖A‖ ^ 2) ∧
      ∀ u, ‖u‖ ≤ 1 → ∃ w, (∀ k, ⟪T.symm k, u⟫ = ⟪k, w⟫) ∧
        ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 - 2 * t * ⟪A u, u⟫ + 8 * t ^ 2 * ‖A‖ ^ 2 := by
  let T0 : Euc n →ₗ[ℝ] Euc n := LinearMap.id + t • (A : Euc n →ₗ[ℝ] Euc n)
  have hT0 : ∀ x, T0 x = x + t • A x := fun x => rfl
  have hinj : Function.Injective T0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hT0, add_eq_zero_iff_eq_neg] at hx
    have h1 : ‖x‖ = t * ‖A x‖ := by
      conv_lhs => rw [hx]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    have h2 : t * ‖A x‖ ≤ t * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    have h3 : t * ‖A‖ * ‖x‖ ≤ 1 / 2 * ‖x‖ := by gcongr
    have h4 : ‖x‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.1 h4
  let T := LinearEquiv.ofInjectiveEndo T0 hinj
  have hT : ∀ x, T x = x + t • A x := fun x => rfl
  refine ⟨T, fun x hx => ?_, fun u hu => ?_⟩
  · rw [hT, @norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow]
    have h1 : ‖A x‖ ≤ ‖A‖ := (A.le_opNorm x).trans (by nlinarith [norm_nonneg A])
    have h2 : ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 := by gcongr
    have h3 : t ^ 2 * ‖A x‖ ^ 2 ≤ t ^ 2 * ‖A‖ ^ 2 := by gcongr
    linarith
  · set w := (T.symm : Euc n →ₗ[ℝ] Euc n).adjoint u with hw
    have h1 : ∀ k, ⟪T.symm k, u⟫ = ⟪k, w⟫ := fun k => by
      rw [hw, LinearMap.adjoint_inner_right]; rfl
    refine ⟨w, h1, ?_⟩
    have h2 : ∀ x, ⟪x, w - u⟫ = -(t * ⟪A x, w⟫) := by
      intro x
      have := h1 (T x)
      rw [LinearEquiv.symm_apply_apply, hT, inner_add_left, inner_smul_left, conj_trivial] at this
      rw [inner_sub_right]; linarith
    set a := ‖A‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have hA : ∀ x y, |⟪A x, y⟫| ≤ a * ‖x‖ * ‖y‖ := fun x y =>
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact A.le_opNorm x)
    have h3 : ‖w - u‖ ≤ t * a * ‖w‖ := by
      have := h2 (w - u)
      rw [real_inner_self_eq_norm_sq] at this
      have h4 := (abs_le.1 (hA (w - u) w)).1
      by_contra hcon
      push Not at hcon
      have h5 : 0 ≤ t * a * ‖w‖ := by positivity
      have h6 : 0 < ‖w - u‖ := h5.trans_lt hcon
      have h7 := mul_lt_mul_of_pos_right hcon h6
      have h8 := mul_le_mul_of_nonneg_left h4 ht.le
      nlinarith
    have h4 : ‖w‖ ≤ 2 := by
      have h5 : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by simpa using norm_add_le (w - u) u
      have h6 : t * a * ‖w‖ ≤ 1 / 2 * ‖w‖ := by gcongr
      linarith
    have h5 : ‖w - u‖ ≤ 2 * (t * a) := h3.trans (by
      have : 0 ≤ t * a := by positivity
      nlinarith)
    have h6 : ‖w‖ ^ 2 = ‖u‖ ^ 2 - 2 * t * ⟪A u, u⟫ - t * (2 * ⟪A u, w - u⟫ + ⟪A (w - u), w⟫) := by
      have e1 := h2 w
      have e2 := h2 u
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at e1 e2
      have e3 : ⟪A w, w⟫ = ⟪A u, w⟫ + ⟪A (w - u), w⟫ := by
        rw [← inner_add_left, ← map_add, add_sub_cancel]
      have e4 : ⟪A u, w - u⟫ = ⟪A u, w⟫ - ⟪A u, u⟫ := inner_sub_right _ _ _
      rw [real_inner_comm] at e1
      rw [e4]
      rw [e3] at e1
      linear_combination e1 + e2
    have h7 : -(2 * (t * a) * a) ≤ ⟪A u, w - u⟫ := by
      have := (abs_le.1 (hA u (w - u))).1
      have h8 : a * ‖u‖ * ‖w - u‖ ≤ a * 1 * (2 * (t * a)) := by gcongr
      linarith
    have h8 : -(4 * (t * a) * a) ≤ ⟪A (w - u), w⟫ := by
      have := (abs_le.1 (hA (w - u) w)).1
      have h8 : a * ‖w - u‖ * ‖w‖ ≤ a * (2 * (t * a)) * 2 := by gcongr
      linarith
    have h9 : -(8 * (t * a) * a) ≤ 2 * ⟪A u, w - u⟫ + ⟪A (w - u), w⟫ := by linarith
    have := mul_le_mul_of_nonneg_left h9 ht.le
    rw [h6]
    linarith [show t * -(8 * (t * a) * a) = -(8 * t ^ 2 * a ^ 2) by ring]

/-- The better centre: the ball with the caps `C` pushed out by the factor `1 + ε`. -/
noncomputable def KK (C : Set (Euc n)) (ε : ℝ) : Set (Euc n) :=
  convexHull ℝ (closedBall 0 1 ∪ (fun x => (1 + ε) • x) '' C)

theorem KK_body {C : Set (Euc n)} (hC : IsCompact C) (hs : ∀ x ∈ C, -x ∈ C) (ε : ℝ) :
    IsSymBody (KK C ε) := by
  have hb : closedBall 0 1 ⊆ KK C ε := subset_union_left.trans (subset_convexHull ℝ _)
  refine ⟨convex_convexHull ℝ _, isCompact_hull ((isCompact_closedBall _ _).union
    (hC.image (by fun_prop))), ⟨0, ?_⟩, 0, ?_⟩
  · exact mem_interior_iff_mem_nhds.2 (mem_of_superset (closedBall_mem_nhds _ one_pos) hb)
  · have : KK C ε ⊆ (LinearMap.lsmul ℝ (Euc n) (-1)) ⁻¹' KK C ε := by
      refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage _)
      rintro x (hx | ⟨x, hx, rfl⟩)
      · exact hb (by simpa using hx)
      · exact subset_convexHull ℝ _ (Or.inr ⟨-x, hs x hx, by simp⟩)
    intro x hx
    simpa using this hx

theorem KK_norm {C : Set (Euc n)} (hC : C ⊆ closedBall 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    KK C ε ⊆ closedBall 0 (1 + ε) := by
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro x (hx | ⟨x, hx, rfl⟩)
  · exact closedBall_subset_closedBall (by linarith) hx
  · have := hC hx
    rw [mem_closedBall_zero_iff] at this ⊢
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith

theorem case_sep (hn : 0 < n) {M : ℕ → Set (Euc n)} (hM : ∀ j, Pos (M j)) {C : Set (Euc n)}
    (hC : C ⊆ closedBall 0 1) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    (hε0 : Tendsto ε (hyperfilter ℕ) (𝓝 0))
    (hno : ¬ ∃ G, G ∈ convexHull ℝ (tens '' (LimS M ∩ sphere 0 1)) ∧
      G ∈ convexHull ℝ (tens '' (LimS (fun j => pol (M j)) ∩ sphere 0 1))) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∃ T : Euc n ≃ₗ[ℝ] Euc n,
      (∀ x ∈ M j, T x ∈ KK C (ε j)) ∧
      (∀ k ∈ KK C (ε j), (√n / (1 + ε j))⁻¹ • T.symm k ∈ M j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set N := fun j => pol (M j) with hN
  have hM1 : ∀ j, M j ⊆ closedBall 0 1 := fun j => (hM j).sub
  have hN1 : ∀ j, N j ⊆ closedBall 0 1 := fun j => (hM j).pol_sub hn
  have cc : ∀ A : ℕ → Set (Euc n), IsCompact (convexHull ℝ (tens '' (LimS A ∩ sphere 0 1))) :=
    fun A => isCompact_hull (((isCompact_sphere _ _).inter_left (isClosed_LimS A)).image
      continuous_tens)
  obtain ⟨f, α, β, hα, hαβ, hβ⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (cc M) (convex_convexHull ℝ _) (cc N).isClosed
    (Set.disjoint_left.2 fun G h1 h2 => hno ⟨G, h1, h2⟩)
  obtain ⟨A, hA⟩ := exists_op f
  have q1 := quad_bound (isClosed_LimS M) (LimS_subset isClosed_closedBall hM1) A (α := α)
    (fun y hy hy1 => by
      rw [← hA]
      exact hα _ (subset_convexHull ℝ _ ⟨y, ⟨hy, by simpa using hy1⟩, rfl⟩))
  have q2 := quad_bound (isClosed_LimS N) (LimS_subset isClosed_closedBall hN1) (-A) (α := -β)
    (fun y hy hy1 => by
      have := hβ _ (subset_convexHull ℝ _ ⟨y, ⟨hy, by simpa using hy1⟩, rfl⟩)
      rw [hA] at this
      simpa using this)
  obtain ⟨t, ⟨⟨ht0, h1⟩, h2⟩, h3, h4, h5, h6⟩ :=
    (((eventually_mem_nhdsWithin.and q1).and q2).and (small_t (a := ‖A‖) hαβ)).exists
  have ht0 : 0 < t := ht0
  obtain ⟨T, hT1, hT2⟩ := exists_pert A ht0 h3
  set R1 := 1 + 2 * t * α + t ^ 2 * ‖A‖ ^ 2
  set R2 := 1 - 2 * t * β + 8 * t ^ 2 * ‖A‖ ^ 2
  have ev1 := eventually_subset hM1
    (U := {y | ‖y‖ ^ 2 + 2 * t * ⟪A y, y⟫ < 1 + 2 * t * α})
    (isOpen_lt (by fun_prop) (by fun_prop)) (fun y hy => h1 y hy)
  have ev2 := eventually_subset hN1
    (U := {y | ‖y‖ ^ 2 + 2 * t * ⟪(-A) y, y⟫ < 1 + 2 * t * (-β)})
    (isOpen_lt (by fun_prop) (by fun_prop)) (fun y hy => h2 y hy)
  have hr1 : 0 < √R1 := Real.sqrt_pos.2 h4
  have hr2 : 0 < √R2 := Real.sqrt_pos.2 h5
  have hr : √R1 * √R2 < 1 := by
    rw [← Real.sqrt_mul h4.le, Real.sqrt_lt' one_pos]; simpa using h6
  have ev3 : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), (1 + ε j) ^ 2 * (√R1 * √R2) < 1 := by
    have : Tendsto (fun j => (1 + ε j) ^ 2 * (√R1 * √R2)) (hyperfilter ℕ)
        (𝓝 ((1 + 0) ^ 2 * (√R1 * √R2))) :=
      ((tendsto_const_nhds.add hε0).pow 2).mul tendsto_const_nhds
    exact this.eventually_lt_const (by simpa using hr)
  filter_upwards [ev1, ev2, ev3] with j e1 e2 e3
  let S := T.trans (LinearEquiv.smulOfNeZero ℝ (Euc n) (√R1)⁻¹ (inv_ne_zero hr1.ne'))
  have hS : ∀ x, S x = (√R1)⁻¹ • T x := fun x => rfl
  have hS' : ∀ k, S.symm k = √R1 • T.symm k := by
    intro k
    rw [LinearEquiv.symm_apply_eq, hS, map_smul, LinearEquiv.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ hr1.ne', one_smul]
  refine ⟨S, fun x hx => ?_, fun k hk => ?_⟩
  · refine subset_convexHull ℝ _ (Or.inl ?_)
    rw [mem_closedBall_zero_iff, hS, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hr1, mul_one]
    apply Real.le_sqrt_of_sq_le
    have a1 := hT1 x (by simpa using hM1 j hx)
    have a2 : ‖x‖ ^ 2 + 2 * t * ⟪A x, x⟫ < 1 + 2 * t * α := e1 hx
    simp only [R1]
    linarith
  · by_contra hv
    obtain ⟨u, hu, hlt⟩ := (hM j).exists_pol hn hv
    obtain ⟨w, hw1, hw2⟩ := hT2 u (by simpa using hN1 j hu)
    have a2 : ‖u‖ ^ 2 + 2 * t * ⟪(-A) u, u⟫ < 1 + 2 * t * (-β) := e2 hu
    rw [ContinuousLinearMap.neg_apply, inner_neg_left] at a2
    have a3 : ‖w‖ ≤ √R2 := by
      apply Real.le_sqrt_of_sq_le
      simp only [R2]
      linarith
    have hεj := hε j
    have a4 : ‖k‖ ≤ 1 + ε j := by simpa using KK_norm hC hεj.le hk
    rw [hS', inner_smul_left, inner_smul_left, hw1] at hlt
    simp only [conj_trivial, inv_div] at hlt
    have a5 : ⟪k, w⟫ ≤ (1 + ε j) * √R2 :=
      (real_inner_le_norm _ _).trans (by gcongr)
    have a6 : (1 + ε j) / √n * (√R1 * ⟪k, w⟫) ≤ (1 + ε j) / √n * (√R1 * ((1 + ε j) * √R2)) := by
      gcongr
    have a7 := hlt.trans_le a6
    have a8 : (1 + ε j) / √n * (√R1 * ((1 + ε j) * √R2)) =
        (1 + ε j) ^ 2 * (√R1 * √R2) / √n := by ring
    rw [a8, div_lt_div_iff_of_pos_right hsn] at a7
    linarith

theorem case_good (hn : 0 < n) {M : ℕ → Set (Euc n)} (hM : ∀ j, Pos (M j)) {C O : Set (Euc n)}
    (hC : C ⊆ closedBall 0 1) (hCc : IsClosed C) (hO : IsOpen O) (hOC : O ∩ closedBall 0 1 ⊆ C)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hε0 : Tendsto ε (hyperfilter ℕ) (𝓝 0))
    (R : Euc n ≃ₗᵢ[ℝ] Euc n) (hR1 : ∀ x ∈ LimS M ∩ sphere 0 1, R x ∈ O)
    (hR2 : ∀ x ∈ LimS (fun j => pol (M j)) ∩ sphere 0 1, R x ∉ C) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∃ T : Euc n ≃ₗ[ℝ] Euc n,
      (∀ x ∈ M j, T x ∈ KK C (ε j)) ∧
      (∀ k ∈ KK C (ε j), (√n / (1 + ε j))⁻¹ • T.symm k ∈ M j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hM1 : ∀ j, M j ⊆ closedBall 0 1 := fun j => (hM j).sub
  have hN1 : ∀ j, pol (M j) ⊆ closedBall 0 1 := fun j => (hM j).pol_sub hn
  have hε1 : Tendsto (fun j => 1 + ε j) (hyperfilter ℕ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hε0
  have ev1 : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ y ∈ M j, (1 + ε j) • R y ∈ KK C (ε j) := by
    refine ev_forall hM1 (fun j y => (1 + ε j) • R y ∈ KK C (ε j)) fun y x h1 h2 h3 => ?_
    have hx : x ∈ LimS M := mem_LimS h1 h2
    have hx1 : ‖x‖ ≤ 1 := by simpa using LimS_subset isClosed_closedBall hM1 hx
    have hx2 : 1 ≤ ‖x‖ := by
      have ht : Tendsto (fun j => (1 + ε j) * ‖y j‖) (hyperfilter ℕ) (𝓝 (1 * ‖x‖)) :=
        hε1.mul h2.norm
      rw [one_mul] at ht
      refine ge_of_tendsto ht (h3.mono fun j hj => ?_)
      by_contra hcon
      refine hj (subset_convexHull ℝ _ (Or.inl ?_))
      rw [mem_closedBall_zero_iff, norm_smul, LinearIsometryEquiv.norm_map,
        Real.norm_of_nonneg (by linarith [hε j])]
      exact (not_le.1 hcon).le
    have hRx := hR1 x ⟨hx, by simpa using le_antisymm hx1 hx2⟩
    have ht : Tendsto (fun j => R (y j)) (hyperfilter ℕ) (𝓝 (R x)) :=
      (R.continuous.tendsto x).comp h2
    obtain ⟨j, ⟨j1, j2⟩, j3⟩ := ((h1.and h3).and (ht.eventually (hO.mem_nhds hRx))).exists
    refine j2 (subset_convexHull ℝ _ (Or.inr ⟨R (y j), hOC ⟨j3, ?_⟩, rfl⟩))
    simpa using hM1 j j1
  have ev2 : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ c ∈ C,
      ((1 + ε j) / √n) • R.symm c ∈ M j := by
    refine ev_forall (A := fun _ => C) (fun _ => hC)
      (fun j c => ((1 + ε j) / √n) • R.symm c ∈ M j) fun c x h1 h2 h3 => ?_
    have hxC : x ∈ C := hCc.mem_of_tendsto h2 h1
    have : ∀ j, ∃ u, (¬ ((1 + ε j) / √n) • R.symm (c j) ∈ M j) →
        u ∈ pol (M j) ∧ 1 / √n < ⟪((1 + ε j) / √n) • R.symm (c j), u⟫ := by
      intro j
      by_cases hj : ((1 + ε j) / √n) • R.symm (c j) ∈ M j
      · exact ⟨0, fun h => absurd hj h⟩
      · obtain ⟨u, hu⟩ := (hM j).exists_pol hn hj
        exact ⟨u, fun _ => hu⟩
    choose u hu using this
    have h4 := h3.mono fun j hj => hu j hj
    obtain ⟨v, hv1, hv⟩ := exists_lim_seq (h4.mono fun j hj => hN1 j hj.1)
    have hvL : v ∈ LimS (fun j => pol (M j)) := mem_LimS (h4.mono fun j hj => hj.1) hv
    have h5 : 1 ≤ ⟪R.symm x, v⟫ := by
      have ht : Tendsto (fun j => (1 + ε j) * ⟪R.symm (c j), u j⟫) (hyperfilter ℕ)
          (𝓝 (1 * ⟪R.symm x, v⟫)) :=
        hε1.mul (((R.symm.continuous.tendsto x).comp h2).inner hv)
      rw [one_mul] at ht
      refine ge_of_tendsto ht (h4.mono fun j hj => ?_)
      have := hj.2
      rw [inner_smul_left, conj_trivial, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hsn]
        at this
      exact this.le
    have n1 : ‖R.symm x‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; simpa using hC hxC
    have n2 : ‖v‖ ≤ 1 := by simpa using hv1
    have h6 : ‖R.symm x - v‖ ^ 2 ≤ 0 := by
      rw [@norm_sub_sq_real]
      nlinarith [norm_nonneg (R.symm x), norm_nonneg v]
    have h7 : R.symm x = v := by
      have : ‖R.symm x - v‖ = 0 := by nlinarith [norm_nonneg (R.symm x - v)]
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    have h8 : ‖v‖ = 1 := by
      rw [h7, real_inner_self_eq_norm_sq] at h5
      nlinarith [norm_nonneg v]
    refine hR2 v ⟨hvL, by simpa using h8⟩ ?_
    rw [← h7, LinearIsometryEquiv.apply_symm_apply]
    exact hxC
  filter_upwards [ev1, ev2] with j e1 e2
  have hεj : 0 < 1 + ε j := by linarith [hε j]
  let S := R.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ (Euc n) (1 + ε j) hεj.ne')
  have hS : ∀ x, S x = (1 + ε j) • R x := fun x => rfl
  have hS' : ∀ k, (√n / (1 + ε j))⁻¹ • S.symm k = (1 / √n) • R.symm k := by
    intro k
    have : S.symm k = (1 + ε j)⁻¹ • R.symm k := by
      rw [LinearEquiv.symm_apply_eq, hS, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ hεj.ne', one_smul]
    rw [this, smul_smul]
    congr 1
    field_simp
  refine ⟨S, fun x hx => e1 x hx, fun k hk => ?_⟩
  rw [hS']
  have hsub : KK C (ε j) ⊆
      ((1 / √n) • (R.symm.toLinearEquiv : Euc n →ₗ[ℝ] Euc n)) ⁻¹' M j := by
    refine convexHull_min ?_ ((hM j).convex.linear_preimage _)
    rintro x (hx | ⟨x, hx, rfl⟩)
    · refine (hM j).sup ?_
      rw [mem_closedBall_zero_iff] at hx ⊢
      change ‖(1 / √n) • R.symm x‖ ≤ _
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity)]
      have : 0 < 1 / √(n : ℝ) := by positivity
      nlinarith
    · have := e2 x hx
      change (1 / √n) • R.symm ((1 + ε j) • x) ∈ M j
      rw [map_smul, smul_smul]
      convert this using 2
      ring
  exact hsub hk

/-- For every `n ≥ 2` there are a body `K` and a number `ρ < √n` such that every centrally
symmetric convex body has Banach-Mazur distance at most `ρ` from `K`. -/
theorem main (hn : 2 ≤ n) : ∃ K : Set (Euc n), IsSymBody K ∧ ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ < √n ∧
    ∀ L : Set (Euc n), IsSymBody L → dBM K L ≤ ENNReal.ofReal ρ := by
  have hn0 : 0 < n := by lia
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  obtain ⟨C, O, hCc, hC, hCs, hO, hOC, hcaps⟩ := exists_caps hn
  let ε : ℕ → ℝ := fun j => 1 / 3 * (1 / ((j : ℝ) + 1))
  have hε : ∀ j, 0 < ε j := fun j => by positivity
  have hε3 : ∀ j, ε j ≤ 1 / 3 := by
    intro j
    have : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    simp only [ε]; linarith
  have hε0 : Tendsto ε (hyperfilter ℕ) (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 3)
    rw [mul_zero] at this
    exact this.mono_left Nat.hyperfilter_le_atTop
  have hρ : ∀ j, 1 ≤ √n / (1 + ε j) := by
    intro j
    rw [le_div_iff₀ (by linarith [hε j]), one_mul]
    apply Real.le_sqrt_of_sq_le
    nlinarith [hε j, hε3 j]
  have hρ' : ∀ j, √n / (1 + ε j) < √n := fun j => div_lt_self hsn (by linarith [hε j])
  by_contra hcon
  have : ∀ j, ∃ L : Set (Euc n), IsSymBody L ∧
      ¬ dBM (KK C (ε j)) L ≤ ENNReal.ofReal (√n / (1 + ε j)) := by
    intro j
    by_contra h
    push Not at h
    exact hcon ⟨KK C (ε j), KK_body hCc hCs _, _, hρ j, hρ' j, h⟩
  choose L hL hLd using this
  choose a ha using fun j => exists_pos hn0 (hL j)
  have hev : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∃ T : Euc n ≃ₗ[ℝ] Euc n,
      (∀ x ∈ a j '' L j, T x ∈ KK C (ε j)) ∧
      (∀ k ∈ KK C (ε j), (√n / (1 + ε j))⁻¹ • T.symm k ∈ a j '' L j) := by
    by_cases hG : ∃ G, G ∈ convexHull ℝ (tens '' (LimS (fun j => a j '' L j) ∩ sphere 0 1)) ∧
      G ∈ convexHull ℝ (tens '' (LimS (fun j => pol (a j '' L j)) ∩ sphere 0 1))
    · have hgood : Good (LimS (fun j => a j '' L j) ∩ sphere 0 1)
          (LimS (fun j => pol (a j '' L j)) ∩ sphere 0 1) := by
        refine ⟨fun x hx => by simpa using hx.2, fun x hx => by simpa using hx.2,
          fun x hx t ht => ?_, hG⟩
        have h1 := LimS_inner (A := fun j => a j '' L j) (B := fun j => pol (a j '' L j))
          (c := 1 / √n) (fun j m hm u hu => hu m hm) hx.1 ht.1
        have h2 : ⟪x, t⟫ ^ 2 ≤ (1 / √n) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        rw [div_pow, one_pow, Real.sq_sqrt hn'.le, le_div_iff₀ hn'] at h2
        linarith
      obtain ⟨R, h1, h2⟩ := hcaps _ _ hgood
      exact case_good hn0 ha hC hCc.isClosed hO hOC hε hε0 R h1 h2
    · exact case_sep hn0 ha hC hε hε0 hG
  obtain ⟨j, T, h1, h2⟩ := hev.exists
  exact hLd j (dBM_le T (hρ j) h1 h2)

theorem solution : Statement := by
  intro n hn
  obtain ⟨K, hK, ρ, h1, h2, h3⟩ := main (n := n) (by lia)
  calc radius n ≤ ⨆ L : {L : Set (Euc n) // IsSymBody L}, dBM K L.1 :=
        iInf_le (fun K : {K : Set (Euc n) // IsSymBody K} =>
          ⨆ L : {L : Set (Euc n) // IsSymBody L}, dBM K.1 L.1) ⟨K, hK⟩
    _ ≤ ENNReal.ofReal ρ := iSup_le fun L => h3 L.1 L.2
    _ < ENNReal.ofReal √n := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h2

end Main

end Swarm
