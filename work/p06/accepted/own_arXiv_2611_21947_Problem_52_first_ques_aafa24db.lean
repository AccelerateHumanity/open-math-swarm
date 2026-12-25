import Mathlib

namespace Swarm

open Set Filter

/-- A convex body in `ℝⁿ`: a compact convex set with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- `BMLe K L μ`: there are an affine bijection `a` and a homothety `x ↦ t + μ x` of ratio `μ > 0`
with `L ⊆ a(K) ⊆ t + μ L` (the condition in Definition 1 of arXiv:2611.21947). -/
def BMLe {n : ℕ} (K L : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ a : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
    ∃ t : EuclideanSpace ℝ (Fin n), L ⊆ a '' K ∧ a '' K ⊆ (fun x => t + μ • x) '' L

/-- The Banach–Mazur distance `d_BM(K, L)` of Definition 1 of arXiv:2611.21947: the infimum of all
ratios `μ` with `L ⊆ a(K) ⊆ h_μ(L)`. It takes values in `[0, ∞]`, so that the infimum of the
empty set is `∞` and a bound `dBM K L ≤ D` with `D` finite is never true for a trivial reason. -/
noncomputable def dBM {n : ℕ} (K L : Set (EuclideanSpace ℝ (Fin n))) : ENNReal :=
  ⨅ (μ : ℝ) (_ : BMLe K L μ), ENNReal.ofReal μ

/-- The Euclidean unit ball `B` of `ℝⁿ`. -/
noncomputable def ball (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1

/-- The `k`-dimensional simplex `T^k = {y ∈ ℝᵏ : y ≥ 0, ∑ yᵢ ≤ 1}` (all `k`-dimensional simplices
are affinely equivalent, and `d_BM` is affine invariant). -/
def simplexT (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

/-- arXiv:2611.21947, Problem 52, first question, answered affirmatively: there is a sequence
`k_n → ∞` such that whenever `C ∈ Cⁿ` satisfies `d_BM(C, B) = Ω(n)`, there is a `k_n`-dimensional
affine image `C'` of `C` with `d_BM(C', T^{k_n}) = O(1)`. Explicitly: for every `α > 0` there is a
constant `D` such that for all `n` and all convex bodies `C` in `ℝⁿ` with `d_BM(C, B) ≥ α n`, some
affine map `A : ℝⁿ → ℝ^{k_n}` maps `C` onto a convex body of `ℝ^{k_n}` with
`d_BM(A(C), T^{k_n}) ≤ D`. -/
def Statement : Prop :=
  ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    ∀ α : ℝ, 0 < α → ∃ D : ℝ, ∀ n : ℕ, ∀ C : Set (EuclideanSpace ℝ (Fin n)),
      IsConvexBody C → ENNReal.ofReal (α * n) ≤ dBM C (ball n) →
      ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (k n)),
        IsConvexBody (A '' C) ∧ dBM (A '' C) (simplexT (k n)) ≤ ENNReal.ofReal D


/-- Greedy independent sets in a digraph with bounded out-degree. -/
lemma indep_set {ι : Type*} [DecidableEq ι] (r : ι → ι → Prop) [DecidableRel r] (D : ℕ) :
    ∀ (k : ℕ) (J : Finset ι), (∀ j ∈ J, (J.filter (fun l => r j l)).card ≤ D) →
      k * (2 * D + 1) ≤ J.card →
      ∃ S ⊆ J, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ r i j := by
  intro k
  induction k with
  | zero => intro J _ _; exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro J hJ hc
    have hne : J.Nonempty := by
      rw [← Finset.card_pos]
      have : 0 < (k+1) * (2*D+1) := by positivity
      omega
    have hsum : ∑ v ∈ J, (J.filter (fun x => r x v)).card ≤ ∑ v ∈ J, D := by
      have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := J) (t := J) r
      unfold Finset.bipartiteAbove Finset.bipartiteBelow at h
      rw [← h]
      exact Finset.sum_le_sum hJ
    obtain ⟨v, hv, hvD⟩ := Finset.exists_le_of_sum_le hne hsum
    set J' := J.filter (fun x => x ≠ v ∧ ¬ r v x ∧ ¬ r x v) with hJ'
    have hsub : J ⊆ J' ∪ ({v} ∪ (J.filter (fun x => r v x) ∪ J.filter (fun x => r x v))) := by
      intro x hx
      simp only [hJ', Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      tauto
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le J' ({v} ∪ (J.filter (fun x => r v x) ∪ J.filter (fun x => r x v)))
    have h3 := Finset.card_union_le {v} (J.filter (fun x => r v x) ∪ J.filter (fun x => r x v))
    have h4 := Finset.card_union_le (J.filter (fun x => r v x)) (J.filter (fun x => r x v))
    have h5 := hJ v hv
    rw [Finset.card_singleton] at h3
    have h6 : (k+1) * (2*D+1) = k * (2*D+1) + (2*D+1) := by ring
    have hJ's : J' ⊆ J := Finset.filter_subset _ _
    obtain ⟨S, hS, hSc, hSi⟩ := ih J' (fun j hj =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hJ's)).trans (hJ j (hJ's hj))) (by omega)
    have hvS : v ∉ S := fun h => by
      have := hS h
      simp [hJ'] at this
    refine ⟨insert v S, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | h
      · exact hv
      · exact hJ's (hS h)
    · rw [Finset.card_insert_of_notMem hvS, hSc]
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rcases Finset.mem_insert.1 hj with rfl | hj'
        · exact absurd rfl hij
        · exact (Finset.mem_filter.1 (hS hj')).2.2.1
      · rcases Finset.mem_insert.1 hj with rfl | hj'
        · exact (Finset.mem_filter.1 (hS hi')).2.2.2
        · exact hSi i hi' j hj' hij

/-- A priori bounds for a diagonally dominant linear system. -/
lemma apriori {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (w z : Fin k → ℝ) (h : M.mulVec w = z)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (hd : ∀ j, c ≤ M j j)
    (ho : ∀ j l, j ≠ l → |M j l| ≤ τ) (hk : k * τ ≤ c / 2) :
    c * ∑ i, |w i| ≤ 2 * ∑ i, |z i| ∧
    ∀ j, -(|min (z j) 0| + τ * ∑ i, |w i|) ≤ c * w j := by
  have key : ∀ j, |M j j * w j - z j| ≤ τ * ∑ i, |w i| := by
    intro j
    have e : z j = M j j * w j + ∑ l ∈ Finset.univ.erase j, M j l * w l := by
      rw [← h, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [e, show M j j * w j - (M j j * w j + ∑ l ∈ Finset.univ.erase j, M j l * w l)
      = - ∑ l ∈ Finset.univ.erase j, M j l * w l by ring, abs_neg]
    calc _ ≤ ∑ l ∈ Finset.univ.erase j, |M j l * w l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.univ.erase j, τ * |w l| := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ho j l (Finset.ne_of_mem_erase hl).symm) (abs_nonneg _)
      _ = τ * ∑ l ∈ Finset.univ.erase j, |w l| := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)) hτ
  have hW : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · have h1 : ∀ j, c * |w j| ≤ |z j| + τ * ∑ i, |w i| := by
      intro j
      have h2 : c * |w j| ≤ |M j j * w j| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hd j).trans (le_abs_self _)) (abs_nonneg _)
      have h3 := abs_sub_abs_le_abs_sub (M j j * w j) (z j)
      linarith [key j]
    have h4 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 := mul_le_mul_of_nonneg_right hk hW
    nlinarith
  · intro j
    have h0 : 0 ≤ τ * ∑ i, |w i| := mul_nonneg hτ hW
    rcases le_total 0 (w j) with hw | hw
    · have := mul_nonneg hc.le hw
      linarith [abs_nonneg (min (z j) 0)]
    · have h2 : M j j * w j ≤ c * w j := mul_le_mul_of_nonpos_right (hd j) hw
      have h3 := (abs_le.1 (key j)).1
      have h4 : -|min (z j) 0| ≤ z j := (neg_abs_le _).trans (min_le_left _ _)
      linarith


/-- Contact data: if no point is a centre of asymmetry `s`, Helly's theorem and separation give
at most `dim + 1` affine functionals. -/
lemma contact {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (hC : Convex ℝ C) (hK : IsCompact C)
    (hne : C.Nonempty) (s : ℝ) (hs : 0 < s)
    (hno : ¬ ∃ c, ∀ x ∈ C, c + s⁻¹ • (c - x) ∈ C) :
    ∃ (I : Finset C) (g : I → EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ),
      I.card ≤ n + 1 ∧ (∀ i, ∀ y ∈ C, 0 ≤ g i y) ∧ (∀ y, ∑ i, g i y = 1) ∧
      1 + s < ∑ i, g i (i.1 : EuclideanSpace ℝ (Fin n)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let F : C → Set E := fun x => (fun y => s • y + (x : E)) '' C
  have hFc : ∀ x, Convex ℝ (F x) := by
    intro x
    have := (hC.smul s).translate (x : E)
    convert this using 1
    ext z
    simp only [F, Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨s • y, ⟨y, hy, rfl⟩, add_comm _ _⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, add_comm _ _⟩
  have hFk : ∀ x, IsCompact (F x) := fun x => hK.image (by fun_prop)
  have h1 : ∃ I : Finset C, I.card ≤ n + 1 ∧ ¬ (⋂ i ∈ I, F i).Nonempty := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ) hFc hFk (fun I hI => by
      apply hcon I
      have h : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
      rw [h] at hI; exact hI)
    apply hno
    refine ⟨(1 + s)⁻¹ • c, fun x hx => ?_⟩
    obtain ⟨y, hy, hyc⟩ := Set.mem_iInter.1 hc ⟨x, hx⟩
    have : (1 + s)⁻¹ • c + s⁻¹ • ((1 + s)⁻¹ • c - x) = y := by
      have hyc' : s • y + x = c := hyc
      rw [← hyc']
      have h1s : (1 + s) ≠ 0 := by positivity
      match_scalars <;> field_simp <;> ring
    rw [this]; exact hy
  obtain ⟨I, hI, hemp⟩ := h1
  -- separation in the product
  let K : Set (I → E) := Set.pi Set.univ (fun i => F i.1)
  let Δ : Submodule ℝ (I → E) := LinearMap.range (LinearMap.pi (fun _ : I => LinearMap.id (R := ℝ) (M := E)))
  have hdisj : Disjoint K (Δ : Set (I → E)) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨c, rfl⟩
    apply hemp
    refine ⟨c, Set.mem_iInter₂.2 fun i hi => ?_⟩
    exact hz ⟨i, hi⟩ (Set.mem_univ _)
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (convex_pi (fun i _ => hFc i.1)) (isCompact_univ_pi (fun i : I => hFk i.1))
    Δ.convex Δ.isClosed_of_finiteDimensional hdisj
  have hf0 : ∀ b ∈ Δ, f b = 0 := by
    intro b hb
    by_contra hne0
    have := hfv (((v - 1) / f b) • b) (Δ.smul_mem _ hb)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne0] at this
    linarith
  have hv0 : v < 0 := by simpa using hfv 0 Δ.zero_mem
  let φ : I → E →L[ℝ] ℝ := fun i => f.comp (ContinuousLinearMap.single ℝ (fun _ : I => E) i)
  have hφ : ∀ z : I → E, f z = ∑ i, φ i (z i) := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    rfl
  have hφ0 : ∀ y : E, ∑ i, φ i y = 0 := by
    intro y
    rw [← hφ (fun _ => y)]
    exact hf0 _ ⟨y, rfl⟩
  have hmax : ∀ i, ∃ y ∈ C, ∀ y' ∈ C, φ i y' ≤ φ i y := fun i =>
    let ⟨y, hy, h⟩ := hK.exists_isMaxOn hne (φ i).continuous.continuousOn
    ⟨y, hy, fun y' hy' => h hy'⟩
  choose m hmC hm using hmax
  set H := ∑ i, φ i (m i) with hH
  have hsep : ∑ i, φ i (i.1 : E) + s * H < 0 := by
    have := hfu (fun i => s • m i + (i.1 : E)) (fun i _ => ⟨m i, hmC i, rfl⟩)
    rw [hφ] at this
    simp only [map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    linarith
  obtain ⟨y0, hy0⟩ := hne
  have hH0 : 0 ≤ H := by
    rw [← hφ0 y0]; exact Finset.sum_le_sum fun i _ => hm i y0 hy0
  have hHpos : 0 < H := by
    rcases hH0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : ∀ i ∈ Finset.univ, φ i (m i) - φ i y0 = 0 := by
        rw [← Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hm i y0 hy0)),
          Finset.sum_sub_distrib, hφ0, ← hH, ← h, sub_zero]
      have h3 : ∀ y ∈ C, ∀ i, φ i y = φ i (m i) := by
        intro y hy i
        have h2 : ∀ i ∈ Finset.univ, φ i (m i) - φ i y = 0 := by
          rw [← Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hm i y hy)),
            Finset.sum_sub_distrib, hφ0, ← hH, ← h, sub_zero]
        linarith [h2 i (Finset.mem_univ i)]
      have h4 : ∑ i, φ i (i.1 : E) = H :=
        Finset.sum_congr rfl fun i _ => h3 _ i.1.2 i
      rw [h4, ← h] at hsep
      simp at hsep
  refine ⟨I, fun i => H⁻¹ • (AffineMap.const ℝ E (φ i (m i)) - (φ i).toLinearMap.toAffineMap),
    hI, ?_, ?_, ?_⟩
  · intro i y hy
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hH0) (sub_nonneg.2 (hm i y hy))
  · intro y
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    have : ∑ i, (φ i).toLinearMap.toAffineMap y = 0 := hφ0 y
    rw [this]
    change H⁻¹ * (H - 0) = 1
    rw [sub_zero]
    exact inv_mul_cancel₀ hHpos.ne'
  · simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    have : ∑ i : I, (φ i).toLinearMap.toAffineMap (i.1 : E) = ∑ i, φ i (i.1 : E) := rfl
    rw [this]
    change 1 + s < H⁻¹ * (H - _)
    rw [← div_eq_inv_mul, lt_div_iff₀ hHpos]
    linarith


/-- Existence of a minimal circumscribed ellipsoid, in affine-map form. -/
lemma loewner {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hi : (interior K).Nonempty) :
    ∃ a : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ x ∈ K, ‖a x‖ ≤ 1) ∧
      ∀ (N : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ K, ‖N (a x) + w‖ ≤ 1) → |LinearMap.det N| ≤ 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set ((E →L[ℝ] E) × E) := {p | ∀ x ∈ K, ‖p.1 x + p.2‖ ≤ 1}
  obtain ⟨p, hp⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have hballK : Metric.ball p r ⊆ K := hball.trans interior_subset
  have hpK : p ∈ K := interior_subset hp
  have hSclosed : IsClosed S := by
    have : S = ⋂ x ∈ K, {p : (E →L[ℝ] E) × E | ‖p.1 x + p.2‖ ≤ 1} := by
      ext; simp [S]
    rw [this]
    refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
    fun_prop
  have hop : ∀ q ∈ S, ‖q.1‖ ≤ 4 / r := by
    intro q hq
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hmem : p + (r / (2 * ‖w‖)) • w ∈ K := by
      apply hballK
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      linarith
    have h1 := hq _ hmem
    have h2 := hq _ hpK
    have h3 : (r / (2 * ‖w‖)) • q.1 w = (q.1 (p + (r / (2 * ‖w‖)) • w) + q.2) - (q.1 p + q.2) := by
      rw [map_add, map_smul]; abel
    have h4 : (r / (2 * ‖w‖)) * ‖q.1 w‖ ≤ 2 := by
      have := norm_sub_le (q.1 (p + (r / (2 * ‖w‖)) • w) + q.2) (q.1 p + q.2)
      rw [← h3, norm_smul, Real.norm_of_nonneg (by positivity)] at this
      linarith
    have h5 : ‖q.1 w‖ = (2 * ‖w‖ / r) * ((r / (2 * ‖w‖)) * ‖q.1 w‖) := by
      field_simp
    rw [h5]
    calc _ ≤ (2 * ‖w‖ / r) * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have hSbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : (E →L[ℝ] E) × E)) (r := 4 / r + (1 + 4 / r * ‖p‖))).subset ?_
    intro q hq
    have h1 := hop q hq
    have h2 : ‖q.2‖ ≤ 1 + 4 / r * ‖p‖ := by
      have h3 : q.2 = (q.1 p + q.2) - q.1 p := by abel
      have h4 := norm_sub_le (q.1 p + q.2) (q.1 p)
      rw [← h3] at h4
      have h5 := hq _ hpK
      have h6 := (q.1.le_opNorm p).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg p))
      linarith
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    have : 0 ≤ 4 / r := by positivity
    have : 0 ≤ 4 / r * ‖p‖ := by positivity
    exact max_le (by linarith) (by linarith)
  have hScpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
  have h0S : (0 : (E →L[ℝ] E) × E) ∈ S := by intro x _; simp
  have hcont : Continuous fun q : (E →L[ℝ] E) × E => |q.1.det| :=
    (ContinuousLinearMap.continuous_det.comp continuous_fst).abs
  obtain ⟨q, hqS, hqmax⟩ := hScpt.exists_isMaxOn ⟨0, h0S⟩ hcont.continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hRpos : 0 ≤ R := (norm_nonneg p).trans (hR p hpK)
  have hdet : 0 < |q.1.det| := by
    have hmem : (((R + 1)⁻¹ • ContinuousLinearMap.id ℝ E, 0) : (E →L[ℝ] E) × E) ∈ S := by
      intro x hx
      simp only [add_zero, smul_apply, ContinuousLinearMap.id_apply]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith [hR x hx]
    refine lt_of_lt_of_le ?_ (hqmax hmem)
    have hd : ((R + 1)⁻¹ • ContinuousLinearMap.id ℝ E).det = ((R + 1)⁻¹) ^ Module.finrank ℝ E := by
      change LinearMap.det ((R + 1)⁻¹ • (LinearMap.id : E →ₗ[ℝ] E)) = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    simp only [hd]
    positivity
  have hdet0 : LinearMap.det (q.1 : E →ₗ[ℝ] E) ≠ 0 := abs_pos.1 hdet
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofIsUnitDet (f := (q.1 : E →ₗ[ℝ] E)) (v := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (v' := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (by
      rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hdet0)
  have he : ∀ x, e x = q.1 x := fun x => rfl
  let a : E ≃ᵃ[ℝ] E := e.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E q.2)
  have ha : ∀ x, a x = q.1 x + q.2 := fun x => by
    change q.2 + e x = _
    rw [he, add_comm]
  refine ⟨a, fun x hx => by rw [ha]; exact hqS x hx, fun N w hN => ?_⟩
  have hmem : (((LinearMap.toContinuousLinearMap N).comp q.1, N q.2 + w) : (E →L[ℝ] E) × E) ∈ S := by
    intro x hx
    have := hN x hx
    rw [ha, map_add, add_assoc] at this
    exact this
  have h := hqmax hmem
  have h2 : ((LinearMap.toContinuousLinearMap N).comp q.1).det = LinearMap.det N * q.1.det := by
    change LinearMap.det (N ∘ₗ (q.1 : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_comp]
  simp only [mem_ofPred_eq, h2, abs_mul] at h
  exact le_of_mul_le_mul_right (by simpa using h) hdet

lemma limit_ineq {n : ℕ} {p W : ℝ} (hW : 0 ≤ W)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < 1 + ε * p → 1 + ε ≤ (1 + ε * p + ε ^ 2 * W) ^ n) :
    1 ≤ n * p := by
  by_contra hcon
  push Not at hcon
  set δ := 1 - n * p with hδ
  have hδ0 : 0 < δ := by linarith
  set ε := min (1 / (1 + |p|)) (δ / (2 * (1 + n * W))) / 2 with hε
  have hq1 : 0 < 1 + |p| := by positivity
  have hq2 : 0 < 1 + n * W := by positivity
  have h0 : 0 < min (1 / (1 + |p|)) (δ / (2 * (1 + n * W))) := lt_min (by positivity) (by positivity)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / (1 + |p|) := by
    have := min_le_left (1 / (1 + |p|)) (δ / (2 * (1 + n * W))); linarith
  have hε2 : ε < δ / (2 * (1 + n * W)) := by
    have := min_le_right (1 / (1 + |p|)) (δ / (2 * (1 + n * W))); linarith
  rw [lt_div_iff₀ hq1] at hε1
  rw [lt_div_iff₀ (by positivity)] at hε2
  have h3 : ε ≤ 1 := by nlinarith [abs_nonneg p]
  have h4 : 0 < 1 + ε * p := by nlinarith [neg_abs_le p]
  have h5 := h ε hε0 h3 h4
  have h6 : (1 + ε * p + ε ^ 2 * W) ^ n ≤ Real.exp (n * (ε * p + ε ^ 2 * W)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε * p + ε ^ 2 * W)]) _
  have h7 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + ε by linarith)
  have h8 : Real.log (1 + ε) ≤ n * (ε * p + ε ^ 2 * W) := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact h5.trans h6
  have h9 : ε - ε ^ 2 ≤ 1 - (1 + ε)⁻¹ := by
    have : 1 - (1 + ε)⁻¹ - (ε - ε ^ 2) = ε ^ 3 / (1 + ε) := by field_simp; ring
    have h : 0 ≤ ε ^ 3 / (1 + ε) := by positivity
    linarith
  have h10 : ε * (δ - ε * (1 + n * W)) ≤ 0 := by rw [hδ]; nlinarith
  have h11 : 0 < δ - ε * (1 + n * W) := by nlinarith
  linarith [mul_pos hε0 h11]

/-- In Löwner position the product of the two support values in any direction is `≥ 1/n`. -/
lemma width {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hB : ∀ x ∈ K, ‖x‖ ≤ 1)
    (hN : ∀ (N : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ K, ‖N x + w‖ ≤ 1) → |LinearMap.det N| ≤ 1)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (h g : ℝ)
    (hh : ∀ x ∈ K, inner ℝ u x ≤ h) (hg : ∀ x ∈ K, -g ≤ inner ℝ u x) :
    1 ≤ n * (h * g) := by
  apply limit_ineq (W := (h - g) ^ 2 / 4) (by positivity)
  intro ε hε0 hε1 hpos
  set Q := 1 + ε * (h * g) + ε ^ 2 * ((h - g) ^ 2 / 4) / (1 + ε) with hQ
  have h1ε : 0 < 1 + ε := by linarith
  have hQpos : 0 < Q := by
    have : 0 ≤ ε ^ 2 * ((h - g) ^ 2 / 4) / (1 + ε) := by positivity
    linarith
  have hQle : Q ≤ 1 + ε * (h * g) + ε ^ 2 * ((h - g) ^ 2 / 4) := by
    have : ε ^ 2 * ((h - g) ^ 2 / 4) / (1 + ε) ≤ ε ^ 2 * ((h - g) ^ 2 / 4) :=
      div_le_self (by positivity) (by linarith)
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ hQpos.le hQle n)
  set β := Real.sqrt (1 + ε) with hβ
  have hβ2 : β ^ 2 = 1 + ε := Real.sq_sqrt h1ε.le
  have hβ0 : 0 < β := Real.sqrt_pos.2 h1ε
  set ρ := Real.sqrt Q with hρ
  have hρ2 : ρ ^ 2 = Q := Real.sq_sqrt hQpos.le
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hQpos
  set τ := ε * (h - g) / (2 * (1 + ε)) with hτ
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := ((β - 1) • innerSL ℝ u : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap
  have hf : ∀ x, f x = (β - 1) * inner ℝ u x := fun x => rfl
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hdet : LinearMap.det (ρ⁻¹ • LinearMap.transvection f u) = (ρ⁻¹) ^ n * β := by
    rw [LinearMap.det_smul, LinearMap.transvection.det, hf, huu, finrank_euclideanSpace_fin]
    ring
  have key := hN (ρ⁻¹ • LinearMap.transvection f u) (-(ρ⁻¹ * (β * τ)) • u) (by
    intro x hx
    set t : ℝ := inner ℝ u x with ht
    have e1 : (ρ⁻¹ • LinearMap.transvection f u) x + (-(ρ⁻¹ * (β * τ)) • u)
        = ρ⁻¹ • (x + ((β - 1) * t - β * τ) • u) := by
      rw [LinearMap.smul_apply, LinearMap.transvection.apply, hf, ← ht]
      module
    have e2 : ‖x + ((β - 1) * t - β * τ) • u‖ ^ 2
        = ‖x‖ ^ 2 + 2 * ((β - 1) * t - β * τ) * t + ((β - 1) * t - β * τ) ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm, ← ht, norm_smul, hu,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have e3 : ‖x + ((β - 1) * t - β * τ) • u‖ ^ 2 ≤ ρ ^ 2 := by
      rw [e2, hρ2]
      have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [hB x hx, norm_nonneg x]
      have h4 : 0 ≤ (h - t) * (t + g) := mul_nonneg (by linarith [hh x hx]) (by linarith [hg x hx])
      have h5 : 2 * ((β - 1) * t - β * τ) * t + ((β - 1) * t - β * τ) ^ 2
          = β ^ 2 * (t - τ) ^ 2 - t ^ 2 := by ring
      have h6 : (1 + ε) * (t - τ) ^ 2 - t ^ 2 =
          ε * (h * g) + ε ^ 2 * ((h - g) ^ 2 / 4) / (1 + ε) - ε * ((h - t) * (t + g)) := by
        rw [hτ]; field_simp; ring
      have h7 := mul_nonneg hε0.le h4
      rw [add_assoc, h5, hβ2, h6, hQ]
      linarith
    rw [e1, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hρ0, mul_one]
    exact le_of_sq_le_sq e3 hρ0.le)
  rw [hdet, abs_of_nonneg (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at key
  calc 1 + ε = β ^ 2 := hβ2.symm
    _ ≤ (ρ ^ n) ^ 2 := pow_le_pow_left₀ hβ0.le key 2
    _ = Q ^ n := by rw [← hρ2]; ring

/-- A ball lies in a compact convex set if the support functions are ordered. -/
lemma ball_subset {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hc : Convex ℝ K) (hK : IsCompact K)
    (hne : K.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (h : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ∃ y ∈ K, inner ℝ u z + r ≤ inner ℝ u y) :
    Metric.closedBall z r ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_closed_point hc hK.isClosed hxK
  set v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f with hv
  have hf : ∀ y, f y = inner ℝ v y := fun y => by
    rw [hv, InnerProductSpace.toDual_symm_apply]
  have hv0 : v ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := hne
    have := h1 y hy
    rw [hf, h0, inner_zero_left] at this
    rw [hf, h0, inner_zero_left] at h2
    linarith
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨y, hy, hyz⟩ := h (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne'])
  rw [real_inner_smul_left, real_inner_smul_left] at hyz
  have h3 : inner ℝ v z + ‖v‖ * r ≤ inner ℝ v y := by
    have := mul_le_mul_of_nonneg_left hyz hvn.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul, one_mul] at this
    exact this
  have h4 := h1 y hy
  rw [hf] at h4 h2
  have h5 : inner ℝ v (x - z) ≤ ‖v‖ * r :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (by
      rwa [Metric.mem_closedBall, dist_eq_norm] at hx) hvn.le)
  rw [inner_sub_right] at h5
  linarith

lemma simplexT_interior (k : ℕ) : (interior (simplexT k)).Nonempty := by
  have ho : IsOpen {y : EuclideanSpace ℝ (Fin k) | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} := by
    have : {y : EuclideanSpace ℝ (Fin k) | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}
        = (⋂ i, {y | 0 < y i}) ∩ {y | ∑ i, y i < 1} := by ext; simp
    rw [this]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  refine ⟨WithLp.toLp 2 (fun _ => 1 / ((k : ℝ) + 1)), interior_maximal ?_ ho ⟨?_, ?_⟩⟩
  · exact fun y hy => ⟨fun i => (hy.1 i).le, hy.2.le⟩
  · intro i; change 0 < 1 / ((k : ℝ) + 1); positivity
  · change ∑ _i : Fin k, 1 / ((k : ℝ) + 1) < 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_lt_one (by positivity)]
    linarith

/-- If an affine image contains `T` and lies in a homothet of ratio `D`, we are done. -/
lemma finish {n k : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsConvexBody C)
    (A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)) (D t : ℝ) (hD : 0 < D)
    (h1 : simplexT k ⊆ A '' C)
    (h2 : ∀ x ∈ C, (∀ i, t ≤ A x i) ∧ ∑ i, (A x i - t) ≤ D) :
    IsConvexBody (A '' C) ∧ dBM (A '' C) (simplexT k) ≤ ENNReal.ofReal D := by
  refine ⟨⟨hC.1.affine_image A, hC.2.1.image A.continuous_of_finiteDimensional,
    (simplexT_interior k).mono (interior_mono h1)⟩, ?_⟩
  refine iInf₂_le D ⟨hD, AffineEquiv.refl ℝ _, WithLp.toLp 2 (fun _ => t), ?_, ?_⟩
  · intro y hy; exact ⟨y, h1 hy, rfl⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨h3, h4⟩ := h2 x hx
    refine ⟨WithLp.toLp 2 (fun i => D⁻¹ * (A x i - t)), ⟨fun i => ?_, ?_⟩, ?_⟩
    · exact mul_nonneg (inv_nonneg.2 hD.le) (sub_nonneg.2 (h3 i))
    · change ∑ i, D⁻¹ * (A x i - t) ≤ 1
      rw [← Finset.mul_sum, inv_mul_le_iff₀ hD, mul_one]; exact h4
    · ext i
      change t + D * (D⁻¹ * (A x i - t)) = A x i
      rw [← mul_assoc, mul_inv_cancel₀ hD.ne']; ring

/-- `T` is the convex hull of `0` and the unit vectors, in the form needed here. -/
lemma simplexT_subset {k : ℕ} (K : Set (EuclideanSpace ℝ (Fin k))) (hK : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ K)
    (h : ∀ j, EuclideanSpace.single j (1 : ℝ) ∈ K) : simplexT k ⊆ K := by
  intro y hy
  have h3 : y = ∑ o : Option (Fin k), (o.elim (1 - ∑ i, y i) (fun i => y i)) •
      (o.elim (0 : EuclideanSpace ℝ (Fin k)) (fun i => EuclideanSpace.single i (1 : ℝ))) := by
    rw [Fintype.sum_option]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h3]
  refine hK.sum_mem ?_ ?_ ?_
  · rintro (_ | i) _
    · simpa using hy.2
    · exact hy.1 i
  · rw [Fintype.sum_option]; simp
  · rintro (_ | i) _
    · exact h0
    · exact h i

/-- Nearly diagonal data give an affine image close to the simplex. -/
lemma simplex_image {n k : ℕ} (hk : 0 < k) (C : Set (EuclideanSpace ℝ (Fin n)))
    (hC : IsConvexBody C) (g : Fin k → EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (x0 : EuclideanSpace ℝ (Fin n))
    (hx : ∀ j, x j ∈ C) (hx0 : x0 ∈ C) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hg0 : ∀ l, ∀ y ∈ C, 0 ≤ g l y) (hg1 : ∀ y ∈ C, ∑ l, g l y ≤ 1)
    (hd : ∀ l, c ≤ g l (x l)) (ho : ∀ l j, l ≠ j → g l (x j) ≤ c / (4 * k))
    (ho0 : ∀ l, g l x0 ≤ c / (4 * k)) :
    ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k),
      IsConvexBody (A '' C) ∧ dBM (A '' C) (simplexT k) ≤ ENNReal.ofReal (13 / c) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set τ := c / (4 * k) with hτ
  have hτ0 : 0 < τ := by positivity
  have hkτ : k * τ = c / 4 := by rw [hτ]; field_simp
  have hτc : τ ≤ c / 4 := by rw [← hkτ]; nlinarith
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun l j => g l (x j) - g l x0
  have hMd : ∀ j, c / 2 ≤ M j j := fun j => by
    change c / 2 ≤ g j (x j) - g j x0
    linarith [hd j, ho0 j]
  have hMo : ∀ l j, l ≠ j → |M l j| ≤ τ := fun l j hlj => by
    change |g l (x j) - g l x0| ≤ τ
    rw [abs_le]
    constructor <;> linarith [ho l j hlj, ho0 l, hg0 l _ (hx j), hg0 l _ hx0]
  have hkτ' : k * τ ≤ (c / 2) / 2 := by linarith
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h := (apriori M w 0 hw (by positivity) hτ0.le hMd hMo hkτ').1
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at h
    have hs : ∑ i, |w i| = 0 := le_antisymm (by
      by_contra hcon
      push Not at hcon
      nlinarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    funext i
    exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hs i
      (Finset.mem_univ i))
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofInjectiveEndo M.mulVecLin hinj
  have he : ∀ w, e w = M.mulVec w := fun w => rfl
  let L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ e.symm.toLinearMap
  let A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    L.toAffineMap.comp (AffineMap.pi g - AffineMap.const ℝ _ (fun l => g l x0))
  have hA : ∀ y, A y = WithLp.toLp 2 (e.symm (fun l => g l y - g l x0)) := fun y => rfl
  refine ⟨A, finish C hC A (13 / c) (-(5 / (k * c))) (by positivity) ?_ ?_⟩
  · apply simplexT_subset _ (hC.1.affine_image A)
    · refine ⟨x0, hx0, ?_⟩
      rw [hA]
      have : (fun l => g l x0 - g l x0) = (0 : Fin k → ℝ) := by funext l; simp
      rw [this, map_zero]; rfl
    · intro j
      refine ⟨x j, hx j, ?_⟩
      rw [hA]
      have : (fun l => g l (x j) - g l x0) = e (Pi.single j 1) := by
        rw [he, Matrix.mulVec_single_one]; rfl
      rw [this, e.symm_apply_apply]; rfl
  · intro y hy
    set w := e.symm (fun l => g l y - g l x0) with hw
    have hMw : M.mulVec w = fun l => g l y - g l x0 := by
      rw [← he, hw, e.apply_symm_apply]
    obtain ⟨h1, h2⟩ := apriori M w _ hMw (by positivity) hτ0.le hMd hMo hkτ'
    have hz : ∑ l, |g l y - g l x0| ≤ 2 := by
      calc _ ≤ ∑ l, (g l y + g l x0) := Finset.sum_le_sum fun l _ => by
            rw [abs_le]; constructor <;> linarith [hg0 l y hy, hg0 l x0 hx0]
        _ ≤ 2 := by rw [Finset.sum_add_distrib]; linarith [hg1 y hy, hg1 x0 hx0]
    have hW : ∑ i, |w i| ≤ 8 / c := by
      rw [le_div_iff₀ hc]; linarith
    have hAi : ∀ i, A y i = w i := fun i => rfl
    simp only [hAi]
    constructor
    · intro j
      have h3 := h2 j
      have h4 : |min (g j y - g j x0) 0| ≤ τ := by
        rw [abs_of_nonpos (min_le_right _ _), neg_le]
        exact le_min (by linarith [hg0 j y hy, ho0 j]) (by linarith)
      have h5 : τ * ∑ i, |w i| ≤ τ * (8 / c) := mul_le_mul_of_nonneg_left hW hτ0.le
      have h6 : -(τ + τ * (8 / c)) ≤ c / 2 * w j := by linarith
      have h7 : τ + τ * (8 / c) ≤ c / 2 * (5 / (k * c)) := by
        have e1 : τ + τ * (8 / c) = (c + 8) / (4 * k) := by rw [hτ]; field_simp
        have e2 : c / 2 * (5 / (k * c)) = 10 / (4 * k) := by field_simp; norm_num
        rw [e1, e2]; gcongr; linarith
      have h8 : c / 2 * (-(5 / (k * c))) ≤ c / 2 * w j := by linarith
      exact le_of_mul_le_mul_left h8 (by positivity)
    · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : ∑ i, w i ≤ ∑ i, |w i| := Finset.sum_le_sum fun i _ => le_abs_self _
      have h4 : (k : ℝ) * -(5 / (k * c)) = -(5 / c) := by field_simp
      have h5 : (13 : ℝ) / c = 8 / c + 5 / c := by ring
      rw [h4, h5]; linarith

/-- The bound `d_BM(C, B) ≤ √(n s)` for a body of asymmetry at most `s`. -/
lemma dist_ball {n : ℕ} (hn : 0 < n) (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsConvexBody C)
    (s : ℝ) (hs : 1 ≤ s) (c : EuclideanSpace ℝ (Fin n)) (hc : ∀ x ∈ C, c + s⁻¹ • (c - x) ∈ C) :
    BMLe C (ball n) (Real.sqrt (n * s)) := by
  have hs0 : 0 < s := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a, ha1, ha2⟩ := loewner C hC.2.1 hC.2.2
  have hCne : C.Nonempty := hC.2.2.mono interior_subset
  set K := a '' C with hKdef
  have hKc : Convex ℝ K := hC.1.affine_image a.toAffineMap
  have hKk : IsCompact K := hC.2.1.image a.toAffineMap.continuous_of_finiteDimensional
  have hKne : K.Nonempty := hCne.image _
  have hK1 : ∀ y ∈ K, ‖y‖ ≤ 1 := by rintro _ ⟨x, hx, rfl⟩; exact ha1 x hx
  have hKc' : ∀ y ∈ K, a c + s⁻¹ • (a c - y) ∈ K := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, hc x hx, ?_⟩
    have e1 : c + s⁻¹ • (c - x) = AffineMap.lineMap x c (1 + s⁻¹) := by
      rw [AffineMap.lineMap_apply_module']; module
    have e2 := a.toAffineMap.apply_lineMap x c (1 + s⁻¹)
    rw [e1]
    refine e2.trans ?_
    rw [AffineMap.lineMap_apply_module']
    change (1 + s⁻¹) • (a c - a x) + a x = _
    module
  set m := Real.sqrt (n * s) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm2 : m ^ 2 = n * s := Real.sq_sqrt (by positivity)
  set ρ := (1 + s) / (2 * s) with hρ
  have hsub : Metric.closedBall (ρ • a c) m⁻¹ ⊆ K := by
    apply ball_subset K hKc hKk hKne
    intro u hu
    have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => (inner ℝ u y : ℝ)) K := by fun_prop
    obtain ⟨y1, hy1, hmax⟩ := hKk.exists_isMaxOn hKne hcont
    obtain ⟨y2, hy2, hmin⟩ := hKk.exists_isMinOn hKne hcont
    refine ⟨y1, hy1, ?_⟩
    set h : ℝ := inner ℝ u y1 with hh
    set g : ℝ := -inner ℝ u y2 with hg
    have hw := width K hK1 (fun N w hN => ha2 N w fun x hx => hN _ ⟨x, hx, rfl⟩) u hu h g
      (fun x hx => hmax hx) (fun x hx => by rw [hg, neg_neg]; exact hmin hx)
    set γ : ℝ := inner ℝ u (a c) with hγ
    have h1 : γ + s⁻¹ * (γ + g) ≤ h := by
      have h2 : inner ℝ u (a c + s⁻¹ • (a c - y2)) ≤ h := hmax (hKc' y2 hy2)
      rw [inner_add_right, inner_smul_right, inner_sub_right, ← hγ] at h2
      rw [hg]; linarith
    have h3 : 0 ≤ h + g := by
      have h2 : inner ℝ u y2 ≤ h := hmax hy2
      rw [hg]; linarith
    have h4 : g ≤ s * h - (1 + s) * γ := by
      have h5 := mul_le_mul_of_nonneg_left h1 hs0.le
      have e : s * (γ + s⁻¹ * (γ + g)) = s * γ + (γ + g) := by field_simp
      rw [e] at h5; linarith
    have hhg : 0 < h * g := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hhpos : 0 < h := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h6 : γ ≤ h := by nlinarith
    have hρ1 : s * (h - ρ * γ) = s * h - (1 + s) * γ / 2 := by rw [hρ]; field_simp
    have h7 : 0 ≤ h - ρ * γ := by
      have : 0 ≤ s * (h - ρ * γ) := by rw [hρ1]; nlinarith
      exact nonneg_of_mul_nonneg_right this hs0
    have h8 : h * g ≤ s * (h - ρ * γ) ^ 2 := by
      have h9 : s * (h * g) ≤ s * (s * (h - ρ * γ) ^ 2) := by
        have e : s * (s * (h - ρ * γ) ^ 2) = (s * (h - ρ * γ)) ^ 2 := by ring
        rw [e, hρ1]
        have h10 := mul_le_mul_of_nonneg_left h4 (mul_pos hs0 hhpos).le
        nlinarith [sq_nonneg ((1 + s) * γ / 2)]
      exact le_of_mul_le_mul_left h9 hs0
    have h11 : 1 ≤ (m * (h - ρ * γ)) ^ 2 := by
      rw [mul_pow, hm2]
      have := mul_le_mul_of_nonneg_left h8 hnR.le
      linarith
    have h12 : 1 ≤ m * (h - ρ * γ) := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg hm0.le h7]
    have h13 : m⁻¹ ≤ h - ρ * γ := by rwa [inv_le_iff_one_le_mul₀' hm0]
    rw [inner_smul_right, ← hγ]; linarith
  let b : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (a.trans (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) m hm0.ne').toAffineEquiv).trans
      (AffineEquiv.constVAdd ℝ _ (-(m * ρ) • a c))
  have hb : ∀ x, b x = -(m * ρ) • a c + m • a x := fun x => rfl
  refine ⟨hm0, b, -(m * ρ) • a c, ?_, ?_⟩
  · intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa [ball] using hz
    have : ρ • a c + m⁻¹ • z ∈ K := by
      apply hsub
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hz1
    obtain ⟨x, hx, hxz⟩ := this
    refine ⟨x, hx, ?_⟩
    rw [hb, hxz, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hm0.ne']
    module
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨a x, ?_, (hb x).symm⟩
    simpa [ball] using ha1 x hx

/-- A crude bound for all bodies: some affine image is within `2 (k+1)²` of the simplex. -/
lemma crude {n k : ℕ} (hkn : k ≤ n) (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsConvexBody C) :
    ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k),
      IsConvexBody (A '' C) ∧
      dBM (A '' C) (simplexT k) ≤ ENNReal.ofReal (2 * ((k : ℝ) + 1) ^ 2) := by
  let P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x (Fin.castLE hkn i))
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  have hPs : Function.Surjective P := by
    intro y
    refine ⟨WithLp.toLp 2 (fun j => if h : j.1 < k then y ⟨j.1, h⟩ else 0), ?_⟩
    ext i
    change (if h : (Fin.castLE hkn i).1 < k then y ⟨(Fin.castLE hkn i).1, h⟩ else 0) = y i
    simp
  have hPo : IsOpenMap P := (LinearMap.toContinuousLinearMap P).isOpenMap hPs
  have hPc : Continuous P := P.continuous_of_finiteDimensional
  set K := P '' C with hK
  have hKk : IsCompact K := hC.2.1.image hPc
  have hKi : (interior K).Nonempty :=
    (hC.2.2.image P).mono (interior_maximal (image_mono interior_subset) (hPo _ isOpen_interior))
  obtain ⟨a, ha1, ha2⟩ := loewner K hKk hKi
  set K' := a '' K with hK'
  have hK'k : IsCompact K' := hKk.image a.toAffineMap.continuous_of_finiteDimensional
  have hK'c : Convex ℝ K' := (hC.1.linear_image P).affine_image a.toAffineMap
  have hK'ne : K'.Nonempty := (hKi.mono interior_subset).image _
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hK1 : ∀ y ∈ K', ‖y‖ ≤ 1 := by rintro _ ⟨x, hx, rfl⟩; exact ha1 x hx
  have hsub : Metric.closedBall 0 ((k : ℝ) + 1)⁻¹ ⊆ K' := by
    apply ball_subset K' hK'c hK'k hK'ne
    intro u hu
    have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin k) => (inner ℝ u y : ℝ)) K' := by fun_prop
    obtain ⟨y1, hy1, hmax⟩ := hK'k.exists_isMaxOn hK'ne hcont
    obtain ⟨y2, hy2, hmin⟩ := hK'k.exists_isMinOn hK'ne hcont
    refine ⟨y1, hy1, ?_⟩
    have hw := width K' hK1 (fun N w hN => ha2 N w fun x hx => hN _ ⟨x, hx, rfl⟩) u hu
      (inner ℝ u y1) (-inner ℝ u y2)
      (fun x hx => hmax hx) (fun x hx => by rw [neg_neg]; exact hmin hx)
    have h1 : (inner ℝ u y2 : ℝ) ≤ inner ℝ u y1 := hmax hy2
    have h2 : -(inner ℝ u y2 : ℝ) ≤ 1 := by
      have := (abs_le.1 (abs_real_inner_le_norm u y2)).1
      rw [hu, one_mul] at this
      linarith [hK1 y2 hy2]
    set h : ℝ := inner ℝ u y1
    set g : ℝ := -inner ℝ u y2
    have h1' : 0 ≤ h + g := by simp only [g]; linarith
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hhg : 0 < h * g := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hhpos : 0 < h := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h3 : 1 ≤ k * h := hw.trans (mul_le_mul_of_nonneg_left (by nlinarith) hk0)
    rw [inner_zero_right, zero_add, inv_le_iff_one_le_mul₀' hk1]
    linarith
  let A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((k : ℝ) + 1) • (a.toAffineMap.comp P.toAffineMap)
  have hA : ∀ x, A x = ((k : ℝ) + 1) • a (P x) := fun x => rfl
  refine ⟨A, finish C hC A _ (-((k : ℝ) + 1)) (by positivity) ?_ ?_⟩
  · intro y hy
    have hy1 : ‖y‖ ≤ 1 := by
      have h1 : ‖y‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc _ ≤ ∑ i, y i := Finset.sum_le_sum fun i _ => by
              have h2 : y i ≤ 1 := (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans hy.2
              rw [Real.norm_eq_abs, sq_abs]
              nlinarith [hy.1 i]
          _ ≤ 1 := hy.2
      nlinarith [norm_nonneg y]
    have : ((k : ℝ) + 1)⁻¹ • y ∈ K' := by
      apply hsub
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hy1
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := this
    refine ⟨x, hx, ?_⟩
    rw [hA, hxy, smul_smul, mul_inv_cancel₀ hk1.ne', one_smul]
  · intro x hx
    have h1 : ∀ i, |a (P x) i| ≤ 1 := fun i => by
      have := PiLp.norm_apply_le (a (P x)) i
      rw [Real.norm_eq_abs] at this
      exact this.trans (ha1 _ ⟨x, hx, rfl⟩)
    have hAi : ∀ i, A x i = ((k : ℝ) + 1) * a (P x) i := fun i => rfl
    constructor
    · intro i
      rw [hAi]
      nlinarith [(abs_le.1 (h1 i)).1]
    · calc _ ≤ ∑ _i : Fin k, 2 * ((k : ℝ) + 1) := Finset.sum_le_sum fun i _ => by
            rw [hAi]; nlinarith [(abs_le.1 (h1 i)).2]
        _ = k * (2 * ((k : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := by nlinarith

/-- The main case. -/
lemma main_case {n k : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsConvexBody C) (α c : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1) (hcα : c = α ^ 2 / 4) (hk : 0 < k) (hkn : (k : ℝ) ^ 4 ≤ n)
    (hkc : 18 / c ^ 2 ≤ k) (hd : ∀ μ, BMLe C (ball n) μ → α * n ≤ μ) :
    ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k),
      IsConvexBody (A '' C) ∧ dBM (A '' C) (simplexT k) ≤ ENNReal.ofReal (13 / c) := by
  classical
  have hc0 : 0 < c := by rw [hcα]; positivity
  have hc1 : c ≤ 1 / 4 := by rw [hcα]; nlinarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkey : 18 * (k : ℝ) ^ 2 / c ≤ c * n := by
    have h1 : 18 ≤ k * c ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hkc
    rw [div_le_iff₀ hc0]
    have h2 : (k : ℝ) * c ^ 2 ≤ k ^ 2 * c ^ 2 := by
      have : (k : ℝ) ≤ k ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    calc 18 * (k : ℝ) ^ 2 ≤ (k ^ 2 * c ^ 2) * k ^ 2 :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = c ^ 2 * k ^ 4 := by ring
      _ ≤ c ^ 2 * n := mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = _ := by ring
  have hk2c : (k : ℝ) ^ 2 ≤ k ^ 2 / c := by
    rw [le_div_iff₀ hc0]; nlinarith [sq_nonneg (k : ℝ)]
  have hk21 : (1 : ℝ) ≤ k ^ 2 := by nlinarith
  have hkey' : 18 * ((k : ℝ) ^ 2 / c) ≤ c * n := by rw [← mul_div_assoc]; exact hkey
  have hnR : (0 : ℝ) < n := by
    have : 0 < c * n := by linarith
    exact pos_of_mul_pos_right this hc0.le
  have hn : 0 < n := by exact_mod_cast hnR
  set s := 2 * c * n with hs
  have hs1 : 1 ≤ s := by rw [hs]; nlinarith
  have hno : ¬ ∃ p, ∀ x ∈ C, p + s⁻¹ • (p - x) ∈ C := by
    rintro ⟨p, hp⟩
    have h1 := hd _ (dist_ball hn C hC s hs1 p hp)
    have h2 : (α * n) ^ 2 ≤ n * s := by
      rw [← Real.sq_sqrt (show (0 : ℝ) ≤ n * s by positivity)]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (n : ℝ) * s = (α * n) ^ 2 / 2 := by rw [hs, hcα]; ring
    have h4 : 0 < (α * n) ^ 2 := by positivity
    linarith
  obtain ⟨I, g, hI, hg0, hg1, hgs⟩ := contact C hC.1 hC.2.1 (hC.2.2.mono interior_subset) s
    (by linarith) hno
  have hIR : (I.card : ℝ) ≤ n + 1 := by exact_mod_cast hI
  have hgle : ∀ i, ∀ y ∈ C, g i y ≤ 1 := fun i y hy => by
    rw [← hg1 y]
    exact Finset.single_le_sum (f := fun i => g i y) (fun j _ => hg0 j y hy) (Finset.mem_univ i)
  set J : Finset I := Finset.univ.filter (fun i => c ≤ g i (i.1 : EuclideanSpace ℝ (Fin n))) with hJ
  have hJcard : c * n ≤ J.card := by
    have h1 : ∑ i, g i (i.1 : EuclideanSpace ℝ (Fin n))
        ≤ ∑ i : I, ((if c ≤ g i (i.1 : EuclideanSpace ℝ (Fin n)) then (1 : ℝ) else 0) + c) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · linarith [hgle i _ i.1.2]
      · push Not at h; linarith
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, ← hJ] at h1
    have h2 : (I.card : ℝ) * c ≤ (n + 1) * c := mul_le_mul_of_nonneg_right hIR hc0.le
    have h3 : s = 2 * (c * n) := by rw [hs]; ring
    have h4 : ((n : ℝ) + 1) * c = c * n + c := by ring
    linarith
  set τ := c / (4 * k) with hτ
  have hτ0 : 0 < τ := by positivity
  let r : I → I → Prop := fun j l => τ < g l (j.1 : EuclideanSpace ℝ (Fin n))
  obtain ⟨S, hSJ, hSc, hSi⟩ := indep_set r ⌊4 * k / c⌋₊ (k + 1) J (by
    intro j _
    apply Nat.le_floor
    have h1 : ((J.filter (fun l => r j l)).card : ℝ) * τ ≤ 1 := by
      rw [← nsmul_eq_mul, ← hg1 (j.1 : EuclideanSpace ℝ (Fin n))]
      refine (Finset.card_nsmul_le_sum _ (fun l => g l (j.1 : EuclideanSpace ℝ (Fin n))) τ
        fun l hl => (Finset.mem_filter.1 hl).2.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => hg0 l _ j.1.2
    have h2 : (4 * k / c : ℝ) = 1 / τ := by rw [hτ]; field_simp
    rw [h2, le_div_iff₀ hτ0]; exact h1) (by
    have h1 : (⌊4 * k / c⌋₊ : ℝ) ≤ 4 * k / c := Nat.floor_le (by positivity)
    have h2 : (((k + 1) * (2 * ⌊4 * k / c⌋₊ + 1) : ℕ) : ℝ) ≤ J.card := by
      push_cast
      have h3 : (k : ℝ) ≤ k / c := by rw [le_div_iff₀ hc0]; nlinarith
      have h4 : (4 * k / c : ℝ) = 4 * (k / c) := by ring
      have h5 : (2 * (⌊4 * k / c⌋₊ : ℝ) + 1) ≤ 9 * (k / c) := by linarith
      calc ((k : ℝ) + 1) * (2 * (⌊4 * k / c⌋₊ : ℝ) + 1) ≤ (2 * k) * (9 * (k / c)) :=
            mul_le_mul (by linarith) h5 (by positivity) (by positivity)
        _ = 18 * (k ^ 2 / c) := by ring
        _ ≤ _ := hkey'.trans hJcard
    exact_mod_cast h2)
  let e : Fin (k + 1) ≃ S := (S.equivFinOfCardEq hSc).symm
  have hne : ∀ i j, i ≠ j → g (e i).1 ((e j).1.1 : EuclideanSpace ℝ (Fin n)) ≤ τ := fun i j hij => by
    have := hSi (e j).1 (e j).2 (e i).1 (e i).2 (fun h => hij (e.injective (Subtype.ext h)).symm)
    exact not_lt.1 this
  refine simplex_image hk C hC (fun l => g (e l.succ).1) (fun j => ((e j.succ).1.1 : EuclideanSpace ℝ (Fin n)))
    ((e 0).1.1 : EuclideanSpace ℝ (Fin n)) (fun j => (e j.succ).1.1.2) (e 0).1.1.2 c hc0 (by linarith)
    (fun l y hy => hg0 _ y hy) ?_ ?_ ?_ ?_
  · intro y hy
    let φ : Fin k ↪ I := ⟨fun l => (e l.succ).1, fun a b hab =>
      Fin.succ_injective _ (e.injective (Subtype.ext hab))⟩
    rw [← hg1 y]
    calc ∑ l : Fin k, g (e l.succ).1 y = ∑ i ∈ Finset.univ.map φ, g i y := by rw [Finset.sum_map]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg0 i y hy
  · intro l; exact (Finset.mem_filter.1 (hSJ (e l.succ).2)).2
  · intro l j hlj; exact hne _ _ (fun h => hlj (Fin.succ_injective _ h))
  · intro l; exact hne _ _ (Fin.succ_ne_zero l)

/-- The first question of Problem 52 has a positive answer, with `k_n = ⌊n^{1/4}⌋`. -/
theorem solution : Statement := by
  refine ⟨fun n => Nat.sqrt (Nat.sqrt n), ?_, ?_⟩
  · refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b * b) * (b * b), fun n hn => ?_⟩
    exact Nat.le_sqrt.2 (Nat.le_sqrt.2 hn)
  intro α₀ hα₀
  set α := min α₀ 1 with hα
  have hα0 : 0 < α := lt_min hα₀ one_pos
  set c := α ^ 2 / 4 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨max (13 / c) (2 * (18 / c ^ 2 + 1) ^ 2), fun n C hC hd => ?_⟩
  set k := Nat.sqrt (Nat.sqrt n) with hk
  rcases lt_or_ge (k : ℝ) (18 / c ^ 2) with h | h
  · obtain ⟨A, h1, h2⟩ := crude ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self n)) C hC
    refine ⟨A, h1, h2.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_right _ _)))⟩
    have : ((k : ℝ) + 1) ^ 2 ≤ (18 / c ^ 2 + 1) ^ 2 := by gcongr
    linarith
  · have hkpos : 0 < k := by
      have : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) h
      exact_mod_cast this
    have hkn : (k : ℝ) ^ 4 ≤ n := by
      have h1 : k * k ≤ Nat.sqrt n := Nat.sqrt_le _
      have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le _
      have h3 : k ^ 4 ≤ n := by
        calc k ^ 4 = (k * k) * (k * k) := by ring
          _ ≤ _ := (Nat.mul_le_mul h1 h1).trans h2
      exact_mod_cast h3
    obtain ⟨A, h1, h2⟩ := main_case C hC α c hα0 (min_le_right _ _) hc hkpos hkn h (by
      intro μ hμ
      have h1 : ENNReal.ofReal (α₀ * n) ≤ ENNReal.ofReal μ := hd.trans (iInf₂_le μ hμ)
      have h2 := (ENNReal.ofReal_le_ofReal_iff hμ.1.le).1 h1
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans h2)
    exact ⟨A, h1, h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

end Swarm
