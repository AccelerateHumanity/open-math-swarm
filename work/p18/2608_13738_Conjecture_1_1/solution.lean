import Mathlib

namespace Swarm

open scoped Pointwise RealInnerProductSpace

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `d(S) = sup_{x ∈ conv S} inf_{s ∈ S} |x - s|`, the (Euclidean) Hausdorff distance from a set `S`
to its convex hull. -/
noncomputable def d (S : Set Plane) : ℝ :=
  sSup ((fun x => Metric.infDist x S) '' convexHull ℝ S)

/-- Conjecture 1.1 of M. Meyer, "Norm rigidity and equality cases for the Dyn-Farkhi inequality"
(arXiv:2608.13738): for every nonconvex compact set `A ⊆ ℝ²`, `d((A+A)/2) ≤ d(A)/2`. -/
def Statement : Prop :=
  ∀ A : Set Plane, IsCompact A → ¬ Convex ℝ A →
    d ((1 / 2 : ℝ) • (A + A)) ≤ (1 / 2 : ℝ) * d A

/-- Moving along a direction with a negative coordinate until a first coordinate vanishes. -/
lemma exists_step {u v w α β γ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : α < 0 ∨ β < 0 ∨ γ < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ u + t * α ∧ 0 ≤ v + t * β ∧ 0 ≤ w + t * γ ∧
      (u + t * α = 0 ∨ v + t * β = 0 ∨ w + t * γ = 0) := by
  let y : Fin 3 → ℝ := ![u, v, w]
  let g : Fin 3 → ℝ := ![α, β, γ]
  have hy : ∀ i, 0 ≤ y i := by intro i; fin_cases i <;> simpa [y]
  have hne : (Finset.univ.filter (fun i => g i < 0)).Nonempty := by
    rcases h with h | h | h
    · exact ⟨0, by simpa [g] using h⟩
    · exact ⟨1, by simpa [g] using h⟩
    · exact ⟨2, by simpa [g] using h⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i => y i / (- g i)) hne
  have hgi : g i < 0 := by simpa using hi
  have ht : 0 ≤ y i / (- g i) := div_nonneg (hy i) (by linarith)
  have key : ∀ j, 0 ≤ y j + y i / (- g i) * g j := by
    intro j
    by_cases hj : g j < 0
    · have h1 := hmin j (by simpa using hj)
      have h2 : y i / (- g i) * (- g j) ≤ y j := (le_div_iff₀ (by linarith)).1 h1
      linarith
    · have := mul_nonneg ht (not_lt.1 hj)
      linarith [hy j]
  have hz : y i + y i / (- g i) * g i = 0 := by
    have : g i ≠ 0 := hgi.ne
    field_simp
    ring
  refine ⟨y i / (- g i), ht, key 0, key 1, key 2, ?_⟩
  have : ∀ j, y j + y i / (- g i) * g j = 0 →
      (u + y i / (- g i) * α = 0 ∨ v + y i / (- g i) * β = 0 ∨ w + y i / (- g i) * γ = 0) := by
    intro j hj
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  exact this i hz

/-- Four points of the plane are affinely dependent. -/
lemma exists_relation (a b c e : Plane) :
    ∃ α β γ δ : ℝ, α + β + γ + δ = 0 ∧ α • a + β • b + γ • c + δ • e = 0 ∧ 0 ≤ δ ∧
      (α < 0 ∨ β < 0 ∨ γ < 0) := by
  have hdep : ¬ AffineIndependent ℝ ![a, b, c, e] := by
    intro h
    have h1 := h.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ![a, b, c, e])) ≤ 2 := by
      have := Submodule.finrank_le (vectorSpan ℝ (Set.range ![a, b, c, e]))
      simpa using this
    simp only [Fintype.card_fin] at h1
    omega
  rw [affineIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨s, r, hs, hrel, i, his, hi⟩ := hdep
  let q : Fin 4 → ℝ := fun j => if j ∈ s then r j else 0
  have q1 : q 0 + q 1 + q 2 + q 3 = 0 := by
    have : ∑ j, q j = 0 := by simpa [q, Finset.sum_ite_mem] using hs
    simpa [Fin.sum_univ_four] using this
  have q2 : q 0 • a + q 1 • b + q 2 • c + q 3 • e = 0 := by
    have : ∑ j, q j • (![a, b, c, e] j) = 0 := by
      simpa [q, ite_smul, Finset.sum_ite_mem] using hrel
    simpa [Fin.sum_univ_four] using this
  have q3 : ¬ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0) := by
    rintro ⟨h0, h1, h2, h3⟩
    have hq : q i ≠ 0 := by simpa [q, his] using hi
    fin_cases i
    · exact hq h0
    · exact hq h1
    · exact hq h2
    · exact hq h3
  have neg : ∀ x y z t : ℝ, x + y + z + t = 0 → ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) → 0 ≤ t →
      (x < 0 ∨ y < 0 ∨ z < 0) := by
    intro x y z t h hn ht
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    exact hn ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases le_total 0 (q 3) with h | h
  · exact ⟨_, _, _, _, q1, q2, h, neg _ _ _ _ q1 q3 h⟩
  · refine ⟨-q 0, -q 1, -q 2, -q 3, by linarith, ?_, by linarith,
      neg _ _ _ (-q 3) (by linarith) (by simpa using q3) (by linarith)⟩
    have : (-q 0) • a + (-q 1) • b + (-q 2) • c + (-q 3) • e
        = -(q 0 • a + q 1 • b + q 2 • c + q 3 • e) := by module
    rw [this, q2, neg_zero]

/-- Planar Carathéodory theorem, in the form with exactly three (possibly equal) points. -/
lemma caratheodory3 {A : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      u • a + v • b + w • c = x := by
  obtain ⟨ι, _, z, w, hz, hind, hw, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Fintype.card (Fin 3) := by
    have h1 := hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 2 := by
      have := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      simpa using this
    simp only [Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨p0, hp0⟩ : A.Nonempty := convexHull_nonempty_iff.1 ⟨x, hx⟩
  let z' : Fin 3 → Plane := Function.extend f z (fun _ => p0)
  let w' : Fin 3 → ℝ := Function.extend f w (fun _ => 0)
  have hzf : ∀ i, z' (f i) = z i := fun i => f.injective.extend_apply _ _ _
  have hwf : ∀ i, w' (f i) = w i := fun i => f.injective.extend_apply _ _ _
  have hw0 : ∀ j, j ∉ Set.range f → w' j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ (by simpa using hj)
  have hzA : ∀ j, z' j ∈ A := by
    intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      rw [hzf]; exact hz ⟨i, rfl⟩
    · have : z' j = p0 := Function.extend_apply' _ _ _ (by simpa using hj)
      rw [this]; exact hp0
  have hwn : ∀ j, 0 ≤ w' j := by
    intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      rw [hwf]; exact (hw i).le
    · rw [hw0 j hj]
  have s1 : ∑ j, w' j = 1 := by
    rw [← hsum]
    exact (Fintype.sum_of_injective f f.injective w w' hw0 (fun i => (hwf i).symm)).symm
  have s2 : ∑ j, w' j • z' j = x := by
    rw [← hcomb]
    exact (Fintype.sum_of_injective f f.injective (fun i => w i • z i) (fun j => w' j • z' j)
      (fun j hj => by simp [hw0 j hj]) (fun i => by simp [hwf, hzf])).symm
  exact ⟨z' 0, hzA 0, z' 1, hzA 1, z' 2, hzA 2, w' 0, w' 1, w' 2, hwn 0, hwn 1, hwn 2,
    by simpa [Fin.sum_univ_three] using s1, by simpa [Fin.sum_univ_three] using s2⟩

/-- The quantity `⟨a-x,b-x⟩ + ⟨b-x,c-x⟩ + ⟨c-x,a-x⟩` that is maximised. -/
noncomputable def phi (x a b c : Plane) : ℝ :=
  ⟪a - x, b - x⟫ + ⟪b - x, c - x⟫ + ⟪c - x, a - x⟫

/-- If `z = a + b + c - 2x` is strictly closer to `e` than to `c`, then replacing `c` by `e`
strictly increases `phi`. -/
lemma phi_lt {x a b c e : Plane} (h : ‖a + b + c - (2 : ℝ) • x - e‖ < ‖a + b - (2 : ℝ) • x‖) :
    phi x a b c < phi x a b e := by
  have h1 : ‖a + b - (2 : ℝ) • x - (e - c)‖ ^ 2 < ‖a + b - (2 : ℝ) • x‖ ^ 2 := by
    have : a + b - (2 : ℝ) • x - (e - c) = a + b + c - (2 : ℝ) • x - e := by abel
    rw [this]
    exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [norm_sub_sq_real] at h1
  have h2 : phi x a b e - phi x a b c = ⟪a + b - (2 : ℝ) • x, e - c⟫ := by
    have e1 : a + b - (2 : ℝ) • x = (a - x) + (b - x) := by module
    have e2 : e - c = (e - x) - (c - x) := by abel
    have gen : ∀ p q r s : Plane, (⟪p, q⟫ + ⟪q, s⟫ + ⟪s, p⟫) - (⟪p, q⟫ + ⟪q, r⟫ + ⟪r, p⟫)
        = ⟪p + q, s - r⟫ := by
      intro p q r s
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm p s,
        real_inner_comm p r]
      ring
    rw [e1, e2]
    exact gen (a - x) (b - x) (c - x) (e - x)
  nlinarith [sq_nonneg ‖e - c‖]

lemma phi_rot (x a b c : Plane) : phi x a b c = phi x b c a := by
  simp only [phi]; ring

/-- If one weight is at least `1/2`, the reflection of that vertex in `x` is in the hull. -/
lemma reflect_mem {A : Set Plane} {a b c x : Plane} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    {u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (hx : u • a + v • b + w • c = x) (hu : 1 / 2 ≤ u) :
    (2 : ℝ) • x - a ∈ convexHull ℝ A := by
  have h := (convex_convexHull ℝ A).sum_mem (t := Finset.univ)
    (w := ![2 * u - 1, 2 * v, 2 * w]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; linarith)
    (by intro i _; fin_cases i <;> simp <;> exact subset_convexHull ℝ A (by assumption))
  have e : (2 : ℝ) • x - a = (2 * u - 1) • a + (2 * v) • b + (2 * w) • c := by
    rw [← hx]; module
  rw [e]
  simpa [Fin.sum_univ_three] using h

/-- Main step: if every point of `conv A` is within `D` of `A`, then every `x ∈ conv A`
satisfies `|p + q - 2x| ≤ D` for some `p, q ∈ A`. -/
lemma main_step {A : Set Plane} (hA : IsCompact A) {D : ℝ}
    (hD : ∀ y ∈ convexHull ℝ A, ∃ s ∈ A, ‖y - s‖ ≤ D) {x : Plane} (hx : x ∈ convexHull ℝ A) :
    ∃ p ∈ A, ∃ q ∈ A, ‖p + q - (2 : ℝ) • x‖ ≤ D := by
  by_contra hcon
  push Not at hcon
  -- the compact set of weighted triples representing `x`
  let I : Set ℝ := Set.Icc 0 1
  let K : Set ((Plane × Plane × Plane) × (ℝ × ℝ × ℝ)) :=
    ((A ×ˢ A ×ˢ A) ×ˢ (I ×ˢ I ×ˢ I)) ∩
      {t | t.2.1 + t.2.2.1 + t.2.2.2 = 1 ∧
        t.2.1 • t.1.1 + t.2.2.1 • t.1.2.1 + t.2.2.2 • t.1.2.2 = x}
  have hK : IsCompact K := by
    apply IsCompact.inter_right
    · exact (hA.prod (hA.prod hA)).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
  have memK : ∀ {a b c : Plane} {u v w : ℝ}, a ∈ A → b ∈ A → c ∈ A → 0 ≤ u → 0 ≤ v → 0 ≤ w →
      u + v + w = 1 → u • a + v • b + w • c = x → ((a, b, c), (u, v, w)) ∈ K := by
    intro a b c u v w ha hb hc hu hv hw hs hxx
    exact ⟨⟨⟨ha, hb, hc⟩, ⟨hu, by linarith⟩, ⟨hv, by linarith⟩, ⟨hw, by linarith⟩⟩, hs, hxx⟩
  have hKne : K.Nonempty := by
    obtain ⟨a, ha, b, hb, c, hc, u, v, w, hu, hv, hw, hs, hxx⟩ := caratheodory3 hx
    exact ⟨_, memK ha hb hc hu hv hw hs hxx⟩
  have hcont : Continuous (fun t : (Plane × Plane × Plane) × (ℝ × ℝ × ℝ) =>
      phi x t.1.1 t.1.2.1 t.1.2.2) := by
    unfold phi; fun_prop
  obtain ⟨⟨⟨a, b, c⟩, ⟨u, v, w⟩⟩, hmem, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  obtain ⟨⟨⟨ha, hb, hc⟩, ⟨hu, -⟩, ⟨hv, -⟩, ⟨hw, -⟩⟩, hs, hxx⟩ := hmem
  simp only at ha hb hc hu hv hw hs hxx
  have hmax' : ∀ {a' b' c' : Plane} {u' v' w' : ℝ}, a' ∈ A → b' ∈ A → c' ∈ A →
      0 ≤ u' → 0 ≤ v' → 0 ≤ w' → u' + v' + w' = 1 → u' • a' + v' • b' + w' • c' = x →
      phi x a' b' c' ≤ phi x a b c := by
    intro a' b' c' u' v' w' h1 h2 h3 h4 h5 h6 h7 h8
    have h9 := isMaxOn_iff.1 hmax _ (memK h1 h2 h3 h4 h5 h6 h7 h8)
    exact h9
  -- no reflected point of `A` is in the hull
  have hrefl : ∀ p ∈ A, (2 : ℝ) • x - p ∉ convexHull ℝ A := by
    intro p hp hin
    obtain ⟨q, hq, hle⟩ := hD _ hin
    have h1 := hcon p hp q hq
    have h2 : ‖p + q - (2 : ℝ) • x‖ = ‖(2 : ℝ) • x - p - q‖ := by
      rw [← norm_neg]; congr 1; abel
    linarith
  have hu2 : u < 1 / 2 := by
    by_contra h
    exact hrefl a ha (reflect_mem ha hb hc hv hw hs hxx (not_lt.1 h))
  have hv2 : v < 1 / 2 := by
    by_contra h
    exact hrefl b hb (reflect_mem hb hc ha hw hu (by linarith) (by rw [← hxx]; abel) (not_lt.1 h))
  have hw2 : w < 1 / 2 := by
    by_contra h
    exact hrefl c hc (reflect_mem hc ha hb hu hv (by linarith) (by rw [← hxx]; abel) (not_lt.1 h))
  -- hence `z = a + b + c - 2x` is in the hull
  have hz : a + b + c - (2 : ℝ) • x ∈ convexHull ℝ A := by
    have h := (convex_convexHull ℝ A).sum_mem (t := Finset.univ)
      (w := ![1 - 2 * u, 1 - 2 * v, 1 - 2 * w]) (z := ![a, b, c])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; linarith)
      (by intro i _; fin_cases i <;> simp <;> exact subset_convexHull ℝ A (by assumption))
    have e : a + b + c - (2 : ℝ) • x
        = (1 - 2 * u) • a + (1 - 2 * v) • b + (1 - 2 * w) • c := by
      rw [← hxx]; module
    rw [e]
    simpa [Fin.sum_univ_three] using h
  obtain ⟨e, he, hze⟩ := hD _ hz
  have hab := hcon a ha b hb
  have hbc := hcon b hb c hc
  have hca := hcon c hc a ha
  -- exchange one vertex for `e`
  obtain ⟨α, β, γ, δ, r1, r2, hδ, hneg⟩ := exists_relation a b c e
  obtain ⟨t, ht, t1, t2, t3, hzero⟩ := exists_step hu hv hw hneg
  have hδt : 0 ≤ t * δ := mul_nonneg ht hδ
  have S : (u + t * α) + (v + t * β) + (w + t * γ) + t * δ = 1 := by
    have : t * (α + β + γ + δ) = 0 := by rw [r1, mul_zero]
    linarith
  have C : (u + t * α) • a + (v + t * β) • b + (w + t * γ) • c + (t * δ) • e = x := by
    have : (u + t * α) • a + (v + t * β) • b + (w + t * γ) • c + (t * δ) • e
        = (u • a + v • b + w • c) + t • (α • a + β • b + γ • c + δ • e) := by module
    rw [this, r2, hxx, smul_zero, add_zero]
  rcases hzero with h0 | h0 | h0
  · rw [h0] at S C
    have h1 := hmax' hb hc he t2 t3 hδt (by linarith) (by rw [← C]; module)
    have h2 : phi x b c a < phi x b c e := phi_lt (by
      have : b + c + a - (2 : ℝ) • x - e = a + b + c - (2 : ℝ) • x - e := by abel
      rw [this]; linarith)
    rw [phi_rot x a b c] at h1
    linarith
  · rw [h0] at S C
    have h1 := hmax' hc ha he t3 t1 hδt (by linarith) (by rw [← C]; module)
    have h2 : phi x c a b < phi x c a e := phi_lt (by
      have : c + a + b - (2 : ℝ) • x - e = a + b + c - (2 : ℝ) • x - e := by abel
      rw [this]; linarith)
    rw [phi_rot x a b c, phi_rot x b c a] at h1
    linarith
  · rw [h0] at S C
    have h1 := hmax' ha hb he t1 t2 hδt (by linarith) (by rw [← C]; module)
    have h2 : phi x a b c < phi x a b e := phi_lt (by linarith)
    linarith

lemma bddAbove_d {A : Set Plane} (hA : IsCompact A) :
    BddAbove ((fun x => Metric.infDist x A) '' convexHull ℝ A) := by
  have hb : Bornology.IsBounded (convexHull ℝ A) := isBounded_convexHull.2 hA.isBounded
  refine ⟨Metric.diam (convexHull ℝ A), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨p, hp⟩ : A.Nonempty := convexHull_nonempty_iff.1 ⟨y, hy⟩
  exact (Metric.infDist_le_dist_of_mem hp).trans
    (Metric.dist_le_diam_of_mem hb hy (subset_convexHull ℝ A hp))

theorem solution : Statement := by
  intro A hA hnc
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hnc (h ▸ convex_empty)
  have hD : ∀ y ∈ convexHull ℝ A, ∃ s ∈ A, ‖y - s‖ ≤ d A := by
    intro y hy
    obtain ⟨s, hs, h⟩ := hA.exists_infDist_eq_dist hne y
    refine ⟨s, hs, ?_⟩
    rw [← dist_eq_norm, ← h]
    exact le_csSup (bddAbove_d hA) ⟨y, hy, rfl⟩
  have hsub : (1 / 2 : ℝ) • (A + A) ⊆ convexHull ℝ A := by
    rintro _ ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    have := (convex_convexHull ℝ A) (subset_convexHull ℝ A hp) (subset_convexHull ℝ A hq)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_add] using this
  have hne2 : ((1 / 2 : ℝ) • (A + A)).Nonempty := (hne.add hne).smul_set
  apply csSup_le ((convexHull_nonempty_iff.2 hne2).image _)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ convexHull ℝ A := convexHull_min hsub (convex_convexHull ℝ A) hx
  obtain ⟨p, hp, q, hq, h⟩ := main_step hA hD hx'
  have hmem : (1 / 2 : ℝ) • (p + q) ∈ (1 / 2 : ℝ) • (A + A) :=
    Set.smul_mem_smul_set (Set.add_mem_add hp hq)
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  have e : x - (1 / 2 : ℝ) • (p + q) = (-(1 / 2) : ℝ) • (p + q - (2 : ℝ) • x) := by module
  rw [dist_eq_norm, e, norm_smul]
  have : ‖(-(1 / 2) : ℝ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith

end Swarm
