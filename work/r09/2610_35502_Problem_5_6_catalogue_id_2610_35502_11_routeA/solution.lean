import Mathlib
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace
namespace Swarm

/-- Euclidean three-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The curve `γ(θ) = (cos 2πθ, sin 2πθ, 1)/√2` on the unit sphere. -/
noncomputable def gam (θ : ℝ) : R3 :=
  (1 / √2) • !₂[Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ), 1]

/-- The projection `ρ_θ(x) = x · γ(θ)`. -/
noncomputable def rho (θ : ℝ) (x : R3) : ℝ := ⟪x, gam θ⟫

lemma rho_eq (θ : ℝ) (x : R3) : rho θ x =
    (x 0 * Real.cos (2 * Real.pi * θ) + x 1 * Real.sin (2 * Real.pi * θ) + x 2) / √2 := by
  simp [rho, gam, PiLp.inner_apply, Fin.sum_univ_three, inner_smul_right]
  ring

lemma norm_gam (θ : ℝ) : ‖gam θ‖ = 1 := by
  have h : ‖gam θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [gam, Fin.sum_univ_three, mul_pow]
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    nlinarith
  have h0 := norm_nonneg (gam θ)
  nlinarith

lemma abs_rho_le (θ : ℝ) (x : R3) : |rho θ x| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm x (gam θ)
  rwa [norm_gam, mul_one] at this

lemma rho_sub (θ : ℝ) (x y : R3) : rho θ (x - y) = rho θ x - rho θ y := by
  simp [rho, inner_sub_left]

lemma continuous_gam : Continuous gam := by
  unfold gam
  refine Continuous.const_smul ?_ (1 / √2)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma continuous_rho : Continuous fun p : ℝ × R3 => rho p.1 p.2 := by
  unfold rho
  exact continuous_snd.inner (continuous_gam.comp continuous_fst)

lemma lipschitz_rho (θ : ℝ) : LipschitzWith 1 (rho θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ← rho_sub, dist_eq_norm]
  simpa using abs_rho_le θ (x - y)

attribute [local irreducible] rho

/-- Local coordinates of `θ ↦ ρ_θ(x)` around a centre `c`. -/
lemma local_form (c : ℝ) (x : R3) : ∃ A P Q : ℝ,
    (∀ t, rho (c + t) x = A + P * Real.sin (2 * Real.pi * t) + Q * Real.cos (2 * Real.pi * t)) ∧
    ‖x‖ ≤ 2 * (|A| + |P| + |Q|) := by
  set C := Real.cos (2 * Real.pi * c) with hC
  set S := Real.sin (2 * Real.pi * c) with hS
  have hCS : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < (√2 : ℝ) := by positivity
  refine ⟨x 2 / √2, (x 1 * C - x 0 * S) / √2, (x 0 * C + x 1 * S) / √2, fun t => ?_, ?_⟩
  · rw [rho_eq, mul_add, Real.cos_add, Real.sin_add]
    ring
  · set A := x 2 / √2
    set P := (x 1 * C - x 0 * S) / √2
    set Q := (x 0 * C + x 1 * S) / √2
    have hx : ‖x‖ ^ 2 = 2 * (A ^ 2 + P ^ 2 + Q ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, A, P, Q, div_pow, h2]
      linear_combination (-(x 0)^2 - (x 1)^2) * hCS
    have : ‖x‖ ^ 2 ≤ (2 * (|A| + |P| + |Q|)) ^ 2 := by
      rw [hx, ← sq_abs A, ← sq_abs P, ← sq_abs Q]
      have := abs_nonneg A
      have := abs_nonneg P
      have := abs_nonneg Q
      nlinarith [mul_nonneg (abs_nonneg A) (abs_nonneg P), mul_nonneg (abs_nonneg A) (abs_nonneg Q),
        mul_nonneg (abs_nonneg P) (abs_nonneg Q)]
    exact le_of_sq_le_sq this (by positivity) 

/-- The norm adapted to the arc `[q, q+δ]`. -/
noncomputable def NN (q δ : ℝ) (x : R3) : ℝ :=
  max |rho q x| (max |rho (q + δ / 2) x| |rho (q + δ) x|)

/-- The associated linear functional. -/
noncomputable def ell (q δ : ℝ) (x : R3) : ℝ :=
  rho q x + rho (q + δ / 2) x + rho (q + δ) x

lemma coeff_bound {q δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 7) (x : R3) : ∃ A P Q : ℝ,
    (∀ t, rho (q + δ / 2 + t) x
      = A + P * Real.sin (2 * Real.pi * t) + Q * Real.cos (2 * Real.pi * t)) ∧
    ‖x‖ ≤ 2 * (|A| + |P| + |Q|) ∧ |P| * (Real.pi * δ) ≤ 2 * NN q δ x ∧
    |Q| * (Real.pi * δ) ^ 2 ≤ 8 * NN q δ x ∧ |A| ≤ NN q δ x + |Q| := by
  obtain ⟨A, P, Q, h, hx⟩ := local_form (q + δ / 2) x
  refine ⟨A, P, Q, h, hx, ?_⟩
  have h1 := h (-(δ / 2))
  have h2 := h 0
  have h3 := h (δ / 2)
  set m := NN q δ x with hm
  have e1 : |rho q x| ≤ m := le_max_left _ _
  have e2 : |rho (q + δ / 2) x| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : |rho (q + δ) x| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  rw [show q + δ / 2 + -(δ / 2) = q by ring,
    show 2 * Real.pi * -(δ / 2) = -(Real.pi * δ) by ring, Real.sin_neg, Real.cos_neg] at h1
  rw [show q + δ / 2 + δ / 2 = q + δ by ring,
    show 2 * Real.pi * (δ / 2) = Real.pi * δ by ring] at h3
  simp at h2
  set u := Real.pi * δ
  have hu : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    have := Real.pi_lt_d2
    simp only [u]
    nlinarith
  have hs : u / 2 ≤ Real.sin u := by
    have := Real.sin_gt_sub_cube hu
    nlinarith [mul_pos hu hu, mul_pos (mul_pos hu hu) hu]
  have hc : u ^ 2 / 4 ≤ 1 - Real.cos u := by
    have h5 := Real.cos_bound (x := u) (by rw [abs_of_pos hu]; linarith)
    rw [abs_of_pos hu] at h5
    have h6 := (abs_le.1 h5).2
    have : u ^ 4 ≤ u ^ 2 * (1/4) := by
      rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg u)
    nlinarith
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  rw [abs_le] at e1 e2 e3
  have hP : |P| * Real.sin u ≤ m := by
    rw [← abs_of_pos (lt_of_lt_of_le (by positivity) hs), ← abs_mul, abs_le]
    constructor <;> linarith [e1.1, e1.2, e3.1, e3.2]
  have hQ : |Q| * (1 - Real.cos u) ≤ 2 * m := by
    rw [← abs_of_nonneg (le_trans (by positivity) hc), ← abs_mul, abs_le]
    constructor <;> linarith [e1.1, e1.2, e3.1, e3.2, e2.1, e2.2]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [abs_nonneg P]
  · nlinarith [abs_nonneg Q]
  · have : A = (A + Q) - Q := by ring
    calc |A| = |(A + Q) - Q| := by rw [← this]
      _ ≤ |A + Q| + |Q| := abs_sub _ _
      _ ≤ _ := by
        have := abs_le.2 e2
        linarith

lemma NN_nonneg (q δ : ℝ) (x : R3) : 0 ≤ NN q δ x := (abs_nonneg _).trans (le_max_left _ _)

lemma NN_le (q δ : ℝ) (x : R3) : NN q δ x ≤ ‖x‖ :=
  max_le (abs_rho_le _ _) (max_le (abs_rho_le _ _) (abs_rho_le _ _))

lemma NN_comm (q δ : ℝ) (x y : R3) : NN q δ (x - y) = NN q δ (y - x) := by
  simp only [NN, rho_sub]
  rw [abs_sub_comm, abs_sub_comm (rho (q + δ / 2) x), abs_sub_comm (rho (q + δ) x)]

lemma NN_tri (q δ : ℝ) (x y z : R3) : NN q δ (x - z) ≤ NN q δ (x - y) + NN q δ (y - z) := by
  have h (θ) : |rho θ (x - z)| ≤ |rho θ (x - y)| + |rho θ (y - z)| := by
    simp only [rho_sub]; exact abs_sub_le _ _ _
  refine max_le ?_ (max_le ?_ ?_)
  · exact (h _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (h _).trans (add_le_add ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (h _).trans (add_le_add ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)))

lemma ell_sub (q δ : ℝ) (x y : R3) : ell q δ (x - y) = ell q δ x - ell q δ y := by
  simp only [ell, rho_sub]; ring

lemma ell_le (q δ : ℝ) (x : R3) : |ell q δ x| ≤ 3 * NN q δ x := by
  have e1 : |rho q x| ≤ NN q δ x := le_max_left _ _
  have e2 : |rho (q + δ / 2) x| ≤ NN q δ x := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : |rho (q + δ) x| ≤ NN q δ x := (le_max_right _ _).trans (le_max_right _ _)
  unfold ell
  rw [abs_le] at *
  constructor <;> linarith [e1.1, e1.2, e3.1, e3.2, e2.1, e2.2]

lemma norm_le_NN {q δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 7) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * NN q δ x := by
  set u := Real.pi * δ with hu
  have hu0 : 0 < u := by positivity
  refine ⟨2 * (1 + 2 / u + 16 / u ^ 2), by positivity, fun x => ?_⟩
  obtain ⟨A, P, Q, -, hx, hP, hQ, hA⟩ := coeff_bound (q := q) hδ hδ' x
  rw [← hu] at hP hQ
  rw [← le_div_iff₀ hu0] at hP
  rw [← le_div_iff₀ (by positivity)] at hQ
  calc ‖x‖ ≤ 2 * (|A| + |P| + |Q|) := hx
    _ ≤ 2 * (NN q δ x + 2 * NN q δ x / u + 2 * (8 * NN q δ x / u ^ 2)) := by linarith
    _ = _ := by ring

lemma bern_aux (m d δ : ℝ) (hδ : δ ≠ 0) :
    10 * m / (Real.pi * δ) * (2 * Real.pi * d) = 20 * (d / δ) * m := by
  have := Real.pi_ne_zero
  field_simp
  ring

lemma bern_core {A P Q a b u m : ℝ} (hu0 : 0 < u) (hau : |a| ≤ u) (hbu : |b| ≤ u)
    (hP : |P| * u ≤ 2 * m) (hQ : |Q| * u ^ 2 ≤ 8 * m) :
    |(A + P * Real.sin a + Q * Real.cos a) - (A + P * Real.sin b + Q * Real.cos b)|
      ≤ 10 * m / u * |a - b| := by
  have hsin : |Real.sin a - Real.sin b| ≤ |a - b| := by
    rw [Real.sin_sub_sin, abs_mul, abs_mul]
    have h3 := Real.abs_sin_le_abs (x := (a - b) / 2)
    have h4 := Real.abs_cos_le_one ((a + b) / 2)
    rw [abs_div, abs_two] at h3
    rw [abs_two]
    nlinarith [abs_nonneg (Real.sin ((a - b) / 2)), abs_nonneg (Real.cos ((a + b) / 2))]
  have hcos : |Real.cos a - Real.cos b| ≤ u * |a - b| := by
    rw [Real.cos_sub_cos, abs_mul, abs_mul]
    have h3 := Real.abs_sin_le_abs (x := (a - b) / 2)
    have h4 := Real.abs_sin_le_abs (x := (a + b) / 2)
    have h5 := abs_add_le a b
    rw [abs_div, abs_two] at h3 h4
    rw [abs_neg, abs_two]
    have h6 : |Real.sin ((a + b) / 2)| ≤ u := by linarith
    have h7 := mul_le_mul h6 h3 (abs_nonneg _) hu0.le
    linarith
  have key : |(A + P * Real.sin a + Q * Real.cos a) - (A + P * Real.sin b + Q * Real.cos b)|
      ≤ (|P| + |Q| * u) * |a - b| := by
    rw [show A + P * Real.sin a + Q * Real.cos a - (A + P * Real.sin b + Q * Real.cos b)
      = P * (Real.sin a - Real.sin b) + Q * (Real.cos a - Real.cos b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ |P| * |a - b| + |Q| * (u * |a - b|) :=
          add_le_add (mul_le_mul_of_nonneg_left hsin (abs_nonneg P))
            (mul_le_mul_of_nonneg_left hcos (abs_nonneg Q))
      _ = _ := by ring
  have h6 : |P| + |Q| * u ≤ 10 * m / u := by
    rw [le_div_iff₀ hu0]
    calc _ = |P| * u + |Q| * u ^ 2 := by ring
      _ ≤ _ := by linarith
  exact key.trans (mul_le_mul_of_nonneg_right h6 (abs_nonneg _))

/-- Bernstein-type estimate on the arc `[q, q+δ]`, uniform in `δ`. -/
lemma bernstein {q δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 7) (x : R3) {s t : ℝ}
    (hs : s ∈ Icc q (q + δ)) (ht : t ∈ Icc q (q + δ)) :
    |rho s x - rho t x| ≤ 20 * (|s - t| / δ) * NN q δ x := by
  obtain ⟨A, P, Q, h, -, hP, hQ, -⟩ := coeff_bound (q := q) hδ hδ' x
  have h1 := h (s - (q + δ / 2))
  have h2 := h (t - (q + δ / 2))
  rw [add_sub_cancel] at h1 h2
  have hpi := Real.pi_pos
  have hb : ∀ y ∈ Icc q (q + δ), |2 * Real.pi * (y - (q + δ / 2))| ≤ Real.pi * δ := by
    intro y hy
    rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2]
  have h3 := bern_core (A := A) (by positivity) (hb s hs) (hb t ht) hP hQ
  rw [← h1, ← h2, show 2 * Real.pi * (s - (q + δ / 2)) - 2 * Real.pi * (t - (q + δ / 2))
    = 2 * Real.pi * (s - t) by ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    bern_aux _ _ _ hδ.ne'] at h3
  exact h3

/-- If the functional is smaller than the norm then `θ ↦ ρ_θ(x)` vanishes on the arc. -/
lemma exists_zero {q δ : ℝ} (hδ : 0 < δ) (x : R3) (h : |ell q δ x| < NN q δ x) :
    ∃ t ∈ Icc q (q + δ), rho t x = 0 := by
  have hc : Continuous fun t => rho t x :=
    continuous_rho.comp (continuous_id.prodMk continuous_const)
  by_contra hne
  push Not at hne
  have hq : q ∈ Icc q (q + δ) := ⟨le_rfl, by linarith⟩
  have hm : q + δ / 2 ∈ Icc q (q + δ) := ⟨by linarith, by linarith⟩
  have hr : q + δ ∈ Icc q (q + δ) := ⟨by linarith, le_rfl⟩
  have hpc := isPreconnected_Icc (a := q) (b := q + δ)
  have same : ∀ s ∈ Icc q (q + δ), ∀ t ∈ Icc q (q + δ), rho s x < 0 → 0 < rho t x → False := by
    intro s hs t ht h1 h2
    obtain ⟨z, hz, hz0⟩ := hpc.intermediate_value hs ht hc.continuousOn ⟨h1.le, h2.le⟩
    exact hne z hz hz0
  unfold ell NN at h
  rcases lt_or_gt_of_ne (hne _ hq) with h1 | h1
  · have h2 := not_lt.1 fun h' => same _ hq _ hm h1 h'
    have h3 := not_lt.1 fun h' => same _ hq _ hr h1 h'
    rw [abs_of_neg h1, abs_of_nonpos h2, abs_of_nonpos h3, abs_of_nonpos (by linarith)] at h
    rcases lt_max_iff.1 h with h | h
    · linarith
    · rcases lt_max_iff.1 h with h | h <;> linarith
  · have h2 := not_lt.1 fun h' => same _ hm _ hq h' h1
    have h3 := not_lt.1 fun h' => same _ hr _ hq h' h1
    rw [abs_of_pos h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg (by linarith)] at h
    rcases lt_max_iff.1 h with h | h
    · linarith
    · rcases lt_max_iff.1 h with h | h <;> linarith

/-- Vitali-type cone lemma. -/
lemma cone_lemma {X : Type*} [MeasurableSpace X] (μ : Measure X) (N : X → X → ℝ) (l : X → ℝ)
    (_h0 : ∀ x y, 0 ≤ N x y) (hsym : ∀ x y, N x y = N y x)
    (htri : ∀ x y z, N x z ≤ N x y + N y z) (hl : ∀ x y, |l x - l y| ≤ 3 * N x y)
    (A : Set X) (lam r1 : ℝ) (hlam : 0 ≤ lam)
    (hcone : ∀ a ∈ A, ∀ r, 0 < r → r ≤ r1 →
      μ {x | N x a ≤ r ∧ |l x - l a| < N x a} ≤ ENNReal.ofReal (lam * r))
    (hnull : ∀ F ⊆ A, (∀ x ∈ F, ∀ y ∈ F, N x y ≤ 3 * |l x - l y|) → μ F = 0)
    (z : X) (r : ℝ) (hr : 0 < r) (hr1 : 4 * r ≤ r1) :
    μ (A ∩ {x | N x z ≤ r}) ≤ ENNReal.ofReal (700 * lam * r) := by
  classical
  set A0 := A ∩ {x | N x z ≤ r} with hA0
  set F := {a ∈ A0 | ∀ x ∈ A0, N x a ≤ 3 * |l x - l a|} with hF
  have hFn : μ F = 0 := hnull F (fun x hx => hx.1.1) (fun x hx y hy => hy.2 x hx.1)
  have hdiam : ∀ x ∈ A0, ∀ a ∈ A0, N x a ≤ 2 * r := by
    intro x hx a ha
    have h1 : N x z ≤ r := hx.2
    have h2 : N a z ≤ r := ha.2
    have h3 := htri x z a
    rw [hsym z a] at h3
    linarith
  have hH : ∀ a : X, ∃ H : ℝ, a ∈ A0 \ F → (0 < H ∧ H ≤ 2 * r ∧
      (∃ b ∈ A0, 3 / 4 * H ≤ N b a ∧ 3 * |l b - l a| < N b a) ∧
      ∀ x ∈ A0, 3 * |l x - l a| < N x a → N x a ≤ H) := by
    intro a
    by_cases ha : a ∈ A0 \ F
    swap
    · exact ⟨0, fun h => absurd h ha⟩
    set S := (fun x => N x a) '' {x ∈ A0 | 3 * |l x - l a| < N x a} with hS
    have hbdd : BddAbove S := ⟨2 * r, by rintro _ ⟨x, hx, rfl⟩; exact hdiam x hx.1 a ha.1⟩
    have hne : ∃ x ∈ A0, 3 * |l x - l a| < N x a := by
      by_contra hcon
      push Not at hcon
      exact ha.2 ⟨ha.1, hcon⟩
    obtain ⟨x0, hx0, hx0'⟩ := hne
    have hx0S : N x0 a ∈ S := ⟨x0, ⟨hx0, hx0'⟩, rfl⟩
    have hpos : 0 < sSup S := by
      have := le_csSup hbdd hx0S
      have := abs_nonneg (l x0 - l a)
      linarith
    refine ⟨sSup S, fun _ => ⟨hpos, ?_, ?_, ?_⟩⟩
    · exact csSup_le ⟨_, hx0S⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hdiam x hx.1 a ha.1)
    · obtain ⟨_, ⟨b, hb, rfl⟩, hb'⟩ := exists_lt_of_lt_csSup ⟨_, hx0S⟩
        (show 3 / 4 * sSup S < sSup S by linarith)
      exact ⟨b, hb.1, hb'.le, hb.2⟩
    · intro x hx hx'
      exact le_csSup hbdd ⟨x, ⟨hx, hx'⟩, rfl⟩
  choose H hH using hH
  obtain ⟨u, hu, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (A0 \ F) l (fun a => H a / 60) (2 * r / 60)
    (fun a ha => by have := (hH a ha).2.1; linarith) 5 (by norm_num)
  have hucount : u.Countable := by
    refine hdisj.countable_of_nonempty_interior fun a ha => ?_
    have := (hH a (hu ha)).1
    exact ⟨l a, ball_subset_interior_closedBall (mem_ball_self (by linarith))⟩
  -- strip bound
  have hstrip : ∀ a ∈ u, μ {x ∈ A0 | |l x - l a| ≤ H a / 12} ≤ ENNReal.ofReal (3 * lam * H a) := by
    intro a ha
    obtain ⟨hp, hle, ⟨b, hb, hb1, hb2⟩, hsup⟩ := hH a (hu ha)
    have haA := (hu ha).1
    have hsub : {x ∈ A0 | |l x - l a| ≤ H a / 12} ⊆
        {x | N x a ≤ H a ∧ |l x - l a| < N x a} ∪
        {x | N x b ≤ 2 * H a ∧ |l x - l b| < N x b} := by
      rintro x ⟨hx, hxa⟩
      by_cases hc : 3 * |l x - l a| < N x a
      · left
        exact ⟨hsup x hx hc, by have := abs_nonneg (l x - l a); linarith⟩
      · right
        push Not at hc
        have hba := hsup b hb hb2
        have t1 := htri b x a
        have t2 := htri x a b
        have t3 := abs_sub_le (l x) (l a) (l b)
        rw [abs_sub_comm (l a) (l b)] at t3
        rw [hsym b x] at t1
        rw [hsym a b] at t2
        constructor <;> linarith
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (hcone a haA.1 _ hp (by linarith))
      (hcone b hb.1 (2 * H a) (by linarith) (by linarith))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq; congr 1; ring
  have hcover : A0 ⊆ F ∪ ⋃ a ∈ u, {x ∈ A0 | |l x - l a| ≤ H a / 12} := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · right
      obtain ⟨b, hb, hb'⟩ := hcov x ⟨hx, hxF⟩
      have hp := (hH x ⟨hx, hxF⟩).1
      have := hb' (mem_closedBall_self (by linarith))
      rw [mem_closedBall, Real.dist_eq] at this
      simp only [mem_iUnion]
      exact ⟨b, hb, hx, by linarith⟩
  have hsum : ∑' a : u, ENNReal.ofReal (H a / 30) ≤ ENNReal.ofReal (7 * r) := by
    have e : ∀ a : u, ENNReal.ofReal (H a / 30) = volume (closedBall (l a) (H a / 60)) := by
      intro a; rw [Real.volume_closedBall]; congr 1; ring
    simp_rw [e]
    have : Countable u := hucount.to_subtype
    have hd2 : Pairwise (Function.onFun Disjoint
        fun a : u => closedBall (l (a : X)) (H (a : X) / 60)) :=
      fun a b hab => hdisj a.2 b.2 (fun h => hab (Subtype.ext h))
    rw [← measure_iUnion hd2 (fun a => measurableSet_closedBall)]
    refine (measure_mono (iUnion_subset fun a => ?_)).trans
      ((Real.volume_closedBall (l z) (7 / 2 * r)).le.trans (le_of_eq (by congr 1; ring)))
    intro y hy
    have haA := (hu a.2).1
    have h1 : N a z ≤ r := haA.2
    have h2 := hl a z
    have h3 := (hH a (hu a.2)).2.1
    rw [mem_closedBall, Real.dist_eq] at *
    have := abs_sub_le y (l a) (l z)
    linarith
  calc μ A0 ≤ μ F + μ (⋃ a ∈ u, {x ∈ A0 | |l x - l a| ≤ H a / 12}) :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ 0 + ∑' a : u, ENNReal.ofReal (3 * lam * H a) := by
        rw [hFn]
        refine add_le_add le_rfl ((measure_biUnion_le μ hucount _).trans ?_)
        exact tsum_le_tsum fun a => hstrip a a.2
    _ = ENNReal.ofReal (90 * lam) * ∑' a : u, ENNReal.ofReal (H a / 30) := by
        rw [zero_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun a => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (90 * lam) * ENNReal.ofReal (7 * r) := by gcongr
    _ = ENNReal.ofReal (630 * lam * r) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hlam hr.le])

/-- Density lemma: a set of finite length on which `μH[1]` has small density in the
(possibly smaller) gauge `N` is null. -/
lemma density_lemma {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (N : X → X → ℝ) (hN : ∀ x y, N x y ≤ dist x y) (E A : Set X) (hAE : A ⊆ E)
    (hE : μH[1] E ≠ ∞) (r2 : ℝ) (hr2 : 0 < r2)
    (h : ∀ a ∈ A, ∀ r, 0 < r → r ≤ r2 →
      μH[1] (A ∩ {x | N x a ≤ r}) ≤ ENNReal.ofReal (r / 2)) : μH[1] A = 0 := by
  have hA : μH[1] A ≠ ∞ := ne_top_of_le_ne_top hE (measure_mono hAE)
  have h' : ∀ a ∈ A, ∀ r, 0 ≤ r → r < r2 →
      μH[1] (A ∩ {x | N x a ≤ r}) ≤ ENNReal.ofReal (r / 2) := by
    intro a ha r hr hr'
    rcases hr.lt_or_eq with hr0 | rfl
    · exact h a ha r hr0 hr'.le
    · have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r / 2)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (0 / 2))) :=
        ((ENNReal.continuous_ofReal.comp (continuous_id.div_const 2)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hr2] with s hs
      have hss : A ∩ {x | N x a ≤ 0} ⊆ A ∩ {x | N x a ≤ s} :=
        fun x hx => ⟨hx.1, le_trans hx.2 hs.1.le⟩
      exact (measure_mono hss).trans (h a ha s hs.1 hs.2.le)
  have key : μH[1] A ≤ μH[1] A / 2 := by
    conv_rhs => rw [Measure.hausdorffMeasure_apply]
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    refine le_iSup₂_of_le (ENNReal.ofReal (r2 / 2)) (by simpa using hr2) ?_
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun hd => ?_
    have hAt : A ⊆ ⋃ n, A ∩ t n := by rw [← inter_iUnion]; exact subset_inter le_rfl ht
    rw [mul_comm]
    refine (mul_le_mul_right ((measure_mono hAt).trans (measure_iUnion_le _)) 2).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    rcases (A ∩ t n).eq_empty_or_nonempty with he | ⟨a, ha, hat⟩
    · simp [he]
    refine le_iSup_of_le ⟨a, hat⟩ ?_
    have hfin : ediam (t n) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hd n)
    have hlt : diam (t n) < r2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd n)
      rw [ENNReal.toReal_ofReal (by linarith)] at this
      change (ediam (t n)).toReal < r2
      linarith
    have hsub : A ∩ t n ⊆ A ∩ {x | N x a ≤ diam (t n)} := fun x hx =>
      ⟨hx.1, (hN x a).trans (dist_le_diam_of_mem' hfin hx.2 hat)⟩
    calc _ ≤ 2 * ENNReal.ofReal (diam (t n) / 2) := by
          gcongr
          exact (measure_mono hsub).trans (h' a ha _ diam_nonneg hlt)
      _ = ediam (t n) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          exact ENNReal.ofReal_toReal hfin
      _ ≤ _ := by simp
  by_contra hne
  exact absurd key (not_le.2 (ENNReal.half_lt_self hne hA))

/-- Fibres of a 1-Lipschitz function on a set of finite length are a.e. finite. -/
lemma finite_fibre {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → ℝ) (hf : LipschitzWith 1 f) (E : Set X) (hE : μH[1] E ≠ ∞) :
    ∀ᵐ y : ℝ, (E ∩ f ⁻¹' {y}).Finite := by
  have hc : ∀ n : ℕ, ∃ t : ℕ → Set X, E ⊆ (⋃ i, t i) ∧
      (∀ i, ediam (t i) ≤ ENNReal.ofReal (1 / (n + 1))) ∧
      ∑' i, volume (closure (f '' t i)) ≤ μH[1] E + 1 := by
    intro n
    have h1 : (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n)
        (_ : ∀ i, ediam (t i) ≤ ENNReal.ofReal (1 / (n + 1))),
          ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1:ℝ)) < μH[1] E + 1 := by
      refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right hE one_ne_zero)
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂_of_le (ENNReal.ofReal (1 / (n + 1))) (by simp; positivity) le_rfl
    simp only [iInf_lt_iff] at h1
    obtain ⟨t, ht, hd, hlt⟩ := h1
    refine ⟨t, ht, hd, le_trans (tsum_le_tsum fun i => ?_) hlt.le⟩
    rcases (t i).eq_empty_or_nonempty with he | he
    · simp [he]
    refine le_iSup_of_le he ?_
    refine (Real.volume_le_diam _).trans ?_
    rw [ediam_closure]
    simpa using hf.ediam_image_le (t i)
  choose t ht hd hs using hc
  let g : ℕ → ℝ → ℝ≥0∞ := fun n y => ∑' i, (closure (f '' t n i)).indicator 1 y
  have hgm : ∀ n, Measurable (g n) := fun n =>
    Measurable.tsum fun i => measurable_one.indicator isClosed_closure.measurableSet
  have hgi : ∀ n, ∫⁻ y, g n y ≤ μH[1] E + 1 := by
    intro n
    simp only [g]
    rw [lintegral_tsum fun i =>
      (measurable_one.indicator isClosed_closure.measurableSet).aemeasurable]
    refine le_trans (le_of_eq ?_) (hs n)
    refine tsum_congr fun i => ?_
    rw [lintegral_indicator_one isClosed_closure.measurableSet]
  have hfat : ∫⁻ y, liminf (fun n => g n y) atTop ≤ μH[1] E + 1 := by
    refine (lintegral_liminf_le hgm).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall hgi)).trans ?_
    simp
  have hae := ae_lt_top (Measurable.liminf hgm) (ne_top_of_le_ne_top (by simp [hE]) hfat)
  filter_upwards [hae] with y hy
  by_contra hinf
  refine hy.ne (ENNReal.eq_top_of_forall_nnreal_le fun c => ?_)
  obtain ⟨k, hk⟩ := exists_nat_ge c
  obtain ⟨s, hsub, hcard⟩ := (show (E ∩ f ⁻¹' {y}).Infinite from hinf).exists_subset_card_eq k
  refine le_trans (by exact_mod_cast hk : (c : ℝ≥0∞) ≤ (k : ℝ≥0∞)) ?_
  -- separation
  have hsep : ∀ᶠ n : ℕ in atTop, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (1 : ℝ) / (n + 1) < dist a b := by
    rw [Filter.eventually_all_finset]
    intro a _
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases hab : a = b
    · simp [hab]
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [this.eventually_lt_const (dist_pos.2 hab)] with n hn _ using hn
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hsep] with n hn
  have hcov : ∀ a : X, ∃ i, a ∈ s → a ∈ t n i := by
    intro a
    by_cases ha : a ∈ s
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (ht n (hsub ha).1)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose φ hφ using hcov
  have hinj : Set.InjOn φ s := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hφ a ha
    have h2 := hφ b hb
    rw [hab] at h1
    have h3 := (edist_le_ediam_of_mem h1 h2).trans (hd n (φ b))
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    exact absurd (hn a ha b hb hne) (not_lt.2 h3)
  calc (k : ℝ≥0∞) = ∑ i ∈ s.image φ, 1 := by
        rw [Finset.sum_const, Finset.card_image_of_injOn hinj, hcard]; simp
    _ ≤ ∑ i ∈ s.image φ, (closure (f '' t n i)).indicator 1 y := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
        have : y ∈ closure (f '' t n (φ a)) := subset_closure ⟨a, hφ a ha, (hsub ha).2⟩
        rw [indicator_of_mem this]; simp
    _ ≤ g n y := sum_le_tsum _

/-- A finite measure on the line has a.e. finite upper derivative. -/
lemma upper_derivative (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ y : ℝ, ∃ n : ℕ, ∀ s : ℝ, 0 < s → ν (closedBall y s) ≤ ENNReal.ofReal (n * s) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_lt_top volume] with y h1 h2
  obtain ⟨K, hK1, hK2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  have h3 := h1.eventually_lt_const hK1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3
  obtain ⟨ε, hε, h3⟩ := h3
  obtain ⟨n, hn⟩ := exists_nat_ge (max (2 * (K : ℝ)) (ν.real univ / (ε / 2)))
  refine ⟨n, fun s hs => ?_⟩
  by_cases hsε : s < ε
  · have h4 := (h3 (by simpa [abs_of_pos hs] using hsε : dist s 0 < ε) hs).le
    rw [Real.volume_closedBall, ENNReal.div_le_iff (by simpa using hs) ENNReal.ofReal_ne_top] at h4
    refine h4.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (le_max_left _ _).trans hn
    nlinarith
  · push Not at hsε
    refine (measure_mono (subset_univ _)).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν univ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := (le_max_right _ _).trans hn
    rw [div_le_iff₀ (by positivity)] at h5
    change ν.real univ ≤ _
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
/-- `Γ ⊆ ℝ³` is a Lipschitz graph (over the line spanned by the unit vector `v`): it is
`{g(t) : t ∈ ℝ}` with `g` Lipschitz and `g(t) · v = t`, that is `g(t) = t v + A(t)` with
`A : ℝ → v^⊥` Lipschitz. -/
def IsLipschitzGraph (Γ : Set R3) : Prop :=
  ∃ v : R3, ‖v‖ = 1 ∧ ∃ (K : ℝ≥0) (g : ℝ → R3), LipschitzWith K g ∧
    (∀ t, ⟪g t, v⟫ = t) ∧ Γ = range g

/-- `E` is purely 1-unrectifiable: `H¹(E ∩ Γ) = 0` for every Lipschitz graph `Γ`
(Definition 2.2 of the source, in `ℝ³`). -/
def PurelyUnrectifiable (E : Set R3) : Prop :=
  ∀ Γ : Set R3, IsLipschitzGraph Γ → μH[1] (E ∩ Γ) = 0

/-- Sets whose differences avoid the cone around a plane lie on a Lipschitz graph. -/
lemma null_of_cone {E F : Set R3} (hE : PurelyUnrectifiable E) (hFE : F ⊆ E)
    {q δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 7)
    (hF : ∀ x ∈ F, ∀ y ∈ F, NN q δ (x - y) ≤ 3 * |ell q δ x - ell q δ y|) :
    μH[1] F = 0 := by
  obtain ⟨C, hC, hCN⟩ := norm_le_NN (q := q) hδ hδ'
  set w : R3 := gam q + gam (q + δ / 2) + gam (q + δ) with hw
  have hell : ∀ x, ell q δ x = ⟪x, w⟫ := fun x => by
    simp only [ell, rho, hw, inner_add_right]
  have hw0 : w ≠ 0 := by
    intro h
    have h2 : w 2 = 0 := by rw [h]; rfl
    simp [hw, gam] at h2
    have : 0 < (√2 : ℝ)⁻¹ := by positivity
    linarith
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set v : R3 := ‖w‖⁻¹ • w with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  have hlv : ∀ x, ell q δ x = ‖w‖ * ⟪x, v⟫ := fun x => by
    rw [hell, hv, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul]
  set φ : R3 → ℝ := fun x => ⟪x, v⟫ with hφ
  have hanti : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ (3 * C * ‖w‖) * |φ x - φ y| := by
    intro x hx y hy
    have h1 := hCN (x - y)
    have h2 := hF x hx y hy
    rw [hlv, hlv, ← mul_sub, abs_mul, abs_of_pos hwn] at h2
    calc _ ≤ C * (3 * (‖w‖ * |φ x - φ y|)) := h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
      _ = _ := by ring
  set f : ℝ → R3 := Function.invFunOn φ F with hf
  have hff : ∀ x ∈ F, f (φ x) = x := by
    intro x hx
    have h1 : f (φ x) ∈ F := Function.invFunOn_mem ⟨x, hx, rfl⟩
    have h2 : φ (f (φ x)) = φ x := Function.invFunOn_eq ⟨x, hx, rfl⟩
    have h3 := hanti _ h1 _ hx
    rw [h2, sub_self, abs_zero, mul_zero] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  have hflip : LipschitzOnWith (Real.toNNReal (3 * C * ‖w‖)) f (φ '' F) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hff x hx, hff y hy, dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact hanti x hx y hy
  obtain ⟨g, hg, hgf⟩ := hflip.extend_finite_dimension
  set L := lipschitzExtensionConstant R3 * Real.toNNReal (3 * C * ‖w‖) with hL
  let G : ℝ → R3 := fun t => g t + (t - ⟪g t, v⟫) • v
  have hvv : ⟪v, v⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv1]; norm_num
  have hG : LipschitzWith (L + (1 + L)) G := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have h1 := hg.dist_le_mul s t
    rw [dist_eq_norm] at h1 ⊢
    rw [Real.dist_eq] at h1 ⊢
    have h2 : G s - G t = (g s - g t) + ((s - t) - ⟪g s - g t, v⟫) • v := by
      simp only [G, inner_sub_left, sub_smul]; abel
    have h3 := abs_real_inner_le_norm (g s - g t) v
    rw [hv1, mul_one] at h3
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv1, mul_one, Real.norm_eq_abs]
    have h4 := abs_sub (s - t) ⟪g s - g t, v⟫
    push_cast
    nlinarith
  have hsub : F ⊆ E ∩ range G := by
    intro x hx
    refine ⟨hFE hx, φ x, ?_⟩
    have : g (φ x) = x := by rw [← hgf ⟨x, hx, rfl⟩, hff x hx]
    simp only [G, this]
    simp [φ]
  refine measure_mono_null hsub (hE _ ⟨v, hv1, _, G, hG, fun t => ?_, rfl⟩)
  simp only [G, inner_add_left, inner_smul_left, hvv]
  simp

/-- `θ` is good for `a`, with constant `n`. -/
def Good (E : Set R3) (n : ℕ) (a : R3) (θ : ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → (μH[1].restrict E) {x | |rho θ (x - a)| ≤ s} ≤ ENNReal.ofReal (n * s)) ∧
  ∀ x ∈ E, ‖x - a‖ ≤ 1 / (n + 1) → rho θ (x - a) = 0 → x = a

/-- The key estimate: small mass near the cone of directions killed by the arc. -/
lemma cone_estimate {E : Set R3} (hEm : MeasurableSet E) {q δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 7)
    {n : ℕ} {a : R3} {G : Set ℝ} (hGm : MeasurableSet G) (hG : ∀ θ ∈ G, Good E n a θ)
    {η : ℝ} (hη1 : η ≤ 1) (hη : volume (Icc q (q + δ) \ G) < ENNReal.ofReal (η * δ))
    {C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * NN q δ x) (hC0 : 0 < C)
    {r : ℝ} (hr : 0 < r) (hr1 : C * r ≤ 1 / (n + 1)) :
    (μH[1].restrict E) {x | NN q δ (x - a) ≤ r ∧ |ell q δ x - ell q δ a| < NN q δ (x - a)}
      ≤ ENNReal.ofReal (140 * n * η * r) := by
  have hη0 : 0 < η * δ := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hη
    exact absurd hη (by simp)
  set J := Icc q (q + δ) with hJ
  have hJm : MeasurableSet J := measurableSet_Icc
  have hJv : volume J = ENNReal.ofReal δ := by rw [hJ, Real.volume_Icc]; congr 1; ring
  -- a compact subset of the good part
  obtain ⟨K, hKG, hKc, hK⟩ : ∃ K ⊆ J ∩ G, IsCompact K ∧
      volume (J \ K) < ENNReal.ofReal (η * δ) := by
    have hpos : ENNReal.ofReal (η * δ) - volume (J \ G) ≠ 0 := (tsub_pos_of_lt hη).ne'
    obtain ⟨K, hK1, hK2, hK3⟩ := (hJm.inter hGm).exists_isCompact_sdiff_lt
      (ne_top_of_le_ne_top (by rw [hJv]; exact ENNReal.ofReal_ne_top)
        (measure_mono (inter_subset_left (t := G)) : volume (J ∩ G) ≤ volume J)) hpos
    refine ⟨K, hK1, hK2, ?_⟩
    have hsub : J \ K ⊆ (J \ G) ∪ ((J ∩ G) \ K) := by
      intro x hx
      by_cases hxG : x ∈ G
      · exact Or.inr ⟨⟨hx.1, hxG⟩, hx.2⟩
      · exact Or.inl ⟨hx.1, hxG⟩
    calc _ ≤ volume (J \ G) + volume ((J ∩ G) \ K) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ < volume (J \ G) + (ENNReal.ofReal (η * δ) - volume (J \ G)) :=
          ENNReal.add_lt_add_left hη.ne_top hK3
      _ = _ := add_tsub_cancel_of_le hη.le
  have hKne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sdiff_empty, hJv, ENNReal.ofReal_lt_ofReal_iff hη0] at hK
    nlinarith
  set d : ℝ → ℝ := fun t => infDist t K with hd
  have hdpos : ∀ t ∈ J \ K, 0 < d t := fun t ht =>
    (hKc.isClosed.notMem_iff_infDist_pos hKne).1 ht.2
  have hdle : ∀ t ∈ J \ K, d t ≤ δ := by
    intro t ht
    obtain ⟨p, hp⟩ := hKne
    refine (infDist_le_dist_of_mem hp).trans ?_
    have hpJ := (hKG hp).1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1.1, ht.1.2, hpJ.1, hpJ.2]
  obtain ⟨u, hu, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (J \ K) (fun t : ℝ => t) (fun t => d t / 2) (δ / 2)
    (fun t ht => by have := hdle t ht; linarith) 5 (by norm_num)
  have hucount : u.Countable := by
    refine hdisj.countable_of_nonempty_interior fun t ht => ?_
    have := hdpos t (hu ht)
    exact ⟨t, ball_subset_interior_closedBall (mem_ball_self (by linarith))⟩
  have : Countable u := hucount.to_subtype
  have hsum : ∑' b : u, ENNReal.ofReal (d b / 2) ≤ ENNReal.ofReal (η * δ) := by
    have hd2 : Pairwise (Function.onFun Disjoint
        fun b : u => closedBall (b : ℝ) (d (b : ℝ) / 2) ∩ J) :=
      fun a b hab => (hdisj a.2 b.2 (fun h => hab (Subtype.ext h))).mono
        inter_subset_left inter_subset_left
    have hle : ∀ b : u, ENNReal.ofReal (d b / 2) ≤ volume (closedBall (b : ℝ) (d b / 2) ∩ J) := by
      intro b
      have hb := hu b.2
      have h1 := hdpos b hb
      have h2 := hdle b hb
      by_cases hc : (b : ℝ) ≤ q + δ / 2
      · have hs : Icc (b : ℝ) (b + d b / 2) ⊆ closedBall (b : ℝ) (d b / 2) ∩ J := by
          intro y hy
          rw [Real.closedBall_eq_Icc]
          exact ⟨⟨by linarith [hy.1], hy.2⟩, by linarith [hy.1, hb.1.1], by linarith [hy.2]⟩
        refine le_trans (le_of_eq ?_) (measure_mono hs)
        rw [Real.volume_Icc]; congr 1; ring
      · push Not at hc
        have hs : Icc (b - d b / 2 : ℝ) b ⊆ closedBall (b : ℝ) (d b / 2) ∩ J := by
          intro y hy
          rw [Real.closedBall_eq_Icc]
          exact ⟨⟨hy.1, by linarith [hy.2]⟩, by linarith [hy.1], by linarith [hy.2, hb.1.2]⟩
        refine le_trans (le_of_eq ?_) (measure_mono hs)
        rw [Real.volume_Icc]; congr 1; ring
    refine (tsum_le_tsum hle).trans ?_
    rw [← measure_iUnion hd2 (fun a => measurableSet_closedBall.inter hJm)]
    refine (measure_mono (iUnion_subset fun b => ?_)).trans hK.le
    rintro y ⟨hy, hyJ⟩
    refine ⟨hyJ, fun hyK => ?_⟩
    have h1 := hdpos b (hu b.2)
    have h2 : d b ≤ dist (b : ℝ) y := infDist_le_dist_of_mem hyK
    rw [mem_closedBall, dist_comm] at hy
    linarith
  have hp : ∀ b : ℝ, ∃ p ∈ K, d b = dist b p := fun b => hKc.exists_infDist_eq_dist hKne b
  choose p hpK hpd using hp
  set S := {x | NN q δ (x - a) ≤ r ∧ |ell q δ x - ell q δ a| < NN q δ (x - a)} with hS
  have hSsub : S ∩ E ⊆ ⋃ b : u, {x | |rho (p b) (x - a)| ≤ 70 * d b * r / δ} := by
    rintro x ⟨⟨hx1, hx2⟩, hxE⟩
    rw [← ell_sub] at hx2
    obtain ⟨t, htJ, ht0⟩ := exists_zero hδ (x - a) hx2
    have htK : t ∉ K := by
      intro htK
      have h1 := (hG t (hKG htK).2).2 x hxE
        ((hC _).trans ((mul_le_mul_of_nonneg_left hx1 hC0.le).trans hr1)) ht0
      rw [h1, sub_self] at hx2
      have h3 := NN_le q δ 0
      rw [norm_zero] at h3
      linarith [abs_nonneg (ell q δ 0)]
    obtain ⟨b, hb, hb'⟩ := hcov t ⟨htJ, htK⟩
    have htb := hb' (mem_closedBall_self (by linarith [hdpos t ⟨htJ, htK⟩]))
    rw [mem_closedBall] at htb
    refine mem_iUnion.2 ⟨⟨b, hb⟩, ?_⟩
    have h1 := bernstein hδ hδ' (x - a) (hKG (hpK b)).1 htJ
    rw [ht0, sub_zero] at h1
    have h2 : |p b - t| ≤ 7 / 2 * d b := by
      have h3 := dist_triangle (p b) b t
      rw [dist_comm (p b) b, ← hpd b, dist_comm b t] at h3
      rw [← Real.dist_eq]
      linarith
    have hd0 := hdpos b (hu hb)
    calc |rho (p b) (x - a)| ≤ 20 * (|p b - t| / δ) * NN q δ (x - a) := h1
      _ ≤ 20 * ((7 / 2 * d b) / δ) * r := by
          have := NN_nonneg q δ (x - a)
          gcongr
      _ = 70 * d b * r / δ := by ring
  rw [Measure.restrict_apply' hEm]
  have hrw : ∀ T : Set R3, μH[1] (T ∩ E) = (μH[1].restrict E) T :=
    fun T => (Measure.restrict_apply' hEm).symm
  have hSS : S ∩ E ⊆ (⋃ b : u, {x | |rho (p b) (x - a)| ≤ 70 * d b * r / δ}) ∩ E :=
    subset_inter hSsub inter_subset_right
  calc μH[1] (S ∩ E) ≤ (μH[1].restrict E) (⋃ b : u, {x | |rho (p b) (x - a)| ≤ 70 * d b * r / δ}) := by
        rw [← hrw]; exact measure_mono hSS
    _ ≤ ∑' b : u, (μH[1].restrict E) {x | |rho (p b) (x - a)| ≤ 70 * d b * r / δ} :=
        measure_iUnion_le _
    _ ≤ ∑' b : u, ENNReal.ofReal (140 * n * r / δ) * ENNReal.ofReal (d b / 2) := by
        refine tsum_le_tsum fun b => ?_
        have hd0 := hdpos b (hu b.2)
        refine ((hG _ (hKG (hpK b)).2).1 _ (by positivity)).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (140 * n * r / δ) * ENNReal.ofReal (η * δ) := by
        rw [ENNReal.tsum_mul_left]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

/-- For a fixed arc on which most angles are good, the set of base points is null. -/
lemma arc_null {E : Set R3} (hE : PurelyUnrectifiable E) (hEm : MeasurableSet E)
    (hEf : μH[1] E ≠ ∞) {q δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 7) (n : ℕ)
    (hGm : ∀ a, MeasurableSet {θ | a ∈ E ∧ Good E n a θ}) :
    μH[1] {a ∈ E | volume (Icc q (q + δ) \ {θ | a ∈ E ∧ Good E n a θ})
      < ENNReal.ofReal (1 / (200000 * (n + 1)) * δ)} = 0 := by
  set η : ℝ := 1 / (200000 * (n + 1)) with hη
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hη0 : 0 < η := by positivity
  have hηn : 200000 * (n * η) ≤ 1 := by
    rw [hη, mul_one_div, mul_div_assoc', div_le_one (by positivity)]; linarith
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; linarith
  set A := {a ∈ E | volume (Icc q (q + δ) \ {θ | a ∈ E ∧ Good E n a θ})
      < ENNReal.ofReal (η * δ)} with hA
  have hAE : A ⊆ E := fun a ha => ha.1
  obtain ⟨C, hC, hCN⟩ := norm_le_NN (q := q) hδ hδ'
  set r1 : ℝ := 1 / (n + 1) / C with hr1
  have hr10 : 0 < r1 := by positivity
  have hrs : ∀ T ⊆ E, (μH[1].restrict E) T = μH[1] T := fun T hT => by
    rw [Measure.restrict_apply' hEm, inter_eq_left.2 hT]
  refine density_lemma (fun x y => NN q δ (x - y))
    (fun x y => by rw [dist_eq_norm]; exact NN_le _ _ _) E A hAE hEf (r1 / 4) (by positivity) ?_
  intro z hz r hr hr2
  have h := cone_lemma (μH[1].restrict E) (fun x y => NN q δ (x - y)) (ell q δ)
    (fun x y => NN_nonneg _ _ _) (NN_comm q δ) (NN_tri q δ)
    (fun x y => by rw [← ell_sub]; exact ell_le _ _ _) A (140 * n * η) r1 (by positivity)
    (fun a ha s hs hs1 => cone_estimate hEm hδ hδ' (hGm a) (fun θ hθ => hθ.2) hη1 ha.2 hCN hC hs
      (by rw [hr1, le_div_iff₀ hC] at hs1; linarith))
    (fun F hF hF2 => by
      rw [hrs F (hF.trans hAE)]
      exact null_of_cone hE (hF.trans hAE) hδ hδ' hF2)
    z r hr (by linarith)
  rw [hrs _ (inter_subset_left.trans hAE)] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith

/-- Rational arcs in which a set of positive measure is very dense. -/
lemma density_arc {G : Set ℝ} (hG : MeasurableSet G) (h0 : volume G ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ (q : ℚ) (k : ℕ), volume (Icc (q : ℝ) (q + 1 / ((k : ℝ) + 7)) \ G)
      < ENNReal.ofReal (η * (1 / ((k : ℝ) + 7))) := by
  have hne : (ae (volume.restrict G)).NeBot := by
    rw [ae_neBot]; simpa using h0
  obtain ⟨x, hx⟩ := (Besicovitch.ae_tendsto_measure_inter_div volume G).exists
  have hlt : ENNReal.ofReal (1 - η / 2) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  have h1 := hx.eventually_const_lt hlt
  have h2 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 7)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop 1
    · exact mem_Ioi.2 (by positivity)
  obtain ⟨k, hk⟩ := (h2.eventually h1).exists
  set r : ℝ := 1 / ((k : ℝ) + 7) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - r < x by linarith)
  refine ⟨q, k, ?_⟩
  have hsub : Icc (q : ℝ) (q + r) \ G ⊆ closedBall x r \ G := by
    rintro y ⟨hy, hyG⟩
    rw [Real.closedBall_eq_Icc]
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hyG⟩
  refine (measure_mono hsub).trans_lt ?_
  have hB : volume (closedBall x r) = ENNReal.ofReal (2 * r) := Real.volume_closedBall x r
  have hBt : volume (closedBall x r) ≠ ∞ := by rw [hB]; exact ENNReal.ofReal_ne_top
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by rw [hB]; simpa using hr0)) (Or.inl hBt)] at hk
  have hadd := measure_inter_add_sdiff (μ := volume) (closedBall x r) hG
  rw [inter_comm] at hadd
  have hd : volume (closedBall x r \ G) ≠ ∞ := ne_top_of_le_ne_top hBt (measure_mono sdiff_subset)
  have hi : volume (G ∩ closedBall x r) ≠ ∞ :=
    ne_top_of_le_ne_top hBt (measure_mono inter_subset_right)
  rw [← ENNReal.ofReal_toReal hd, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rw [hB] at hk hadd
  have e1 := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hi hd, ENNReal.toReal_ofReal (by positivity)] at e1
  have e2 := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hi).2 hk
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] at e2
  have e4 : 1 - η / 2 ≤ (ENNReal.ofReal (1 - η / 2)).toReal := by
    rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
  have e5 := mul_le_mul_of_nonneg_right e4 (by positivity : 0 ≤ 2 * r)
  rw [← hr]
  linarith

/-- Projection along a compact set preserves closedness. -/
lemma closed_exists {P : Type*} [TopologicalSpace P] {E : Set R3} (hE : IsCompact E)
    {S : P → R3 → Prop} (hS : IsClosed {p : P × R3 | S p.1 p.2}) :
    IsClosed {p : P | ∃ x ∈ E, S p x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have : ∀ᶠ p' in 𝓝 p, ∀ x ∈ E, ¬ S p' x := by
    refine hE.eventually_forall_of_forall_eventually fun x hx => ?_
    have hmem : (p, x) ∈ {p : P × R3 | S p.1 p.2}ᶜ := fun h => hp ⟨x, hx, h⟩
    exact hS.isOpen_compl.mem_nhds hmem
  filter_upwards [this] with p' h
  rintro ⟨x, hx, h'⟩
  exact h x hx h'

lemma cont_aux : Continuous fun p : (R3 × ℝ) × R3 => rho p.1.2 (p.2 - p.1.1) := by
  have h : Continuous fun p : (R3 × ℝ) × R3 => ((p.1.2, p.2 - p.1.1) : ℝ × R3) := by fun_prop
  exact continuous_rho.comp h

lemma closed_slab {E : Set R3} (hE : IsCompact E) (n : ℕ) :
    IsClosed {p : R3 × ℝ | ∀ s : ℝ, 0 < s →
      (μH[1].restrict E) {x | |rho p.2 (x - p.1)| ≤ s} ≤ ENNReal.ofReal (n * s)} := by
  have hEm := hE.isClosed.measurableSet
  rw [← closure_subset_iff_isClosed]
  intro p hp s hs
  have key : ∀ ε : ℝ, 0 < ε → (μH[1].restrict E) {x | |rho p.2 (x - p.1)| ≤ s}
      ≤ ENNReal.ofReal (n * (s + ε)) := by
    intro ε hε
    have : ∀ᶠ p' in 𝓝 p, ∀ x ∈ E, |rho p'.2 (x - p'.1) - rho p.2 (x - p.1)| < ε := by
      refine hE.eventually_forall_of_forall_eventually fun x hx => ?_
      have hc : Continuous fun z : (R3 × ℝ) × R3 =>
          |rho z.1.2 (z.2 - z.1.1) - rho p.2 (z.2 - p.1)| := by
        have h1 : Continuous fun z : (R3 × ℝ) × R3 => ((p, z.2) : (R3 × ℝ) × R3) := by fun_prop
        have h2 := cont_aux.comp h1
        exact (cont_aux.sub h2).abs
      exact hc.continuousAt.eventually_lt_const (by simpa using hε)
    obtain ⟨p', hp'1, hp'2⟩ := (mem_closure_iff_nhds.1 hp) _ this
    refine le_trans ?_ (hp'2 (s + ε) (by linarith))
    rw [Measure.restrict_apply' hEm, Measure.restrict_apply' hEm]
    refine measure_mono ?_
    rintro x ⟨hx, hxE⟩
    refine ⟨?_, hxE⟩
    have h2 := (hp'1 x hxE).le
    have hx' : |rho p.2 (x - p.1)| ≤ s := hx
    show |rho p'.2 (x - p'.1)| ≤ s + ε
    rw [abs_le] at *
    constructor <;> linarith [h2.1, h2.2, hx'.1, hx'.2]
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (n * (s + ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (n * (s + 0)))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop :
      Continuous fun ε : ℝ => (n : ℝ) * (s + ε))).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

lemma cont_norm : Continuous fun z : (R3 × ℝ) × R3 => ‖z.2 - z.1.1‖ := by fun_prop

lemma closed_hit {E : Set R3} (hE : IsCompact E) (α β : ℝ) :
    IsClosed {p : R3 × ℝ | ∃ x ∈ E, α ≤ ‖x - p.1‖ ∧ ‖x - p.1‖ ≤ β ∧ rho p.2 (x - p.1) = 0} := by
  have h1 : IsClosed {z : (R3 × ℝ) × R3 | α ≤ ‖z.2 - z.1.1‖} :=
    isClosed_le continuous_const cont_norm
  have h2 : IsClosed {z : (R3 × ℝ) × R3 | ‖z.2 - z.1.1‖ ≤ β} :=
    isClosed_le cont_norm continuous_const
  have h3 : IsClosed {z : (R3 × ℝ) × R3 | rho z.1.2 (z.2 - z.1.1) = 0} :=
    isClosed_eq cont_aux continuous_const
  exact closed_exists hE (S := fun (p : R3 × ℝ) (x : R3) => α ≤ ‖x - p.1‖ ∧ ‖x - p.1‖ ≤ β ∧
    rho p.2 (x - p.1) = 0) (h1.inter (h2.inter h3))

lemma measurable_good {E : Set R3} (hE : IsCompact E) (n : ℕ) :
    MeasurableSet {p : R3 × ℝ | p.1 ∈ E ∧ Good E n p.1 p.2} := by
  have hEm := hE.isClosed.measurableSet
  have h1 := closed_slab hE n
  have h2 := fun m : ℕ => closed_hit hE (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 1))
  have h3 : {p : R3 × ℝ | p.1 ∈ E ∧ Good E n p.1 p.2} =
      (Prod.fst ⁻¹' E) ∩ ({p : R3 × ℝ | ∀ s : ℝ, 0 < s →
      (μH[1].restrict E) {x | |rho p.2 (x - p.1)| ≤ s} ≤ ENNReal.ofReal (n * s)} ∩
      (⋃ m : ℕ, {p : R3 × ℝ | ∃ x ∈ E, 1 / ((m : ℝ) + 1) ≤ ‖x - p.1‖ ∧
      ‖x - p.1‖ ≤ 1 / ((n : ℝ) + 1) ∧ rho p.2 (x - p.1) = 0})ᶜ) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_iUnion, Good]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro h ⟨m, x, hx, hm, hn, h0⟩
      have := h x hx hn h0
      rw [this, sub_self, norm_zero] at hm
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · intro h x hx hn h0
      by_contra hne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 hne))
      exact h ⟨m, x, hx, hm.le, hn, h0⟩
  rw [h3]
  exact (measurable_fst hEm).inter (h1.measurableSet.inter
    (MeasurableSet.iUnion fun m => (h2 m).measurableSet).compl)

/-- If the good base points are null, so is the projection. -/
lemma proj_null {E : Set R3} (hE : IsCompact E) (hEf : μH[1] E ≠ ∞) (θ : ℝ)
    (h : ∀ n, (μH[1].restrict E) {a | a ∈ E ∧ Good E n a θ} = 0) :
    volume (rho θ '' E) = 0 := by
  have hEm := hE.isClosed.measurableSet
  have : IsFiniteMeasure (μH[1].restrict E) := ⟨by simpa using hEf.lt_top⟩
  have hrm : Measurable (rho θ) := (lipschitz_rho θ).continuous.measurable
  have h1 := finite_fibre (rho θ) (lipschitz_rho θ) E hEf
  have h2 := upper_derivative ((μH[1].restrict E).map (rho θ))
  have hbad := h1.and h2
  rw [ae_iff] at hbad
  have hsub : rho θ '' E ⊆ {y | ¬ ((E ∩ rho θ ⁻¹' {y}).Finite ∧ ∃ n : ℕ, ∀ s : ℝ, 0 < s →
      ((μH[1].restrict E).map (rho θ)) (closedBall y s) ≤ ENNReal.ofReal (n * s))} ∪
      ⋃ n, rho θ '' {a | a ∈ E ∧ Good E n a θ} := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases hy : ((E ∩ rho θ ⁻¹' {rho θ a}).Finite ∧ ∃ n : ℕ, ∀ s : ℝ, 0 < s →
      ((μH[1].restrict E).map (rho θ)) (closedBall (rho θ a) s) ≤ ENNReal.ofReal (n * s))
    swap
    · exact Or.inl hy
    right
    obtain ⟨hfin, n1, hn1⟩ := hy
    have hsep : ∀ᶠ n : ℕ in atTop, ∀ x ∈ E ∩ rho θ ⁻¹' {rho θ a}, x ≠ a →
        1 / ((n : ℝ) + 1) < ‖x - a‖ := by
      rw [Filter.eventually_all_finite hfin]
      intro x _
      by_cases hxa : x = a
      · simp [hxa]
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
        (norm_pos_iff.2 (sub_ne_zero.2 hxa))] with n hn _ using hn
    obtain ⟨n, hn2, hn3⟩ := (hsep.and (eventually_ge_atTop n1)).exists
    refine mem_iUnion.2 ⟨n, a, ⟨ha, ?_, ?_⟩, rfl⟩
    · intro s hs
      have h3 := hn1 s hs
      rw [Measure.map_apply hrm measurableSet_closedBall] at h3
      have e : {x | |rho θ (x - a)| ≤ s} = rho θ ⁻¹' closedBall (rho θ a) s := by
        ext x; simp [rho_sub, Real.dist_eq]
      rw [e]
      refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (n1 : ℝ) ≤ n := by exact_mod_cast hn3
      nlinarith
    · intro x hx hxn hx0
      by_contra hne
      rw [rho_sub, sub_eq_zero] at hx0
      exact absurd (hn2 x ⟨hx, hx0⟩ hne) (not_lt.2 hxn)
  refine measure_mono_null hsub (measure_union_null hbad (measure_iUnion_null fun n => ?_))
  have h4 := h n
  have hAn : {a | a ∈ E ∧ Good E n a θ} ⊆ E := fun a ha => ha.1
  rw [Measure.restrict_apply' hEm, inter_eq_left.2 hAn] at h4
  have h5 := (lipschitz_rho θ).hausdorffMeasure_image_le (d := 1) zero_le_one
    {a | a ∈ E ∧ Good E n a θ}
  rw [h4, hausdorffMeasure_real] at h5
  simpa using h5

/-- The restricted Besicovitch–Federer theorem, for almost every real `θ`. -/
theorem main {E : Set R3} (hE : IsCompact E) (hpu : PurelyUnrectifiable E) (hEf : μH[1] E ≠ ∞) :
    ∀ᵐ θ : ℝ, volume (rho θ '' E) = 0 := by
  have hEm := hE.isClosed.measurableSet
  have : IsFiniteMeasure (μH[1].restrict E) := ⟨by simpa using hEf.lt_top⟩
  have hGm : ∀ n a, MeasurableSet {θ | a ∈ E ∧ Good E n a θ} := fun n a =>
    measurable_prodMk_left (measurable_good hE n)
  have key : ∀ n : ℕ, ∀ᵐ θ : ℝ, (μH[1].restrict E) {a | a ∈ E ∧ Good E n a θ} = 0 := by
    intro n
    have h1 : ∀ᵐ a ∂(μH[1].restrict E), ∀ᵐ θ : ℝ, ¬ (a ∈ E ∧ Good E n a θ) := by
      have hη : (0 : ℝ) < 1 / (200000 * ((n : ℝ) + 1)) := by positivity
      rw [ae_iff, Measure.restrict_apply' hEm]
      have hsub : {a | ¬ ∀ᵐ θ : ℝ, ¬ (a ∈ E ∧ Good E n a θ)} ∩ E ⊆
          ⋃ (q : ℚ) (k : ℕ), {a ∈ E | volume (Icc (q : ℝ) (q + 1 / ((k : ℝ) + 7)) \
            {θ | a ∈ E ∧ Good E n a θ})
            < ENNReal.ofReal (1 / (200000 * ((n : ℝ) + 1)) * (1 / ((k : ℝ) + 7)))} := by
        rintro a ⟨ha, haE⟩
        have h0 : volume {θ | a ∈ E ∧ Good E n a θ} ≠ 0 := by
          intro h
          apply ha
          rw [ae_iff]
          simpa only [not_not] using h
        obtain ⟨q, k, hqk⟩ := density_arc (hGm n a) h0 hη
        exact mem_iUnion₂.2 ⟨q, k, haE, hqk⟩
      refine measure_mono_null hsub (measure_iUnion_null fun q => measure_iUnion_null fun k => ?_)
      refine arc_null hpu hEm hEf (by positivity) ?_ n (hGm n)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have h2 := (Measure.ae_ae_comm (measurable_good hE n).compl).1 h1
    filter_upwards [h2] with θ hθ
    rw [ae_iff] at hθ
    simpa only [not_not] using hθ
  filter_upwards [ae_all_iff.2 key] with θ hθ using proj_null hE hEf θ hθ

/-- **Problem 5.6** of D. Dąbrowski, *Survey on Favard length and rectifiability*,
arXiv:2610.35502 (affirmative form). Let `γ(θ) = (cos 2πθ, sin 2πθ, 1)/√2` and
`ρ_θ(x) = x · γ(θ)`. If `E ⊆ ℝ³` is a compact purely 1-unrectifiable set with
`0 < H¹(E) < ∞`, then `H¹(ρ_θ(E)) = 0` for `H¹`-a.e. `θ ∈ [0,1)`. -/
def Statement : Prop :=
  ∀ E : Set R3, IsCompact E → PurelyUnrectifiable E → 0 < μH[1] E → μH[1] E < ∞ →
    ∀ᵐ θ ∂((μH[1] : Measure ℝ).restrict (Ico 0 1)), μH[1] (rho θ '' E) = 0

theorem solution : Statement := by
  intro E hE hpu _ hEf
  rw [hausdorffMeasure_real]
  exact ae_restrict_of_ae (main hE hpu hEf.ne)

/-- The same conclusion when pure unrectifiability is tested on all Lipschitz images of the line
(rectifiable curves) instead of Lipschitz graphs. -/
theorem solution_curves (E : Set R3) (hE : IsCompact E)
    (hpu : ∀ (K : ℝ≥0) (g : ℝ → R3), LipschitzWith K g → μH[1] (E ∩ range g) = 0)
    (hEf : μH[1] E < ∞) :
    ∀ᵐ θ ∂((μH[1] : Measure ℝ).restrict (Ico 0 1)), μH[1] (rho θ '' E) = 0 := by
  rw [hausdorffMeasure_real]
  refine ae_restrict_of_ae (main hE ?_ hEf.ne)
  rintro _ ⟨v, _, K, g, hg, _, rfl⟩
  exact hpu K g hg
end Swarm
