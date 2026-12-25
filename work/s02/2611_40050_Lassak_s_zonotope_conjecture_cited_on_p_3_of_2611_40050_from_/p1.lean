import Mathlib

namespace Swarm

open MeasureTheory Set
open scoped Pointwise

/-- Integer edge directions of the tetrahedron with vertices `0, e₀, e₁, e₂`. -/
def vz : Fin 6 → Fin 3 → ℤ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,-1,0], ![1,0,-1], ![0,1,-1]]

/-- The sixteen spanning trees of `K₄` (triples of independent edge directions). -/
def tr : Fin 16 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![0,1,4], ![0,1,5], ![0,2,3], ![0,2,5], ![0,3,4], ![0,3,5], ![0,4,5],
    ![1,2,3], ![1,2,4], ![1,3,4], ![1,3,5], ![1,4,5], ![2,3,4], ![2,3,5], ![2,4,5]]

/-- A generic cost on the edges. -/
def cz : Fin 6 → ℤ := ![0,0,1,1,2,0]

/-- The potential of each tree. -/
def pz : Fin 16 → Fin 3 → ℤ :=
  ![![0,0,1], ![0,0,-2], ![0,0,0], ![0,-1,1], ![0,1,1], ![0,-1,-2], ![0,-1,-1], ![0,-2,-2],
    ![1,0,1], ![3,0,1], ![1,0,-1], ![1,0,0], ![2,0,0], ![3,2,1], ![2,1,1], ![3,1,1]]

/-- Reduced costs. -/
def rz (B : Fin 16) (e : Fin 6) : ℤ := cz e - ∑ i, pz B i * vz e i

/-- The seven cycles of `K₄`, oriented so that their cost is positive. -/
def ky : Fin 7 → Fin 6 → ℤ :=
  ![![-1,0,1,0,1,0], ![-1,0,1,1,0,1], ![-1,1,0,0,1,-1], ![-1,1,0,1,0,0], ![0,-1,1,-1,1,0],
    ![0,-1,1,0,0,1], ![0,0,0,-1,1,-1]]

lemma rz_tree : ∀ B j, rz B (tr B j) = 0 := by decide +kernel
lemma rz_off : ∀ B e, (∃ j, tr B j = e) ∨ rz B e ≠ 0 := by decide +kernel
lemma rz_on : ∀ B e, rz B e ≠ 0 → ∀ j, tr B j ≠ e := by decide +kernel
lemma tr_inj : ∀ B i j, tr B i = tr B j → i = j := by decide +kernel
lemma tr_ne : ∀ B B', B ≠ B' → ∃ j, ∀ i, tr B' i ≠ tr B j := by decide +kernel
lemma ky_cycle : ∀ a i, ∑ e, ky a e * vz e i = 0 := by decide +kernel
lemma ky_cost : ∀ a, 0 < ∑ e, cz e * ky a e := by decide +kernel
lemma ky_vals : ∀ a e, ky a e = 0 ∨ ky a e = 1 ∨ ky a e = -1 := by decide +kernel
lemma tr_det : ∀ B, |(Matrix.of fun i j => vz (tr B j) i).det| = 1 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  decide +kernel

lemma cover_comb : ∀ s0 s1 s2 s3 s4 s5 : Fin 3,
    (∀ a, ∃ e, (ky a e = 1 ∧ ![s0,s1,s2,s3,s4,s5] e = 2) ∨
      (ky a e = -1 ∧ ![s0,s1,s2,s3,s4,s5] e = 0)) →
    ∃ B, ∀ e, rz B e = 0 ∨ (0 < rz B e ∧ ![s0,s1,s2,s3,s4,s5] e = 2) ∨
      (rz B e < 0 ∧ ![s0,s1,s2,s3,s4,s5] e = 0) := by decide +kernel

/-- Real edge directions. -/
noncomputable def ve (e : Fin 6) : Fin 3 → ℝ := fun i => (vz e i : ℝ)

/-- The zonotope with generators `X e • ve e`. -/
def W (X : Fin 6 → ℝ) : Set (Fin 3 → ℝ) :=
  {z | ∃ t : Fin 6 → ℝ, (∀ e, 0 ≤ t e ∧ t e ≤ X e) ∧ z = ∑ e, t e • ve e}

/-- Coordinates off the tree. -/
noncomputable def off (X : Fin 6 → ℝ) (B : Fin 16) (e : Fin 6) : ℝ := if 0 < rz B e then X e else 0

/-- The affine parametrization of the cell belonging to the tree `B`. -/
noncomputable def P (X : Fin 6 → ℝ) (B : Fin 16) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (∑ e, off X B e • ve e) + (Matrix.toLin' (Matrix.of fun i j => (vz (tr B j) i : ℝ))) u

lemma vol_P (X : Fin 6 → ℝ) (B : Fin 16) (s : Set (Fin 3 → ℝ)) :
    volume (P X B '' s) = volume s := by
  have h : P X B '' s = (fun x => (∑ e, off X B e • ve e) + x) ''
      ((Matrix.toLin' (Matrix.of fun i j => (vz (tr B j) i : ℝ))) '' s) := by
    rw [image_image]; rfl
  rw [h, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  have : (Matrix.of fun i j => (vz (tr B j) i : ℝ)).det
      = (((Matrix.of fun i j => vz (tr B j) i).det : ℤ) : ℝ) := by
    simp [Matrix.det_fin_three]
  rw [this, ← Int.cast_abs, tr_det]; simp

lemma sum_tr (B : Fin 16) (t : Fin 6 → ℝ) (ht : ∀ e, rz B e ≠ 0 → t e = 0) (g : Fin 6 → ℝ) :
    ∑ e, t e * g e = ∑ j, t (tr B j) * g (tr B j) := by
  classical
  have hinj : Function.Injective (tr B) := fun i j h => tr_inj B i j h
  rw [← Finset.sum_image (s := Finset.univ) (g := tr B) (f := fun e => t e * g e)
    (fun i _ j _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  have : rz B e ≠ 0 := by
    rcases rz_off B e with ⟨j, hj⟩ | h
    · exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩) he
    · exact h
  rw [ht e this, zero_mul]

/-- `P X B u` is the point of the zonotope whose coordinates are `u` on the tree
and `off` elsewhere. -/
lemma P_eq (X : Fin 6 → ℝ) (B : Fin 16) (u : Fin 3 → ℝ) (t : Fin 6 → ℝ)
    (h1 : ∀ j, t (tr B j) = u j) (h2 : ∀ e, rz B e ≠ 0 → t e = off X B e) :
    P X B u = ∑ e, t e • ve e := by
  have key : ∀ i, ∑ e, (t e - off X B e) * ve e i = ∑ j, u j * ve (tr B j) i := by
    intro i
    rw [sum_tr B (fun e => t e - off X B e) (fun e he => by simp [h2 e he]) (fun e => ve e i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [h1, off, rz_tree]
  funext i
  have := key i
  simp only [sub_mul, Finset.sum_sub_distrib] at this
  simp only [P, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  have e2 : ∑ j, (vz (tr B j) i : ℝ) * u j = ∑ j, u j * ve (tr B j) i :=
    Finset.sum_congr rfl fun j _ => by simp [ve, mul_comm]
  rw [e2]; linarith

/-- extend `u` by `off`. -/
lemma exists_ext (X : Fin 6 → ℝ) (B : Fin 16) (u : Fin 3 → ℝ) :
    ∃ t : Fin 6 → ℝ, (∀ j, t (tr B j) = u j) ∧ (∀ e, rz B e ≠ 0 → t e = off X B e) := by
  classical
  have hinj : Function.Injective (tr B) := fun i j h => tr_inj B i j h
  refine ⟨fun e => if h : ∃ j, tr B j = e then u h.choose else off X B e, ?_, ?_⟩
  · intro j
    have h : ∃ j', tr B j' = tr B j := ⟨j, rfl⟩
    simp only [h, dite_eq_left]
    congr 1; exact hinj h.choose_spec
  · intro e he
    have : ¬ ∃ j, tr B j = e := fun ⟨j, hj⟩ => rz_on B e he j hj
    simp only [this, dite_eq_right, not_false_iff]

/-- At an optimal parameter every cycle is blocked. -/
lemma blocked (X : Fin 6 → ℝ) (t : Fin 6 → ℝ) (ht : ∀ e, 0 ≤ t e ∧ t e ≤ X e)
    (hopt : ∀ s : Fin 6 → ℝ, (∀ e, 0 ≤ s e ∧ s e ≤ X e) → ∑ e, s e • ve e = ∑ e, t e • ve e →
      ∑ e, (cz e : ℝ) * s e ≤ ∑ e, (cz e : ℝ) * t e) (a : Fin 7) :
    ∃ e, (ky a e = 1 ∧ t e = X e) ∨ (ky a e = -1 ∧ t e = 0) := by
  by_contra hcon
  push Not at hcon
  have hd : ∀ e, ∃ d : ℝ, 0 < d ∧ ∀ ε, 0 < ε → ε ≤ d → 0 ≤ t e + ε * ky a e ∧ t e + ε * ky a e ≤ X e := by
    intro e
    rcases ky_vals a e with h | h | h
    · exact ⟨1, one_pos, fun ε _ _ => by simpa [h] using ht e⟩
    · have := lt_of_le_of_ne (ht e).2 ((hcon e).1 h)
      refine ⟨X e - t e, by linarith, fun ε h1 h2 => ?_⟩
      have := (ht e).1
      rw [h]; push_cast; constructor <;> linarith
    · have := lt_of_le_of_ne (ht e).1 (Ne.symm ((hcon e).2 h))
      refine ⟨t e, by linarith, fun ε h1 h2 => ?_⟩
      have := (ht e).2
      rw [h]; push_cast; constructor <;> linarith
  choose d hd0 hd using hd
  obtain ⟨e0, -, he0⟩ := Finset.exists_min_image Finset.univ d ⟨0, Finset.mem_univ _⟩
  have := hopt (fun e => t e + d e0 * ky a e)
    (fun e => hd e _ (hd0 e0) (he0 e (Finset.mem_univ _))) (by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      have hc : ∑ e, (ky a e : ℝ) * (vz e i : ℝ) = 0 := by exact_mod_cast ky_cycle a i
      have : ∑ e, d e0 * (ky a e : ℝ) * ve e i = d e0 * ∑ e, (ky a e : ℝ) * (vz e i : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by simp [ve, mul_assoc]
      rw [this, hc]; simp)
  have hc : (0:ℝ) < ∑ e, (cz e : ℝ) * (ky a e : ℝ) := by exact_mod_cast ky_cost a
  have h2 : ∑ e, (cz e : ℝ) * (t e + d e0 * ky a e)
      = ∑ e, (cz e : ℝ) * t e + d e0 * ∑ e, (cz e : ℝ) * (ky a e : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h2] at this
  nlinarith [mul_pos (hd0 e0) hc]

lemma cover (X : Fin 6 → ℝ) (hX : ∀ e, 0 < X e) :
    W X ⊆ ⋃ B ∈ (Finset.univ : Finset (Fin 16)), P X B '' Icc 0 (fun j => X (tr B j)) := by
  rintro z ⟨t0, ht0, hz⟩
  have hcomp : IsCompact (Icc (0 : Fin 6 → ℝ) X ∩ {t | ∑ e, t e • ve e = z}) := by
    apply isCompact_Icc.inter_right
    exact isClosed_eq (by fun_prop) continuous_const
  obtain ⟨t, ⟨ht, htz⟩, hmax⟩ := hcomp.exists_isMaxOn
    ⟨t0, ⟨fun e => (ht0 e).1, fun e => (ht0 e).2⟩, hz.symm⟩
    (f := fun t : Fin 6 → ℝ => ∑ e, (cz e : ℝ) * t e) (by fun_prop)
  have htz : ∑ e, t e • ve e = z := htz
  have ht' : ∀ e, 0 ≤ t e ∧ t e ≤ X e := fun e => ⟨ht.1 e, ht.2 e⟩
  have hb := blocked X t ht' (fun s hs hsz =>
    hmax ⟨⟨fun e => (hs e).1, fun e => (hs e).2⟩, hsz.trans htz⟩)
  classical
  let σ : Fin 6 → Fin 3 := fun e => if t e = X e then 2 else if t e = 0 then 0 else 1
  have hσ2 : ∀ e, σ e = 2 → t e = X e := by
    intro e h; by_contra h'; simp only [σ, h', ite_false] at h; split_ifs at h <;> simp at h
  have hσ0 : ∀ e, σ e = 0 → t e = 0 := by
    intro e h; by_contra h'; simp only [σ, h', ite_false] at h; split_ifs at h <;> simp at h
  have hvec : ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5] = σ := by
    funext e; fin_cases e <;> rfl
  have hc := cover_comb (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5)
  rw [hvec] at hc
  obtain ⟨B, hB⟩ := hc (fun a => by
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hb a
    · exact ⟨e, Or.inl ⟨h1, by simp [σ, h2]⟩⟩
    · exact ⟨e, Or.inr ⟨h1, by simp [σ, h2, (hX e).ne]⟩⟩)
  simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
  refine ⟨B, fun j => t (tr B j), ⟨fun j => (ht' _).1, fun j => (ht' _).2⟩, ?_⟩
  rw [P_eq X B _ t (fun _ => rfl), htz]
  intro e he
  rcases hB e with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact absurd h he
  · simp [off, h, hσ2 e h']
  · simp [off, not_lt.2 h.le, hσ0 e h']

lemma upper (X : Fin 6 → ℝ) (hX : ∀ e, 0 < X e) :
    volume (W X) ≤ ENNReal.ofReal (∑ B, ∏ j, X (tr B j)) := by
  refine (measure_mono (cover X hX)).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun B _ => Finset.prod_nonneg fun j _ => (hX _).le]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [vol_P, Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg fun j _ => (hX _).le]
  simp

lemma P_injOn_aux (X : Fin 6 → ℝ) (hX : ∀ e, 0 < X e) (B B' : Fin 16) (hne : B ≠ B') :
    Disjoint (P X B '' (univ.pi fun j => Ioo 0 (X (tr B j))))
      (P X B' '' (univ.pi fun j => Ioo 0 (X (tr B' j)))) := by
  rw [Set.disjoint_left]
  rintro z ⟨u, hu, hz⟩ ⟨u', hu', hz'⟩
  obtain ⟨t, h1, h2⟩ := exists_ext X B u
  obtain ⟨s, h1', h2'⟩ := exists_ext X B' u'
  have rng : ∀ (B : Fin 16) (u : Fin 3 → ℝ) (t : Fin 6 → ℝ),
      u ∈ (univ.pi fun j => Ioo 0 (X (tr B j))) → (∀ j, t (tr B j) = u j) →
      (∀ e, rz B e ≠ 0 → t e = off X B e) → ∀ e, 0 ≤ t e ∧ t e ≤ X e := by
    intro B u t hu h1 h2 e
    rcases rz_off B e with ⟨j, rfl⟩ | h
    · rw [h1]; have := hu j (mem_univ _); exact ⟨this.1.le, this.2.le⟩
    · rw [h2 e h, off]; split_ifs
      · exact ⟨(hX e).le, le_rfl⟩
      · exact ⟨le_rfl, (hX e).le⟩
  have rt := rng B u t hu h1 h2
  have rs := rng B' u' s hu' h1' h2'
  rw [P_eq X B u t h1 h2] at hz
  rw [P_eq X B' u' s h1' h2'] at hz'
  have hcoord : ∀ i, ∑ e, (t e - s e) * (vz e i : ℝ) = 0 := by
    intro i
    have := congrFun (hz.trans hz'.symm) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ve] at this
    simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self]
  -- the cost difference in terms of reduced costs
  have cost : ∀ B : Fin 16, ∑ e, (t e - s e) * (cz e : ℝ) = ∑ e, (t e - s e) * (rz B e : ℝ) := by
    intro B
    have : ∑ e, (t e - s e) * (rz B e : ℝ) = ∑ e, (t e - s e) * (cz e : ℝ)
        - ∑ i, (pz B i : ℝ) * ∑ e, (t e - s e) * (vz e i : ℝ) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [rz]; push_cast
      rw [mul_sub, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; simp [hcoord]
  have pos : ∀ e, 0 ≤ (t e - s e) * (rz B e : ℝ) := by
    intro e
    by_cases h : rz B e = 0
    · simp [h]
    · rw [h2 e h, off]; split_ifs with h3
      · exact mul_nonneg (by linarith [(rs e).2]) (by exact_mod_cast h3.le)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(rs e).1]) (by exact_mod_cast not_lt.1 h3)
  have neg : ∀ e, (t e - s e) * (rz B' e : ℝ) ≤ 0 := by
    intro e
    by_cases h : rz B' e = 0
    · simp [h]
    · rw [h2' e h, off]; split_ifs with h3
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(rt e).2]) (by exact_mod_cast h3.le)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(rt e).1]) (by exact_mod_cast not_lt.1 h3)
  have hz0 : ∑ e, (t e - s e) * (rz B' e : ℝ) = 0 := le_antisymm
    (Finset.sum_nonpos fun e _ => neg e)
    (by rw [← cost B', cost B]; exact Finset.sum_nonneg fun e _ => pos e)
  have hall := (Finset.sum_eq_zero_iff_of_nonpos fun e _ => neg e).1 hz0
  obtain ⟨j, hj⟩ := tr_ne B B' hne
  have hr : rz B' (tr B j) ≠ 0 := by
    rcases rz_off B' (tr B j) with ⟨i, hi⟩ | h
    · exact absurd hi (hj i)
    · exact h
  have := hall (tr B j) (Finset.mem_univ _)
  have hts : t (tr B j) = s (tr B j) := by
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd (by exact_mod_cast h) hr
  have hin := hu j (mem_univ _)
  rw [h1, h2' _ hr, off] at hts
  rw [hts] at hin
  split_ifs at hin
  · exact lt_irrefl _ hin.2
  · exact lt_irrefl _ hin.1

lemma P_convex (X : Fin 6 → ℝ) (B : Fin 16) (s : Set (Fin 3 → ℝ)) (hs : Convex ℝ s) :
    Convex ℝ (P X B '' s) := by
  have h : P X B '' s = (fun x => (∑ e, off X B e • ve e) + x) ''
      ((Matrix.toLin' (Matrix.of fun i j => (vz (tr B j) i : ℝ))) '' s) := by
    rw [image_image]; rfl
  rw [h]
  exact (hs.linear_image _).translate _

lemma lower (X : Fin 6 → ℝ) (hX : ∀ e, 0 < X e) :
    ENNReal.ofReal (∑ B, ∏ j, X (tr B j)) ≤ volume (W X) := by
  have hsub : (⋃ B ∈ (Finset.univ : Finset (Fin 16)),
      P X B '' (univ.pi fun j => Ioo 0 (X (tr B j)))) ⊆ W X := by
    simp only [Finset.mem_univ, iUnion_true, iUnion_subset_iff]
    rintro B z ⟨u, hu, rfl⟩
    obtain ⟨t, h1, h2⟩ := exists_ext X B u
    refine ⟨t, fun e => ?_, P_eq X B u t h1 h2⟩
    rcases rz_off B e with ⟨j, rfl⟩ | h
    · rw [h1]; have := hu j (mem_univ _); exact ⟨this.1.le, this.2.le⟩
    · rw [h2 e h, off]; split_ifs
      · exact ⟨(hX e).le, le_rfl⟩
      · exact ⟨le_rfl, (hX e).le⟩
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_biUnion_finset₀]
  · rw [ENNReal.ofReal_sum_of_nonneg fun B _ => Finset.prod_nonneg fun j _ => (hX _).le]
    refine Finset.sum_le_sum fun B _ => ?_
    rw [vol_P, Real.volume_pi_Ioo, ENNReal.ofReal_prod_of_nonneg fun j _ => (hX _).le]
    simp
  · intro B _ B' _ hne
    exact (P_injOn_aux X hX B B' hne).aedisjoint
  · intro B _
    exact (P_convex X B _ (convex_pi fun j _ => convex_Ioo _ _)).nullMeasurableSet _

lemma schur_sorted (p q r : ℝ) (hr : 0 ≤ r) (h1 : r ≤ q) (h2 : q ≤ p) :
    0 ≤ p*(p-q)*(p-r) + q*(q-p)*(q-r) + r*(r-p)*(r-q) := by
  have e : p*(p-q)*(p-r) + q*(q-p)*(q-r) + r*(r-p)*(r-q)
      = (p-q)^2*(p+q-r) + r*((p-r)*(q-r)) := by ring
  rw [e]
  have a : 0 ≤ p + q - r := by linarith
  have b : 0 ≤ (p-r)*(q-r) := mul_nonneg (by linarith) (by linarith)
  positivity

/-- Schur's inequality of degree three. -/
lemma schur_ineq (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ p*(p-q)*(p-r) + q*(q-p)*(q-r) + r*(r-p)*(r-q) := by
  rcases le_total p q with h | h <;> rcases le_total q r with h' | h' <;>
    rcases le_total p r with h'' | h''
  · linarith [schur_sorted r q p hp h h']
  · linarith [schur_sorted r q p hp h h']
  · linarith [schur_sorted q r p hp h'' h']
  · linarith [schur_sorted q p r hr h'' h]
  · linarith [schur_sorted r p q hq h h'']
  · linarith [schur_sorted p r q hq h' h'']
  · linarith [schur_sorted p q r hr h' h]
  · linarith [schur_sorted p q r hr h' h]

/-- Weighted spanning trees of `K₄`: the maximum for a given total weight is at equal weights. -/
lemma tree_ineq (X : Fin 6 → ℝ) (hX : ∀ e, 0 ≤ X e) :
    ∑ B, ∏ j, X (tr B j) ≤ 2 / 27 * (∑ e, X e) ^ 3 := by
  have h0 := hX 0
  have h1 := hX 1
  have h2 := hX 2
  have h3 := hX 3
  have h4 := hX 4
  have h5 := hX 5
  have key : ∀ p q r α β γ : ℝ, |α| ≤ p → |β| ≤ q → |γ| ≤ r →
      (p*q*r + α*β*γ)/2 + ((p^2-α^2)*(q+r) + (q^2-β^2)*(p+r) + (r^2-γ^2)*(p+q))/4
        ≤ 2/27*(p+q+r)^3 := by
    intro p q r α β γ ha hb hc
    have a0 := abs_nonneg α
    have b0 := abs_nonneg β
    have c0 := abs_nonneg γ
    have hp := a0.trans ha
    have hq := b0.trans hb
    have hr := c0.trans hc
    have e1 : α*β*γ ≤ (|α|) * (|β|) * (|γ|) := by rw [← abs_mul, ← abs_mul]; exact le_abs_self _
    have t1 : 2*((|α|)*(|β|)*(|γ|)) ≤ α^2*(q+r) + β^2*(p+r) + γ^2*(p+q) := by
      rw [← sq_abs α, ← sq_abs β, ← sq_abs γ]
      have u1 : (|α|)^2*((|β|)+(|γ|)) ≤ (|α|)^2*(q+r) := by gcongr
      have u2 : (|β|)^2*((|α|)+(|γ|)) ≤ (|β|)^2*(p+r) := by gcongr
      have u3 : (|γ|)^2*((|α|)+(|β|)) ≤ (|γ|)^2*(p+q) := by gcongr
      nlinarith [mul_nonneg a0 (sq_nonneg ((|β|)-(|γ|))), mul_nonneg b0 (sq_nonneg ((|α|)-(|γ|))),
        mul_nonneg c0 (sq_nonneg ((|α|)-(|β|))), mul_nonneg (mul_nonneg a0 b0) c0]
    have t2 : p*q*r/2 + (p^2*(q+r) + q^2*(p+r) + r^2*(p+q))/4 ≤ 2/27*(p+q+r)^3 := by
      have schur := schur_ineq p q r hp hq hr
      have s2 : 0 ≤ (p+q+r)*((p-q)^2+(q-r)^2+(p-r)^2) := by positivity
      nlinarith [schur, s2]
    linarith
  have a1 : |X 0 - X 5| ≤ X 0 + X 5 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |X 1 - X 4| ≤ X 1 + X 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have a3 : |X 2 - X 3| ≤ X 2 + X 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have := key _ _ _ _ _ _ a1 a2 a3
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, tr]
  simp
  nlinarith [this]
