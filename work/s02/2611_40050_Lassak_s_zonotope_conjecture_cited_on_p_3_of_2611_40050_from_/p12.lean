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

/-- A zonotope is a finite Minkowski sum of segments. -/
def IsZonotope {F : Type*} [AddCommGroup F] [Module ℝ F] (Z : Set F) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → F), Z = ∑ i, segment ℝ (a i) (b i)

/-- The truncated octahedron of the tetrahedron with vertices `p 0, p 1, p 2, p 3`. The midpoints of
the six edges of the tetrahedron span an octahedron, whose twelve edges join the midpoints of
`p i p j` and `p i p k` (with `i, j, k` distinct). The truncated octahedron is the convex hull of the
`24` points that divide the edges of this octahedron into three equal parts. -/
def truncatedOctahedron {F : Type*} [AddCommGroup F] [Module ℝ F] (p : Fin 4 → F) : Set F :=
  convexHull ℝ {x | ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    x = AffineMap.lineMap (midpoint ℝ (p i) (p j)) (midpoint ℝ (p i) (p k)) (1 / 3 : ℝ)}

/-- The model tetrahedron. -/
def T0 : Set (Fin 3 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1}

/-- The open model tetrahedron. -/
def I0 : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 < 1}

lemma I0_convex : Convex ℝ I0 := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨k1, k2, k3, k4⟩ := hy
  have pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < a * u + b * v := by
    intro u v hu hv
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · have := mul_pos h hu
      have := mul_nonneg hb hv.le
      linarith
  refine ⟨pos _ _ h1 k1, pos _ _ h2 k2, pos _ _ h3 k3, ?_⟩
  have := pos _ _ (sub_pos.2 h4) (sub_pos.2 k4)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

lemma vol_I0 : volume T0 ≤ volume I0 := by
  have hc : (fun _ => 1/4 : Fin 3 → ℝ) ∈ I0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have hsub : T0 ⊆ closure I0 := by
    intro x hx
    have h1 : openSegment ℝ x (fun _ => 1/4 : Fin 3 → ℝ) ⊆ I0 := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hx
      have e1 := mul_nonneg ha.le h1
      have e2 := mul_nonneg ha.le h2
      have e3 := mul_nonneg ha.le h3
      have e4 := mul_nonneg ha.le (sub_nonneg.2 h4)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
    exact closure_mono h1 (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))
  calc volume T0 ≤ volume (closure I0) := measure_mono hsub
    _ ≤ volume (I0 ∪ frontier I0) := measure_mono (by rw [closure_eq_self_union_frontier])
    _ ≤ volume I0 + volume (frontier I0) := measure_union_le _ _
    _ = volume I0 := by rw [I0_convex.addHaar_frontier volume, add_zero]

/-- The shear mapping the model tetrahedron to the ordered simplex. -/
def Msh : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;1,1,0;1,1,1]

lemma vol_shear (s : Set (Fin 3 → ℝ)) :
    volume {x : Fin 3 → ℝ | ![x 0, x 1 - x 0, x 2 - x 1] ∈ s} = volume s := by
  have : {x : Fin 3 → ℝ | ![x 0, x 1 - x 0, x 2 - x 1] ∈ s} = Matrix.toLin' Msh '' s := by
    ext x
    constructor
    · intro hx
      refine ⟨_, hx, ?_⟩
      funext i
      fin_cases i <;> simp [Msh, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · rintro ⟨u, hu, rfl⟩
      have : ![(Matrix.toLin' Msh u) 0, (Matrix.toLin' Msh u) 1 - (Matrix.toLin' Msh u) 0,
        (Matrix.toLin' Msh u) 2 - (Matrix.toLin' Msh u) 1] = u := by
        funext i
        fin_cases i <;> simp [Msh, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      show _ ∈ s
      rw [this]; exact hu
  rw [this, Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  simp [Msh, Matrix.det_fin_three]

lemma vol_perm (σ : Equiv.Perm (Fin 3)) (s : Set (Fin 3 → ℝ)) :
    volume {x : Fin 3 → ℝ | (fun i => x (σ i)) ∈ s} = volume s := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm).measure_preimage_equiv s
  rw [← h]
  congr 1
  ext x
  have : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm) x = fun i => x (σ i) := by
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => ℝ) σ.symm x (σ i)
    simpa using this
  simp only [mem_ofPred_eq, mem_preimage, this]

lemma vol_cell (σ : Equiv.Perm (Fin 3)) (s : Set (Fin 3 → ℝ)) :
    volume {x : Fin 3 → ℝ | ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ s} = volume s := by
  rw [← vol_shear s, ← vol_perm σ {x : Fin 3 → ℝ | ![x 0, x 1 - x 0, x 2 - x 1] ∈ s}]
  rfl

lemma perm_mono : ∀ π : Equiv.Perm (Fin 3), (∀ i j, i < j → π i < π j) → π = 1 := by decide

lemma cube_vol : volume (Icc (0 : Fin 3 → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]; simp

lemma six_T0 : 1 ≤ 6 * volume T0 := by
  rw [← cube_vol]
  have : Icc (0 : Fin 3 → ℝ) 1 ⊆ ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      {x : Fin 3 → ℝ | ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ T0} := by
    intro x hx
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    refine ⟨Tuple.sort x, ?_⟩
    have hm := Tuple.monotone_sort x
    have h1 : x (Tuple.sort x 0) ≤ x (Tuple.sort x 1) := hm (by decide)
    have h2 : x (Tuple.sort x 1) ≤ x (Tuple.sort x 2) := hm (by decide)
    have h3 : x (Tuple.sort x 2) ≤ 1 := hx.2 _
    have h0 : 0 ≤ x (Tuple.sort x 0) := hx.1 _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  refine (measure_mono this).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [vol_cell]
  simp [Fintype.card_perm, Nat.factorial]

lemma six_I0 : 6 * volume I0 ≤ 1 := by
  have hcell : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ),
      ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ I0 →
      0 < x (σ 0) ∧ x (σ 0) < x (σ 1) ∧ x (σ 1) < x (σ 2) ∧ x (σ 2) < 1 := by
    rintro σ x ⟨h1, h2, h3, h4⟩
    simp at h1 h2 h3 h4
    exact ⟨h1, h2, h3, by linarith⟩
  have hmono : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ),
      ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ I0 → StrictMono fun i => x (σ i) := by
    intro σ x h
    obtain ⟨_, h1, h2, _⟩ := hcell σ x h
    rw [Fin.strictMono_iff_lt_succ]
    intro i; fin_cases i
    · exact h1
    · exact h2
  have hsub : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      {x : Fin 3 → ℝ | ![x (σ 0), x (σ 1) - x (σ 0), x (σ 2) - x (σ 1)] ∈ I0}) ⊆ Icc 0 1 := by
    simp only [Finset.mem_univ, iUnion_true, iUnion_subset_iff]
    intro σ x hx
    obtain ⟨h0, h1, h2, h3⟩ := hcell σ x hx
    have : ∀ i, 0 ≤ x (σ i) ∧ x (σ i) ≤ 1 := by
      intro i; fin_cases i <;> constructor <;> simp <;> linarith
    exact ⟨fun i => by simpa using (this (σ.symm i)).1, fun i => by simpa using (this (σ.symm i)).2⟩
  have hopen : IsOpen I0 := by
    have : I0 = {x | 0 < x 0} ∩ ({x | 0 < x 1} ∩ ({x | 0 < x 2} ∩ {x | x 0 + x 1 + x 2 < 1})) := rfl
    rw [this]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  have := measure_mono (μ := volume) hsub
  rw [cube_vol, measure_biUnion_finset] at this
  · simp only [vol_cell] at this
    simpa [Fintype.card_perm, Nat.factorial] using this
  · intro σ _ τ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hne
    have a := hmono σ x hx
    have b := hmono τ x hx'
    have := perm_mono (σ⁻¹ * τ) (fun i j hij => by
      have := b hij
      apply a.lt_iff_lt.1
      simpa using this)
    exact (inv_mul_eq_one.1 this)
  · intro σ _
    apply IsOpen.measurableSet
    exact hopen.preimage (by fun_prop)

lemma vol_T0 : volume T0 = ENNReal.ofReal (1/6) := by
  have h1 := six_T0
  have h2 : 6 * volume T0 ≤ 1 := (mul_le_mul_right vol_I0 6).trans six_I0
  have h : 6 * volume T0 = 1 := le_antisymm h2 h1
  have : volume T0 = 6⁻¹ := by
    rw [mul_comm] at h; exact ENNReal.eq_inv_of_mul_eq_one_left h
  rw [this, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

/-- Every vector is a combination of edge vectors with the least possible total weight. -/
lemma decomp (y : Fin 3 → ℝ) : ∃ s : Fin 6 → ℝ, y = ∑ e, s e • ve e ∧
    ∑ e, |s e| = (|y 0| + |y 1| + |y 2| + |y 0 + y 1 + y 2|) / 2 := by
  have mk : ∀ s : Fin 6 → ℝ, y 0 = s 0 + s 3 + s 4 → y 1 = s 1 - s 3 + s 5 → y 2 = s 2 - s 4 - s 5 →
      y = ∑ e, s e • ve e := by
    intro s h0 h1 h2
    funext i
    fin_cases i <;> simp [Fin.sum_univ_succ, ve, vz, h0, h1, h2] <;> ring
  -- transport from the positive to the negative entries
  have two : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → c ≤ 0 → 0 ≤ a + b + c →
      ∃ u v : ℝ, 0 ≤ u ∧ u ≤ a ∧ 0 ≤ v ∧ v ≤ b ∧ u + v = -c := by
    intro a b c ha hb hc h
    rcases le_total (-c) a with h1 | h1
    · exact ⟨-c, 0, by linarith, h1, le_rfl, hb, by ring⟩
    · exact ⟨a, -c - a, ha, le_rfl, by linarith, by linarith, by ring⟩
  have fin : ∀ s : Fin 6 → ℝ, ∑ e, |s e| = |s 0| + |s 1| + |s 2| + |s 3| + |s 4| + |s 5| := by
    intro s; simp [Fin.sum_univ_succ]; ring
  -- one sign pattern up to a global sign
  have pos : ∀ z : Fin 3 → ℝ, 0 ≤ z 0 + z 1 + z 2 → ∃ s : Fin 6 → ℝ,
      z 0 = s 0 + s 3 + s 4 ∧ z 1 = s 1 - s 3 + s 5 ∧ z 2 = s 2 - s 4 - s 5 ∧
      |s 0| + |s 1| + |s 2| + |s 3| + |s 4| + |s 5|
        = (|z 0| + |z 1| + |z 2| + |z 0 + z 1 + z 2|) / 2 := by
    intro z h
    rcases le_total 0 (z 0) with h0 | h0 <;> rcases le_total 0 (z 1) with h1 | h1 <;>
      rcases le_total 0 (z 2) with h2 | h2
    · refine ⟨![z 0, z 1, z 2, 0, 0, 0], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2] <;> ring
    · obtain ⟨u, v, hu, hu', hv, hv', e⟩ := two _ _ _ h0 h1 h2 h
      refine ⟨![z 0 - u, z 1 - v, 0, 0, u, v], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2, hu, hu', hv, hv'] <;> linarith
    · obtain ⟨u, v, hu, hu', hv, hv', e⟩ := two _ _ _ h0 h2 h1 (by linarith)
      refine ⟨![z 0 - u, 0, z 2 - v, u, 0, -v], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2, hu, hu', hv, hv'] <;> linarith
    · refine ⟨![z 0 + z 1 + z 2, 0, 0, -z 1, -z 2, 0], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2] <;> ring
    · obtain ⟨u, v, hu, hu', hv, hv', e⟩ := two _ _ _ h1 h2 h0 (by linarith)
      refine ⟨![0, z 1 - u, z 2 - v, -u, -v, 0], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2, hu, hu', hv, hv'] <;> linarith
    · refine ⟨![0, z 0 + z 1 + z 2, 0, z 0, 0, -z 2], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2] <;> ring
    · refine ⟨![0, 0, z 0 + z 1 + z 2, 0, z 0, z 1], ?_, ?_, ?_, ?_⟩ <;>
        simp [abs_of_nonneg, abs_of_nonpos, h, h0, h1, h2] <;> ring
    · have e0 : z 0 = 0 := by linarith
      have e1 : z 1 = 0 := by linarith
      have e2 : z 2 = 0 := by linarith
      exact ⟨0, by simp [e0, e1, e2]⟩
  rcases le_total 0 (y 0 + y 1 + y 2) with h | h
  · obtain ⟨s, h0, h1, h2, h3⟩ := pos y h
    exact ⟨s, mk s h0 h1 h2, by rw [fin, h3]⟩
  · obtain ⟨s, h0, h1, h2, h3⟩ := pos (-y) (by simp only [Pi.neg_apply]; linarith)
    simp only [Pi.neg_apply] at h0 h1 h2 h3
    refine ⟨-s, mk _ ?_ ?_ ?_, ?_⟩
    · simp only [Pi.neg_apply]; linarith
    · simp only [Pi.neg_apply]; linarith
    · simp only [Pi.neg_apply]; linarith
    · rw [fin]; simp only [Pi.neg_apply, abs_neg]
      rw [h3, show -y 0 + -y 1 + -y 2 = -(y 0 + y 1 + y 2) by ring]; simp only [abs_neg]

lemma W_bound (X : Fin 6 → ℝ) (hX : ∀ e, 0 ≤ X e) (hs : ∑ e, X e ≤ 1) :
    volume (W X) ≤ ENNReal.ofReal (2/27) := by
  have h : ∀ ε : ℝ, 0 < ε → volume (W X) ≤ ENNReal.ofReal (2/27 * (1 + 6*ε)^3) := by
    intro ε hε
    have hsub : W X ⊆ W (fun e => X e + ε) := by
      rintro z ⟨t, ht, rfl⟩
      exact ⟨t, fun e => ⟨(ht e).1, by linarith [(ht e).2]⟩, rfl⟩
    have hp : ∀ e, 0 < X e + ε := fun e => by linarith [hX e]
    refine (measure_mono hsub).trans ((upper (fun e => X e + ε) hp).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    refine (tree_ineq (fun e => X e + ε) fun e => (hp e).le).trans ?_
    have h1 : ∑ e, (X e + ε) = ∑ e, X e + 6 * ε := by simp [Finset.sum_add_distrib]
    have h0 : 0 ≤ ∑ e, X e := Finset.sum_nonneg fun e _ => hX e
    rw [h1]; gcongr
  have ht : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (2/27 * (1 + 6*ε)^3)) (nhdsWithin 0 (Ioi 0))
      (nhds (ENNReal.ofReal (2/27))) := by
    have hc : Continuous fun ε : ℝ => ENNReal.ofReal (2/27 * (1 + 6*ε)^3) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)

lemma zono_bound (Z : Set (Fin 3 → ℝ)) (hZ : IsZonotope Z) (hsub : Z ⊆ T0) :
    volume Z ≤ ENNReal.ofReal (2/27) := by
  obtain ⟨k, a, b, rfl⟩ := hZ
  choose s hs hsn using fun j => decomp (b j - a j)
  have hW : ∑ j, segment ℝ (a j) (b j) ⊆
      (fun x => (∑ j, a j + ∑ e, (∑ j, min (s j e) 0) • ve e) + x) '' W (fun e => ∑ j, |s j e|) := by
    intro z hz
    rw [Set.mem_fintype_sum] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simp only [segment_eq_image'] at hw
    choose θ hθ hw using hw
    refine ⟨∑ e, (∑ j, (θ j * s j e - min (s j e) 0)) • ve e,
      ⟨fun e => ∑ j, (θ j * s j e - min (s j e) 0), fun e => ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · refine Finset.sum_nonneg fun j _ => ?_
      obtain ⟨h1, h2⟩ := hθ j
      rcases le_total (s j e) 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨h1, h2⟩ := hθ j
      rcases le_total (s j e) 0 with h | h
      · rw [min_eq_left h, abs_of_nonpos h]; nlinarith
      · rw [min_eq_right h, abs_of_nonneg h]; nlinarith
    · have e1 : ∀ j, w j = a j + ∑ e, (θ j * s j e) • ve e := by
        intro j
        rw [← hw j]
        simp only
        conv_lhs => rw [hs j]
        rw [Finset.smul_sum]; simp only [smul_smul]
      simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_smul]
      rw [Finset.sum_comm (f := fun j e => (θ j * s j e) • ve e)]
      simp only [Finset.sum_smul]
      abel
  refine (measure_mono hW).trans ?_
  rw [image_add_left, measure_preimage_add]
  apply W_bound _ (fun e => Finset.sum_nonneg fun j _ => abs_nonneg _)
  rw [Finset.sum_comm]
  simp only [hsn]
  -- use the four facet inequalities at extreme points
  have pt : ∀ c : Fin k → Prop, (∑ j, (open Classical in if c j then a j else b j)) ∈ T0 := by
    intro c
    apply hsub
    rw [Set.mem_fintype_sum]
    refine ⟨_, fun j => ?_, rfl⟩
    split_ifs
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have mn : ∀ u v : ℝ, min u v = (u + v - |v - u|) / 2 := by
    intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring
  have f : ∀ i : Fin 3, 0 ≤ ∑ j, min (a j i) (b j i) := by
    intro i
    have h := pt (fun j => a j i ≤ b j i)
    have h' : ∀ i, 0 ≤ (∑ j, (open Classical in if a j i ≤ b j i then a j else b j)) i →
        0 ≤ ∑ j, min (a j i) (b j i) := by
      intro i h
      rw [Finset.sum_apply] at h
      refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      split_ifs with hc
      · rw [min_eq_left hc]
      · rw [min_eq_right (not_le.1 hc).le]
    apply h'
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
  have g : -1 ≤ ∑ j, min (-(a j 0 + a j 1 + a j 2)) (-(b j 0 + b j 1 + b j 2)) := by
    have h := (pt (fun j => -(a j 0 + a j 1 + a j 2) ≤ -(b j 0 + b j 1 + b j 2))).2.2.2
    simp only [Finset.sum_apply, ← Finset.sum_add_distrib] at h
    rw [neg_le, ← Finset.sum_neg_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    split_ifs with hc
    · rw [min_eq_left hc]; ring
    · rw [min_eq_right (not_le.1 hc).le]; ring
  have f0 := f 0
  have f1 := f 1
  have f2 := f 2
  have tot := add_le_add (add_le_add (add_le_add f0 f1) f2) g
  simp only [← Finset.sum_add_distrib] at tot
  have : ∑ j, (|(b j - a j) 0| + |(b j - a j) 1| + |(b j - a j) 2| +
      |(b j - a j) 0 + (b j - a j) 1 + (b j - a j) 2|) / 2
      = - ∑ j, (min (a j 0) (b j 0) + min (a j 1) (b j 1) + min (a j 2) (b j 2) +
        min (-(a j 0 + a j 1 + a j 2)) (-(b j 0 + b j 1 + b j 2))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mn, Pi.sub_apply]
    rw [show -(b j 0 + b j 1 + b j 2) - -(a j 0 + a j 1 + a j 2)
      = -(b j 0 - a j 0 + (b j 1 - a j 1) + (b j 2 - a j 2)) by ring, abs_neg]
    ring
  rw [this]; linarith

end Swarm
