import Mathlib
namespace Swarm
open Real

/-! ### the perturbation function -/

lemma rpow_bern {s x : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : 0 ≤ x) : x ^ s ≤ 1 + s * (x - 1) := by
  have := _root_.rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) h0 h1
  simpa using this

/-- tangent line inequality for the concave power -/
lemma rpow_tangent {s u v : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hu : 0 ≤ u) (hv : 0 < v) :
    u ^ s ≤ v ^ s + s * v ^ (s - 1) * (u - v) := by
  have h := rpow_bern h0 h1 (div_nonneg hu hv.le)
  rw [Real.div_rpow hu hv.le, div_le_iff₀ (Real.rpow_pos_of_pos hv s)] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.rpow_sub_one hv.ne']; field_simp

/-- the derivative of the perturbation function on the positive axis -/
noncomputable def kk (e v : ℝ) : ℝ := (2 - e) * v ^ (1 - e) - (2 - 3 * e) * v

lemma kk_nonneg {e v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ kk e v := by
  unfold kk
  have : v ≤ v ^ (1 - e) := by
    rcases hv.eq_or_lt with rfl | h
    · exact Real.rpow_nonneg le_rfl _
    · calc v = v ^ (1:ℝ) := (Real.rpow_one v).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h hv1 (by linarith)
  nlinarith

lemma kk_le {e v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    kk e v ≤ 2 * e := by
  unfold kk
  have := rpow_bern (s := 1 - e) (by linarith) (by linarith) hv
  nlinarith [mul_nonneg he he]

lemma kk_mono {e u v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hu : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    kk e u ≤ kk e v := by
  unfold kk
  rcases (hu.trans huv).eq_or_lt with h | hv
  · have : u = v := by linarith
    rw [this]
  have t := rpow_tangent (s := 1 - e) (by linarith) (by linarith) hu hv
  have : 1 ≤ v ^ (1 - e - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv hv1 (by linarith)
  have h2 : (1 - e) * (v - u) ≤ v ^ (1 - e) - u ^ (1 - e) := by
    have : (1 - e) * (v - u) * 1 ≤ (1 - e) * (v - u) * v ^ (1 - e - 1) :=
      mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith) (by linarith))
    linarith
  nlinarith [mul_nonneg he he, mul_nonneg (mul_nonneg he he) (sub_nonneg.mpr huv)]

lemma kk_lip {e u v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hu : 1/4 ≤ u) (huv : u ≤ v) :
    kk e v - kk e u ≤ 16 * e * (v - u) := by
  unfold kk
  have hu0 : 0 < u := by linarith
  have t := rpow_tangent (s := 1 - e) (u := v) (v := u) (by linarith) (by linarith) (by linarith) hu0
  have q : u ^ (1 - e - 1) ≤ 1 + 3 * e := by
    calc u ^ (1 - e - 1) ≤ (1/4 : ℝ) ^ (1 - e - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hu (by linarith)
      _ = 4 ^ e := by
          rw [show (1 - e - 1) = -e by ring, Real.rpow_neg (by norm_num), one_div,
            Real.inv_rpow (by norm_num), inv_inv]
      _ ≤ 1 + e * (4 - 1) := rpow_bern he (by linarith) (by norm_num)
      _ = _ := by ring
  have h2 : v ^ (1 - e) - u ^ (1 - e) ≤ (1 - e) * (v - u) * (1 + 3 * e) := by
    have : (1 - e) * (v - u) * u ^ (1 - e - 1) ≤ (1 - e) * (v - u) * (1 + 3 * e) :=
      mul_le_mul_of_nonneg_left q (mul_nonneg (by linarith) (by linarith))
    linarith
  have h3 : (2 - e) * (v ^ (1 - e) - u ^ (1 - e)) ≤ (2 - e) * ((1 - e) * (v - u) * (1 + 3 * e)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : (2 - e) * ((1 - e) * (1 + 3 * e)) - (2 - 3 * e) ≤ 16 * e := by
    nlinarith [mul_nonneg he he, mul_nonneg (mul_nonneg he he) he]
  nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr huv)]

noncomputable def hh (e v : ℝ) : ℝ := |v| ^ (2 - e) - (1 - 3 / 2 * e) * v ^ 2

/-- its derivative -/
noncomputable def kd (e v : ℝ) : ℝ := (2 - e) * |v| ^ (2 - e - 2) * v - (2 - 3 * e) * v

lemma hh_deriv {e : ℝ} (he1 : e ≤ 1/10) (v : ℝ) : HasDerivAt (hh e) (kd e v) v := by
  have a := hasDerivAt_abs_rpow v (p := 2 - e) (by linarith)
  have b := (hasDerivAt_pow 2 v).const_mul (1 - 3 / 2 * e)
  exact (a.sub b).congr_deriv (by unfold kd; push_cast; ring)

lemma kd_pos {e v : ℝ} (hv : 0 ≤ v) (he1 : e ≤ 1/10) : kd e v = kk e v := by
  unfold kd kk
  rcases hv.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (by linarith : 1 - e ≠ 0)]; ring
  · rw [abs_of_pos h, mul_assoc, ← Real.rpow_add_one h.ne']; congr 3; ring

lemma kd_neg (e v : ℝ) : kd e (-v) = - kd e v := by
  unfold kd; rw [abs_neg]; ring

lemma kd_abs {e v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hv : |v| ≤ 1) : |kd e v| ≤ 2 * e := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at hv
    rw [kd_pos h he1, abs_of_nonneg (kk_nonneg he he1 h hv)]; exact kk_le he he1 h hv
  · rw [abs_of_nonpos h] at hv
    rw [← neg_neg v, kd_neg, abs_neg, kd_pos (by linarith) he1,
      abs_of_nonneg (kk_nonneg he he1 (by linarith) hv)]
    exact kk_le he he1 (by linarith) hv

lemma kd_mono {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) : MonotoneOn (kd e) (Set.Icc (-1) 1) := by
  intro u hu v hv huv
  rcases le_total 0 u with h | h
  · rw [kd_pos h he1, kd_pos (h.trans huv) he1]; exact kk_mono he he1 h huv hv.2
  · have hu' : kd e u = - kk e (-u) := by rw [← kd_pos (by linarith) he1, kd_neg]; ring
    rcases le_total 0 v with h' | h'
    · have a := kk_nonneg he he1 (by linarith : 0 ≤ -u) (by linarith [hu.1])
      have b := kk_nonneg he he1 h' hv.2
      rw [hu', kd_pos h' he1]; linarith
    · have hv' : kd e v = - kk e (-v) := by rw [← kd_pos (by linarith) he1, kd_neg]; ring
      have := kk_mono he he1 (by linarith : 0 ≤ -v) (by linarith : -v ≤ -u) (by linarith [hu.1])
      rw [hu', hv']; linarith

lemma hh_convex {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) : ConvexOn ℝ (Set.Icc (-1) 1) (hh e) := by
  have hd : deriv (hh e) = kd e := funext fun v => (hh_deriv he1 v).deriv
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun v _ => (hh_deriv he1 v).continuousAt.continuousWithinAt)
    (fun v _ => (hh_deriv he1 v).differentiableAt.differentiableWithinAt) ?_
  rw [hd]; exact (kd_mono he he1).mono interior_subset

/-- away from the origin the derivative is Lipschitz with small constant -/
lemma kd_lip {e a v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (ha : 1/2 ≤ |a|) (ha1 : |a| ≤ 1)
    (hv : |v| ≤ 1) : |kd e v - kd e a| ≤ 16 * e * |v - a| := by
  wlog h : 0 ≤ a generalizing a v
  · have := this (a := -a) (v := -v) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
      (by linarith)
    rw [kd_neg, kd_neg] at this
    rwa [show -kd e v - -kd e a = -(kd e v - kd e a) by ring, abs_neg,
      show -v - -a = -(v - a) by ring, abs_neg] at this
  rw [abs_of_nonneg h] at ha ha1
  rcases le_total (1/4) v with h4 | h4
  · rw [kd_pos (by linarith) he1, kd_pos h he1]
    rcases le_total a v with hh | hh
    · have := kk_mono he he1 h hh ((le_abs_self v).trans hv)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact kk_lip he he1 (by linarith) hh
    · have := kk_mono he he1 (by linarith : 0 ≤ v) hh ha1
      rw [abs_sub_comm, abs_sub_comm v a, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact kk_lip he he1 h4 hh
  · have a1 := kd_abs he he1 hv
    have a2 := kd_abs he he1 (by rwa [abs_of_nonneg h] : |a| ≤ 1)
    have a3 : 1/4 ≤ |v - a| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    calc _ ≤ |kd e v| + |kd e a| := abs_sub _ _
      _ ≤ _ := by nlinarith

/-! ### weighted Popoviciu inequality -/

lemma avg_mem {l u A B x y : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : x ∈ Set.Icc l u)
    (hy : y ∈ Set.Icc l u) : (A * x + B * y) / (A + B) ∈ Set.Icc l u := by
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith [hx.1, hy.1]
  · rw [div_le_iff₀ (by linarith)]; nlinarith [hx.2, hy.2]

lemma conv2 {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {A B x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) :
    (A + B) * h ((A * x + B * y) / (A + B)) ≤ A * h x + B * h y := by
  have hs : 0 < A + B := by linarith
  have := hc.2 hx hy (show 0 ≤ A / (A+B) by positivity) (show 0 ≤ B / (A+B) by positivity)
    (by field_simp)
  simp only [smul_eq_mul] at this
  rw [show (A * x + B * y) / (A + B) = A / (A+B) * x + B / (A+B) * y by field_simp]
  calc _ ≤ (A+B) * (A / (A+B) * h x + B / (A+B) * h y) := mul_le_mul_of_nonneg_left this hs.le
    _ = _ := by field_simp

/-- chord inequality used twice -/
lemma chord2 {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {M z U V P Q W Z : ℝ}
    (hM : M ∈ Set.Icc l u) (hz : z ∈ Set.Icc l u) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hU : U ∈ Set.Icc M z) (hV : V ∈ Set.Icc M z) (h1 : P + Q = W + Z)
    (h2 : P * U + Q * V = W * M + Z * z) :
    P * h U + Q * h V ≤ W * h M + Z * h z := by
  rcases (hU.1.trans hU.2).eq_or_lt with e | hlt
  · have hU' : U = z := le_antisymm hU.2 (e ▸ hU.1)
    have hV' : V = z := le_antisymm hV.2 (e ▸ hV.1)
    rw [hU', hV', e]; exact le_of_eq (by rw [← add_mul, h1, add_mul])
  have hd : 0 < z - M := by linarith
  have ch : ∀ U ∈ Set.Icc M z, (z - M) * h U ≤ (z - U) * h M + (U - M) * h z := by
    intro U hU
    have := hc.2 hM hz (show 0 ≤ (z - U)/(z-M) from div_nonneg (by linarith [hU.2]) hd.le)
      (show 0 ≤ (U-M)/(z-M) from div_nonneg (by linarith [hU.1]) hd.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at this
    rw [show (z - U)/(z-M) * M + (U-M)/(z-M) * z = U by field_simp; ring] at this
    calc _ ≤ (z-M) * ((z - U)/(z-M) * h M + (U-M)/(z-M) * h z) := mul_le_mul_of_nonneg_left this hd.le
      _ = _ := by field_simp
  have a := mul_le_mul_of_nonneg_left (ch U hU) hP
  have b := mul_le_mul_of_nonneg_left (ch V hV) hQ
  have : (z - M) * (P * h U + Q * h V) ≤ (z - M) * (W * h M + Z * h z) := by
    have e1 : P * (z - U) + Q * (z - V) = W * (z - M) := by linear_combination z * h1 - h2
    have e2 : P * (U - M) + Q * (V - M) = Z * (z - M) := by linear_combination h2 - M * h1
    calc _ = P * ((z-M) * h U) + Q * ((z-M) * h V) := by ring
      _ ≤ _ := add_le_add a b
      _ = (P * (z - U) + Q * (z - V)) * h M + (P * (U - M) + Q * (V - M)) * h z := by ring
      _ = _ := by rw [e1, e2]; ring
  exact le_of_mul_le_mul_left this hd

/-- the Popoviciu functional -/
noncomputable def pop (h : ℝ → ℝ) (A B C a b c : ℝ) : ℝ :=
  A * h a + B * h b + C * h c + (A + B + C) * h ((A * a + B * b + C * c) / (A + B + C))
   - (B + C) * h ((B * b + C * c) / (B + C)) - (A + C) * h ((A * a + C * c) / (A + C))
   - (A + B) * h ((A * a + B * b) / (A + B))

lemma pop_swap1 (h : ℝ → ℝ) (A B C a b c : ℝ) : pop h A B C a b c = pop h B A C b a c := by
  unfold pop
  rw [show B * b + A * a = A * a + B * b by ring, show B + A = A + B by ring]; ring

lemma pop_swap2 (h : ℝ → ℝ) (A B C a b c : ℝ) : pop h A B C a b c = pop h A C B a c b := by
  unfold pop
  rw [show A * a + C * c + B * b = A * a + B * b + C * c by ring,
    show A + C + B = A + B + C by ring, show C * c + B * b = B * b + C * c by ring,
    show C + B = B + C by ring]; ring

lemma pop_sorted_hi {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {A B C a b c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hcc : c ∈ Set.Icc l u) (hab : a ≤ b) (hbc : b ≤ c)
    (hM : b ≤ (A * a + B * b + C * c) / (A + B + C)) : 0 ≤ pop h A B C a b c := by
  have hs : 0 < A + B + C := by linarith
  have hM' := hM
  rw [le_div_iff₀ hs] at hM'
  have c1 := conv2 hc hA hB ha hb
  have mem : (A * a + B * b + C * c) / (A + B + C) ∈ Set.Icc l u :=
    ⟨hb.1.trans hM, by rw [div_le_iff₀ hs]; nlinarith [ha.2, hb.2, hcc.2]⟩
  have c2 := chord2 hc (M := (A * a + B * b + C * c) / (A + B + C)) (z := c)
    (U := (B * b + C * c) / (B + C)) (V := (A * a + C * c) / (A + C)) (P := B + C) (Q := A + C)
    (W := A + B + C) (Z := C) mem hcc (by linarith) (by linarith) ?_ ?_ (by ring) (by field_simp; ring)
  · unfold pop; linarith
  · constructor
    · rw [div_le_div_iff₀ hs (by linarith)]
      nlinarith [mul_nonneg (mul_pos hA hB).le (sub_nonneg.mpr hab),
        mul_nonneg (mul_pos hA hC).le (sub_nonneg.mpr (hab.trans hbc))]
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  · constructor
    · rw [div_le_div_iff₀ hs (by linarith)]
      nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith

lemma pop_neg (h : ℝ → ℝ) (A B C a b c : ℝ) :
    pop (fun x => h (-x)) A B C (-a) (-b) (-c) = pop h A B C a b c := by
  unfold pop
  simp only [neg_neg]
  congr 5 <;> congr 1 <;> ring

lemma pop_sorted {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {A B C a b c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hcc : c ∈ Set.Icc l u) (hab : a ≤ b) (hbc : b ≤ c) : 0 ≤ pop h A B C a b c := by
  rcases le_total b ((A * a + B * b + C * c) / (A + B + C)) with hM | hM
  · exact pop_sorted_hi hc hA hB hC ha hb hcc hab hbc hM
  · have hc' : ConvexOn ℝ (Set.Icc (-u) (-l)) (fun x => h (-x)) := by
      refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
      have := hc.2 (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (y := -y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩ hp hq hpq
      simp only [smul_eq_mul] at this ⊢
      rwa [show -(p * x + q * y) = p * -x + q * -y by ring]
    rw [← pop_neg, pop_swap1, pop_swap2, pop_swap1]
    refine pop_sorted_hi hc' hC hB hA ⟨by linarith [hcc.2], by linarith [hcc.1]⟩
      ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
      (by linarith) (by linarith) ?_
    rw [show (C * -c + B * -b + A * -a) / (C + B + A) = -((A * a + B * b + C * c) / (A + B + C)) by
      rw [← neg_div]; congr 1 <;> ring]
    linarith

/-- weighted Popoviciu inequality -/
lemma popoviciu {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {A B C a b c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hcc : c ∈ Set.Icc l u) : 0 ≤ pop h A B C a b c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact pop_sorted hc hA hB hC ha hb hcc h1 h2
  · exact pop_sorted hc hA hB hC ha hb hcc h1 h2
  · rw [pop_swap2]; exact pop_sorted hc hA hC hB ha hcc hb h3 h2
  · rw [pop_swap2, pop_swap1]; exact pop_sorted hc hC hA hB hcc ha hb h3 h1
  · rw [pop_swap1]; exact pop_sorted hc hB hA hC hb ha hcc h1 h3
  · rw [pop_swap1, pop_swap2]; exact pop_sorted hc hB hC hA hb hcc ha h2 h3
  · rw [pop_swap1, pop_swap2, pop_swap1]; exact pop_sorted hc hC hB hA hcc hb ha h2 h1
  · rw [pop_swap1, pop_swap2, pop_swap1]; exact pop_sorted hc hC hB hA hcc hb ha h2 h1

lemma pop_sq {A B C a b c : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    pop (fun x => x ^ 2) A B C a b c = A * B * C / (A + B + C) *
      ((a - b) ^ 2 / (A + B) + (a - c) ^ 2 / (A + C) + (b - c) ^ 2 / (B + C)) := by
  unfold pop; field_simp; ring

/-- the degenerate quadratic form -/
def Th (B C a b c : ℝ) : ℝ := C * (b - c) ^ 2 + B * C * ((a - b) ^ 2 + (a - c) ^ 2)

lemma term_aux {k P S T x : ℝ} (hS : 0 < S) (hT : 0 < T) (h : k * (S * T) ≤ P) :
    k * x ^ 2 ≤ P / S * (x ^ 2 / T) := by
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

lemma pop_lower {e A B C a b c : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hA : 1/6 ≤ A) (hAB : B ≤ A)
    (hBC : C ≤ B) (hC : 0 < C) (hs : A + B + C ≤ 1)
    (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) (hc : c ∈ Set.Icc (-1) 1) :
    Th B C a b c / 24 ≤ pop (fun x => |x| ^ (2 - e)) A B C a b c := by
  have hB : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have h1 := popoviciu (hh_convex he he1) hA0 hB hC ha hb hc
  have h2 : pop (fun x => |x| ^ (2 - e)) A B C a b c =
      pop (hh e) A B C a b c + (1 - 3/2 * e) * pop (fun x => x ^ 2) A B C a b c := by
    unfold pop hh; ring
  have h3 : Th B C a b c / 12 ≤ pop (fun x => x ^ 2) A B C a b c := by
    rw [pop_sq hA0 hB hC]
    have t1 : B * C / 12 * (a - b) ^ 2 ≤ A * B * C / (A + B + C) * ((a - b) ^ 2 / (A + B)) := by
      refine term_aux (by positivity) (by positivity) ?_
      have : (A + B + C) * (A + B) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hB hC).le, mul_pos hB hC]
    have t2 : B * C / 12 * (a - c) ^ 2 ≤ A * B * C / (A + B + C) * ((a - c) ^ 2 / (A + C)) := by
      refine term_aux (by positivity) (by positivity) ?_
      have : (A + B + C) * (A + C) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hB hC).le, mul_pos hB hC]
    have t3 : C / 12 * (b - c) ^ 2 ≤ A * B * C / (A + B + C) * ((b - c) ^ 2 / (B + C)) := by
      refine term_aux (by positivity) (by positivity) ?_
      have : (A + B + C) * (B + C) ≤ 2 * B := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hC.le, mul_pos hB hC]
    unfold Th
    rw [mul_add, mul_add]; linarith
  have h4 : 0 ≤ pop (fun x => x ^ 2) A B C a b c := by
    rw [pop_sq hA0 hB hC]; positivity
  rw [h2]; nlinarith

