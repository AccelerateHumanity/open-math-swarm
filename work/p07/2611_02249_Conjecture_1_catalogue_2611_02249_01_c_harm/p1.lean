import Mathlib
namespace Swarm
open Complex

set_option maxHeartbeats 2000000 in
/-- core, case z > 0 -/
lemma core_pos (C g x B t Z : ℝ) (hC : 1 < C) (hg : 0 ≤ g) (hL : C^2+1 ≤ 2*(C^2-g^2))
    (hx1 : x ≤ C-1) (hx2 : -(C-1) ≤ x) (ht0 : 0 ≤ t) (ht : t ≤ g + C)
    (hA : 0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(B^2-g^2*x^2))
    (hz : 0 < B - g*x) (hZ : (C^2-x^2)*Z = (C^2+1)*(B-g*x)) :
    0 ≤ (C^2-g^2+g*t)^2*(g*t+Z*(B-g*x)) + (t-Z*(C+x))*(t+Z*(C-x))*(g*t-Z*(B+g*x)) := by
  have hQ : 0 < C^2-x^2 := by nlinarith
  have hE : 0 < C^2+1 := by positivity
  have hZp : 0 < Z := by
    by_contra h
    push Not at h
    have : 0 < (C^2+1)*(B-g*x) := mul_pos hE hz
    nlinarith [mul_nonneg hQ.le (neg_nonneg.2 h)]
  obtain ⟨r, hr⟩ : ∃ r, t = Z*r := ⟨t/Z, by field_simp⟩
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hZp (neg_pos.2 h)]
  obtain ⟨w, hw⟩ : ∃ w, r = w + x := ⟨r-x, by ring⟩
  have hL0 : 0 < C^2-g^2 := by linarith
  set L0 := C^2-g^2 with hL0d
  have key : 0 ≤ (L0+g*t)^2*(g*w+B) + Z^2*(w^2-C^2)*(g*w-B) := by
    have hs : 0 < g*w+B := by nlinarith [mul_nonneg hg hr0]
    have hsz : B-g*x ≤ g*w+B := by nlinarith [mul_nonneg hg hr0]
    rcases le_total (w^2) (C^2) with h1 | h1
    · rcases le_total (g*w) B with h2 | h2
      · have : 0 ≤ (C^2-w^2)*(B-g*w) := mul_nonneg (by linarith) (by linarith)
        have h3 := mul_nonneg (sq_nonneg Z) this
        have h4 : 0 ≤ (L0+g*t)^2*(g*w+B) := by positivity
        nlinarith
      · have hwx : x^2 ≤ w^2 := by
          rcases le_total 0 x with h3 | h3
          · have : x ≤ w := by
              by_contra h
              push Not at h
              nlinarith [mul_nonneg hg (sub_nonneg.2 h.le)]
            nlinarith
          · nlinarith
        have a1 : L0^2 + (C^2+1)*(g*t) ≤ (L0+g*t)^2 := by
          have : 0 ≤ g*t := mul_nonneg hg ht0
          nlinarith [sq_nonneg (g*t)]
        have a2 : (L0^2 + (C^2+1)*(g*t))*(g*w+B) ≤ (L0+g*t)^2*(g*w+B) :=
          mul_le_mul_of_nonneg_right a1 hs.le
        have a3 : (C^2+1)*(g*t)*(B-g*x) ≤ (C^2+1)*(g*t)*(g*w+B) :=
          mul_le_mul_of_nonneg_left hsz (by positivity)
        have a4 : (C^2+1)*(g*t)*(B-g*x) = Z^2*(C^2-x^2)*(g*r) := by
          have : (C^2+1)*(g*t)*(B-g*x) = (g*t)*((C^2+1)*(B-g*x)) := by ring
          rw [this, ← hZ, hr]; ring
        have a5 : Z^2*(C^2-w^2)*(g*w-B) ≤ Z^2*(C^2-x^2)*(g*w-B) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Z)
        have a6 : -(Z^2*(C^2-x^2)*(B+g*x)) ≤ L0^2*(g*w+B) := by
          have b1 : -((C^2+1)^2*(B+g*x)*(B-g*x)) ≤ L0^2*(C^2-x^2) := by nlinarith
          have b2 := mul_le_mul_of_nonneg_right b1 hz.le
          have b3 : -(Z^2*(C^2-x^2)*(B+g*x))*(C^2-x^2) ≤ L0^2*(B-g*x)*(C^2-x^2) := by
            have : -(Z^2*(C^2-x^2)*(B+g*x))*(C^2-x^2) = -(((C^2-x^2)*Z)^2*(B+g*x)) := by ring
            rw [this, hZ]; nlinarith
          have b4 := le_of_mul_le_mul_right b3 hQ
          exact b4.trans (mul_le_mul_of_nonneg_left hsz (sq_nonneg _))
        have a7 : Z^2*(C^2-x^2)*(g*w-B) = Z^2*(C^2-x^2)*(g*r) - Z^2*(C^2-x^2)*(B+g*x) := by
          rw [hw]; ring
        nlinarith
    · rcases le_total B (g*w) with h2 | h2
      · have h3 : 0 ≤ Z^2*(w^2-C^2)*(g*w-B) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
        have h4 : 0 ≤ (L0+g*t)^2*(g*w+B) := by positivity
        linarith
      · have hwC : C ≤ w := by
          by_contra h
          push Not at h
          nlinarith
        have c1 : w ≤ C*r := by rw [hw]; nlinarith
        have c2 : Z*w ≤ L0+g*t := by
          have d1 : Z*w ≤ Z*(C*r) := mul_le_mul_of_nonneg_left c1 hZp.le
          have d2 : Z*(C*r) = C*t := by rw [hr]; ring
          have hgC : 0 ≤ C-g := by nlinarith
          have d3 := mul_le_mul_of_nonneg_left ht hgC
          nlinarith
        have c3 : (Z*w)^2 ≤ (L0+g*t)^2 := pow_le_pow_left₀ (by nlinarith) c2 2
        have c4 := mul_le_mul_of_nonneg_right c3 hs.le
        have c5 : Z^2*(w^2-C^2)*(B-g*w) ≤ (Z*w)^2*(g*w+B) := by
          have hgw : 0 ≤ g*w := mul_nonneg hg (by linarith)
          have e1 : Z^2*(w^2-C^2)*(B-g*w) ≤ (Z*w)^2*(B-g*w) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            nlinarith [mul_nonneg (sq_nonneg Z) (sq_nonneg C)]
          exact e1.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
        nlinarith
  have := mul_nonneg hZp.le key
  have e : (L0+g*t)^2*(g*t+Z*(B-g*x)) + (t-Z*(C+x))*(t+Z*(C-x))*(g*t-Z*(B+g*x))
      = Z*((L0+g*t)^2*(g*w+B) + Z^2*(w^2-C^2)*(g*w-B)) := by
    have ht' : t = Z*(w+x) := by rw [hr, hw]
    have : (t-Z*(C+x))*(t+Z*(C-x))*(g*t-Z*(B+g*x)) = Z*(Z^2*(w^2-C^2)*(g*w-B)) := by
      rw [ht']; ring
    have h2 : g*t+Z*(B-g*x) = Z*(g*w+B) := by rw [ht']; ring
    rw [this, h2]; ring
  rw [e]; exact this

/-- the pair inequality in cotangent variables -/
lemma core (C g x y t : ℝ) (hC : 1 < C) (hg : 0 ≤ g) (hL : C^2+1 ≤ 2*(C^2-g^2))
    (hx1 : x ≤ C-1) (hx2 : -(C-1) ≤ x) (ht0 : 0 ≤ t) (ht : t ≤ g + C)
    (hA : 0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2)) (r1 r2 : ℝ)
    (h1 : (C+x)*(r1-t) = (C^2+1)*(C*y-g*x)) (h2 : (C-x)*(t-r2) = (C^2+1)*(C*y-g*x)) :
    0 ≤ (g+y)*r1/((C^2-g^2+g*t)^2+r1^2) + (g-y)*r2/((C^2-g^2+g*t)^2+r2^2) := by
  have hQ : 0 < C^2-x^2 := by nlinarith
  obtain ⟨Z, hZ⟩ : ∃ Z, (C^2-x^2)*Z = (C^2+1)*(C*y-g*x) :=
    ⟨(C^2+1)*(C*y-g*x)/(C^2-x^2), by field_simp⟩
  have hp : 0 < C+x := by linarith
  have hm : 0 < C-x := by linarith
  have e1 : r1 = t+Z*(C-x) := by
    apply mul_left_cancel₀ hp.ne'; linear_combination h1 - hZ
  have e2 : r2 = t-Z*(C+x) := by
    apply mul_left_cancel₀ hm.ne'; linear_combination hZ - h2
  have hP : 0 ≤ (C^2-g^2+g*t)^2*(g*t+Z*(C*y-g*x)) + (t-Z*(C+x))*(t+Z*(C-x))*(g*t-Z*(C*y+g*x)) := by
    rcases lt_trichotomy (C*y-g*x) 0 with h | h | h
    · have := core_pos C g (-x) (-(C*y)) t (-Z) hC hg hL (by linarith) (by linarith) ht0 ht
        (by nlinarith) (by linarith) (by linear_combination -hZ)
      nlinarith
    · have hz0 : Z = 0 := by
        rw [h, mul_zero] at hZ
        exact (mul_eq_zero.1 hZ).resolve_left hQ.ne'
      rw [hz0]; simp only [zero_mul, sub_zero, add_zero]; positivity
    · exact core_pos C g x (C*y) t Z hC hg hL hx1 hx2 ht0 ht (by nlinarith) h hZ
  have hLp : 0 < C^2-g^2+g*t := by nlinarith [mul_nonneg hg ht0]
  have d1 : 0 < (C^2-g^2+g*t)^2+r1^2 := by positivity
  have d2 : 0 < (C^2-g^2+g*t)^2+r2^2 := by positivity
  rw [div_add_div _ _ d1.ne' d2.ne']
  apply div_nonneg _ (by positivity)
  rw [e1, e2]
  nlinarith

lemma cot_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < Real.pi) :
    Real.cos v / Real.sin v ≤ Real.cos u / Real.sin u := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (hu.trans_le huv) hv
  rw [div_le_div_iff₀ h2 h1]
  have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 huv) (by linarith)
  rw [Real.sin_sub] at this
  linarith

/-- `cos v ≥ 1 - v²/2 + v⁴/24 - v⁶/720`, in the form needed: `sin² x (3 + x²) ≤ 3 x²`. -/
lemma sin_sq_bound (x : ℝ) : (Real.sin x)^2*(3+x^2) ≤ 3*x^2 := by
  have mono : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 →
      (∀ x, 0 ≤ x → 0 ≤ f' x) → ∀ x, 0 ≤ x → 0 ≤ f x := by
    intro f f' hd h0 hp x hx
    have : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hd x).deriv]; exact hp x (le_of_lt hx)
    have := this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    rwa [h0] at this
  have s1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x := fun x hx => by linarith [Real.sin_le hx]
  have s2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x^2/2 - 1 + Real.cos x := by
    apply mono _ (fun x => x - Real.sin x) _ (by simp) s1
    intro x
    have := (((hasDerivAt_pow 2 x).div_const 2).sub_const 1).add (Real.hasDerivAt_cos x)
    exact this.congr_deriv (by norm_num; ring)
  have s3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x^3/6 - x + Real.sin x := by
    apply mono _ (fun x => x^2/2 - 1 + Real.cos x) _ (by simp) s2
    intro x
    have := (((hasDerivAt_pow 3 x).div_const 6).sub (hasDerivAt_id x)).add (Real.hasDerivAt_sin x)
    exact this.congr_deriv (by norm_num; ring)
  have s4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x^4/24 - x^2/2 + 1 - Real.cos x := by
    apply mono _ (fun x => x^3/6 - x + Real.sin x) _ (by simp) s3
    intro x
    have := ((((hasDerivAt_pow 4 x).div_const 24).sub
      ((hasDerivAt_pow 2 x).div_const 2)).add_const 1).sub (Real.hasDerivAt_cos x)
    exact this.congr_deriv (by norm_num; ring)
  have s5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x^5/120 - x^3/6 + x - Real.sin x := by
    apply mono _ (fun x => x^4/24 - x^2/2 + 1 - Real.cos x) _ (by simp) s4
    intro x
    have := ((((hasDerivAt_pow 5 x).div_const 120).sub
      ((hasDerivAt_pow 3 x).div_const 6)).add (hasDerivAt_id x)).sub (Real.hasDerivAt_sin x)
    exact this.congr_deriv (by norm_num; ring)
  have s6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x^6/720 - x^4/24 + x^2/2 - 1 + Real.cos x := by
    apply mono _ (fun x => x^5/120 - x^3/6 + x - Real.sin x) _ (by simp) s5
    intro x
    have := (((((hasDerivAt_pow 6 x).div_const 720).sub
      ((hasDerivAt_pow 4 x).div_const 24)).add ((hasDerivAt_pow 2 x).div_const 2)).sub_const 1).add
      (Real.hasDerivAt_cos x)
    exact this.congr_deriv (by norm_num; ring)
  rcases le_total (x^2) (3/2) with h | h
  · have h6 := s6 (2*|x|) (by positivity)
    have hc : Real.cos (2*|x|) = 1 - 2*(Real.sin x)^2 := by
      rw [← abs_two, ← abs_mul, Real.cos_abs, abs_two, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq x]
    have e2 : (2*|x|)^2 = 4*x^2 := by rw [mul_pow, sq_abs]; norm_num
    have e4 : (2*|x|)^4 = 16*(x^2)^2 := by rw [show (2*|x|)^4 = ((2*|x|)^2)^2 by ring, e2]; ring
    have e6 : (2*|x|)^6 = 64*(x^2)^3 := by rw [show (2*|x|)^6 = ((2*|x|)^2)^3 by ring, e2]; ring
    rw [hc, e2, e4, e6] at h6
    set z := x^2
    have hz : 0 ≤ z := sq_nonneg x
    have h7 : (Real.sin x)^2 ≤ z - z^2/3 + 2*z^3/45 := by linarith
    have h8 := mul_le_mul_of_nonneg_right h7 (by linarith : (0:ℝ) ≤ 3+z)
    have h9 : 0 ≤ z^3*(3/2-z) := mul_nonneg (by positivity) (by linarith)
    have h10 : 0 ≤ z^3 := by positivity
    nlinarith
  · have := Real.sin_sq_le_one x
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ 3+x^2)]
