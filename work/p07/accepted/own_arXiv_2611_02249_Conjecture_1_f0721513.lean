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

lemma condA_two (C g x y : ℝ) (hC : 1 < C) (hx : 0 < x) (hxC : x ≤ C - 1)
    (hg : g = (C^2-1)/(2*C)) (hy : y = (x^2-1)/(2*x)) :
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hC0 : 0 < C := by linarith
  have : (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2)
      = (C^2+1)^2*(C^2-x^2)*((C^2-1)^2*x^2+4*C^4)/(16*C^4*x^2) := by
    rw [hg, hy]; field_simp; ring
  rw [this]
  have : 0 < C^2-x^2 := by nlinarith
  positivity

lemma condA_three (C g x y : ℝ) (hC : 1 < C) (hx : 0 ≤ x) (hxC : x ≤ C - 1)
    (hd : 3*x^2-1 ≠ 0)
    (hg : g = (C^3-3*C)/(3*C^2-1)) (hy : y = (x^3-3*x)/(3*x^2-1)) :
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hC0 : 0 < C := by linarith
  have hC1 : 1 < C^2 := by nlinarith
  have hd2 : 3*C^2-1 ≠ 0 := by nlinarith
  have : (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2)
      = (C^2+1)^2*(C^2-x^2)*(8*C^2)*((18*C^6-18*C^4+6*C^2+10)*x^4
        + (42*C^6-18*C^4-2*C^2-6)*x^2+8*C^2*(C^2-1)^2)/((3*x^2-1)^2*(3*C^2-1)^4) := by
    have g1 : g*(3*C^2-1) = C^3-3*C := by rw [hg]; exact div_mul_cancel₀ _ hd2
    have y1 : y*(3*x^2-1) = x^3-3*x := by rw [hy]; exact div_mul_cancel₀ _ hd
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hd2))]
    have e : ((C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2))*((3*x^2-1)^2*(3*C^2-1)^4)
      = (C^2*(3*C^2-1)^2-(g*(3*C^2-1))^2)^2*(C^2-x^2)*(3*x^2-1)^2
        + (C^2+1)^2*(C^2*(y*(3*x^2-1))^2*(3*C^2-1)^4
          - (g*(3*C^2-1))^2*(3*C^2-1)^2*x^2*(3*x^2-1)^2) := by ring
    rw [e, g1, y1]; ring
  rw [this]
  have h1 : 0 < C^2-x^2 := by nlinarith
  have h2 : 0 ≤ 18*C^6-18*C^4+6*C^2+10 := by
    have : 0 ≤ C^4*(C^2-1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h3 : 0 ≤ 42*C^6-18*C^4-2*C^2-6 := by
    have a1 : 0 ≤ C^4*(C^2-1) := mul_nonneg (by positivity) (by linarith)
    have a2 : 0 ≤ C^2*(C^2-1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  positivity

lemma condA_j_two (C g x y : ℝ) (hC : 1 < C) (hg0 : 0 < g) (hg : 2*g ≤ C)
    (hx : x = (C^2-1)/(2*C)) (hy : y = (g^2-1)/(2*g)) :
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hC0 : 0 < C := by linarith
  have : (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2)
      = (C^2+1)*(C^2-g^2)*((C^2-g^2)*(3*C^2-1)*g^2 - (C^2+1)*((2*C^2-1)*g^2-C^2))
        /(4*C^2*g^2) := by
    rw [hx, hy]; field_simp; ring
  rw [this]
  have hY : g^2 ≤ C^2/4 := by nlinarith
  have hY0 : 0 < g^2 := by positivity
  have hK : 1 < C^2 := by nlinarith
  have h1 : 0 < C^2-g^2 := by nlinarith
  have h2 : 0 ≤ (C^2-g^2)*(3*C^2-1)*g^2 - (C^2+1)*((2*C^2-1)*g^2-C^2) := by
    generalize g^2 = Y at *
    generalize C^2 = K at *
    have e : (K-Y)*(3*K-1)*Y - (K+1)*((2*K-1)*Y-K)
      = (3*K-1)*Y*(K/4-Y) + ((K+1)*(K-4*Y) + Y*(K+4)*(K+5)/4) := by ring
    rw [e]
    have a1 : 0 ≤ (3*K-1)*Y*(K/4-Y) :=
      mul_nonneg (mul_nonneg (by linarith) hY0.le) (by linarith)
    have a2 : 0 ≤ (K+1)*(K-4*Y) := mul_nonneg (by linarith) (by linarith)
    have a3 : 0 ≤ Y*(K+4)*(K+5)/4 := by
      have : 0 < K := by linarith
      positivity
    linarith
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) h1.le) h2) (by positivity)

lemma tan_mul (θ : ℝ) (h0 : 0 < θ) (k : ℕ) (hk : k*θ ≤ Real.pi) :
    k*Real.sin θ*Real.cos (k*θ) ≤ Real.cos θ*Real.sin (k*θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp; linarith [mul_comm (Real.sin θ) (Real.cos θ)]
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
    have hθ : θ ≤ Real.pi/2 := by nlinarith
    have ih' := ih (by nlinarith)
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hθ
    have hS := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ (k:ℝ)*θ) (by nlinarith)
    have e : ((k:ℝ)+1)*θ = k*θ+θ := by ring
    rw [e, Real.sin_add, Real.cos_add]
    have h1 := mul_nonneg hc (sub_nonneg.2 ih')
    have h2 : 0 ≤ ((k:ℝ)+1)*(Real.sin θ)^2*Real.sin (k*θ) := by positivity
    nlinarith

lemma condA_big (C g x y φ : ℝ) (hK : 7 ≤ C^2) (hC : 0 < C) (hg : 0 ≤ g) (hx : 0 ≤ x)
    (hg3 : g ≤ (C^3-3*C)/(3*C^2-1)) (hx3 : x ≤ (C^3-3*C)/(3*C^2-1))
    (hφ : 0 < φ) (hgx : g*x ≤ C/φ) (hy : 1/φ^2-2/3 ≤ y^2) :
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hd : 0 < 3*C^2-1 := by linarith
  have key : ∀ u, 0 ≤ u → u ≤ (C^3-3*C)/(3*C^2-1) →
      8*C^2*(C^4-1)/(3*C^2-1)^2 ≤ C^2-u^2 := by
    intro u hu h
    have h2 := pow_le_pow_left₀ hu h 2
    have : 8*C^2*(C^4-1)/(3*C^2-1)^2 = C^2 - ((C^3-3*C)/(3*C^2-1))^2 := by
      rw [div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_iff (pow_ne_zero _ hd.ne')]; ring
    linarith
  have k1 := key g hg hg3
  have k2 := key x hx hx3
  set W := 8*C^2*(C^4-1)/(3*C^2-1)^2 with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ C^4-1 := by nlinarith
    positivity
  have h1 : W^2*W ≤ (C^2-g^2)^2*(C^2-x^2) :=
    mul_le_mul (pow_le_pow_left₀ hW0 k1 2) k2 hW0 (sq_nonneg _)
  have h2 : 2/3*C^2*(C^2+1)^2 ≤ W^2*W := by
    have : W^2*W = 512*C^6*(C^4-1)^3/(3*C^2-1)^6 := by rw [hW]; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    obtain ⟨u, hu⟩ : ∃ u, C^2 = 7+u := ⟨C^2-7, by ring⟩
    have hu0 : 0 ≤ u := by linarith
    have e6 : C^6 = (7+u)^3 := by rw [← hu]; ring
    have e4 : C^4 = (7+u)^2 := by rw [← hu]; ring
    rw [e6, e4, hu]
    have : 0 ≤ 768*(7+u)^2*(6+u)^3*(8+u) - (3*(7+u)-1)^6 := by
      ring_nf; positivity
    have h3 : 0 ≤ 2/3*(7+u)*(8+u)^2*(768*(7+u)^2*(6+u)^3*(8+u) - (3*(7+u)-1)^6) :=
      mul_nonneg (by positivity) this
    nlinarith
  have h3 : g^2*x^2 ≤ C^2/φ^2 := by
    have := pow_le_pow_left₀ (mul_nonneg hg hx) hgx 2
    rwa [mul_pow, div_pow] at this
  have h4 : -(2/3*C^2) ≤ C^2*y^2-g^2*x^2 := by
    have := mul_le_mul_of_nonneg_left hy (sq_nonneg C)
    have e : C^2*(1/φ^2-2/3) = C^2/φ^2 - 2/3*C^2 := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (C^2+1))
  nlinarith

set_option maxHeartbeats 2000000 in
lemma condA (n p j : ℕ) (hn : 5 ≤ n) (hp : 2 ≤ p) (hpn : 2*p < n) (hj : 2 ≤ j) (hjn : 2*j ≤ n)
    (θ : ℝ) (hθ : θ = Real.pi/n) (hS : Real.sin (p*(j*θ)) ≠ 0) (C g x y : ℝ)
    (hCd : C = Real.cos θ/Real.sin θ) (hgd : g = Real.cos (p*θ)/Real.sin (p*θ))
    (hxd : x = Real.cos (j*θ)/Real.sin (j*θ)) (hyd : y = Real.cos (p*(j*θ))/Real.sin (p*(j*θ))) :
    1 < C ∧ 0 ≤ g ∧ 0 ≤ x ∧ x ≤ C-1 ∧ C^2+1 ≤ 2*(C^2-g^2) ∧
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hpi := Real.pi_pos
  have hn0 : (0:ℝ) < n := by positivity
  have hnr : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hnθ : n*θ = Real.pi := by rw [hθ]; field_simp
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hq : p*θ < Real.pi/2 := by
    have : (2:ℝ)*p < n := by exact_mod_cast hpn
    nlinarith
  have ha : j*θ ≤ Real.pi/2 := by
    have : (2:ℝ)*j ≤ n := by exact_mod_cast hjn
    nlinarith
  have hθ4 : θ < Real.pi/4 := by nlinarith
  have sθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have cθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq : 0 < Real.sin (p*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have cq : 0 < Real.cos (p*θ) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by linarith⟩
  have sa : 0 < Real.sin (j*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have ca : 0 ≤ Real.cos (j*θ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) ha
  have hC1 : 1 < C := by
    rw [hCd, lt_div_iff₀ sθ, one_mul, ← Real.cos_pi_div_two_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hθ0.le (by linarith) (by linarith)
  have hC0 : 0 < C := by linarith
  have hg0 : 0 < g := by rw [hgd]; positivity
  have hx0 : 0 ≤ x := by rw [hxd]; positivity
  have two : ∀ u, Real.sin u ≠ 0 → Real.cos (2*u)/Real.sin (2*u)
      = ((Real.cos u/Real.sin u)^2-1)/(2*(Real.cos u/Real.sin u)) := by
    intro u hu
    rw [Real.sin_two_mul, Real.cos_two_mul']
    by_cases hc : Real.cos u = 0
    · simp [hc]
    · field_simp
  have three : ∀ u, Real.sin u ≠ 0 → Real.cos (3*u)/Real.sin (3*u)
      = ((Real.cos u/Real.sin u)^3-3*(Real.cos u/Real.sin u))/(3*(Real.cos u/Real.sin u)^2-1) := by
    intro u hu
    have h1 : Real.sin (3*u) = (Real.sin u)^3*(3*(Real.cos u/Real.sin u)^2-1) := by
      rw [Real.sin_three_mul]; field_simp
      linear_combination (-3)*(Real.sin_sq_add_cos_sq u)
    have h2 : Real.cos (3*u)
        = (Real.sin u)^3*((Real.cos u/Real.sin u)^3-3*(Real.cos u/Real.sin u)) := by
      rw [Real.cos_three_mul]; field_simp
      linear_combination (3*Real.cos u)*(Real.sin_sq_add_cos_sq u)
    rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 3 hu)]
  have b2 : ∀ v, 2*θ ≤ v → v < Real.pi → Real.cos v/Real.sin v ≤ (C^2-1)/(2*C) := by
    intro v h1 h2
    have := cot_anti (by linarith) h1 h2
    rwa [two θ sθ.ne', ← hCd] at this
  have b3 : ∀ v, 3*θ ≤ v → v < Real.pi → Real.cos v/Real.sin v ≤ (C^3-3*C)/(3*C^2-1) := by
    intro v h1 h2
    have := cot_anti (by linarith) h1 h2
    rwa [three θ sθ.ne', ← hCd] at this
  have hg2 : g ≤ (C^2-1)/(2*C) := by rw [hgd]; exact b2 _ (by nlinarith) (by linarith)
  have hx2 : x ≤ (C^2-1)/(2*C) := by rw [hxd]; exact b2 _ (by nlinarith) (by linarith)
  have hg2' : 2*C*g ≤ C^2-1 := by rw [le_div_iff₀ (by positivity)] at hg2; linarith
  have hx2' : 2*C*x ≤ C^2-1 := by rw [le_div_iff₀ (by positivity)] at hx2; linarith
  have hxC : x ≤ C-1 := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨hC1, hg0.le, hx0, hxC, ?_, ?_⟩
  · have h1 := pow_le_pow_left₀ (by positivity) hg2' 2
    have h2 : 0 ≤ C^2-1 := by nlinarith
    by_contra h
    push Not at h
    nlinarith [mul_pos (pow_pos hC0 2) (sub_pos.2 h)]
  · rcases eq_or_lt_of_le hp with rfl | hp3
    · have hsin : Real.sin (2*(j*θ)) ≠ 0 := by simpa using hS
      have hx00 : 0 < x := by
        apply lt_of_le_of_ne hx0
        intro h
        apply hsin
        have : Real.cos (j*θ) = 0 := by
          rw [hxd] at h
          rcases div_eq_zero_iff.1 h.symm with h | h
          · exact h
          · exact absurd h sa.ne'
        rw [Real.sin_two_mul, this]; ring
      apply condA_two C g x y hC1 hx00 hxC
      · rw [hgd, hCd]; exact_mod_cast two θ sθ.ne'
      · rw [hyd, hxd]; exact_mod_cast two (j*θ) sa.ne'
    rcases eq_or_lt_of_le hj with rfl | hj3
    · apply condA_j_two C g x y hC1 hg0 (by nlinarith)
      · rw [hxd, hCd]; exact_mod_cast two θ sθ.ne'
      · rw [hyd, hgd, show (p:ℝ)*(((2:ℕ):ℝ)*θ) = 2*(p*θ) by push_cast; ring]
        exact two (p*θ) sq.ne'
    rcases eq_or_lt_of_le (show 3 ≤ p by omega) with hp3 | hp4
    · have hp3' : p = 3 := hp3.symm
      subst hp3'
      have hsin : Real.sin (3*(j*θ)) ≠ 0 := by simpa using hS
      apply condA_three C g x y hC1 hx0 hxC
      · intro h
        apply hsin
        rw [hxd] at h
        have : Real.sin (3*(j*θ))
            = (Real.sin (j*θ))^3*(3*(Real.cos (j*θ)/Real.sin (j*θ))^2-1) := by
          have := sa.ne'
          rw [Real.sin_three_mul]; field_simp
          linear_combination (-3)*(Real.sin_sq_add_cos_sq (j*θ))
        rw [this, h, mul_zero]
      · rw [hgd, hCd]; exact_mod_cast three θ sθ.ne'
      · rw [hyd, hxd]; exact_mod_cast three (j*θ) sa.ne'
    · have hp4r : (4:ℝ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
      have hj3r : (3:ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
      have hn9 : (9:ℝ) ≤ n := by exact_mod_cast (by omega : 9 ≤ n)
      have ha0 : 0 < j*θ := by positivity
      have hK : 7 ≤ C^2 := by
        have h1 : θ ≤ 0.35 := by nlinarith [Real.pi_lt_d2]
        have h2 : Real.sin θ ≤ 0.35 := (Real.sin_lt hθ0).le.trans h1
        have h3 : (Real.sin θ)^2 ≤ 0.1225 := by nlinarith
        rw [hCd, div_pow, le_div_iff₀ (by positivity), Real.cos_sq']
        linarith
      apply condA_big C g x y (p*(j*θ)) hK hC0 hg0.le hx0 _ _ (by positivity)
      · -- g x ≤ C/φ
        have h1 : g ≤ C/p := by
          have := tan_mul θ hθ0 p (by linarith)
          rw [hgd, hCd, div_div, div_le_div_iff₀ sq (by positivity)]
          linarith
        have h2 : x ≤ 1/(j*θ) := by
          rw [hxd, div_le_div_iff₀ sa ha0, one_mul]
          rcases eq_or_lt_of_le ha with h | h
          · rw [h]; simp
          · have h3 := (Real.lt_tan ha0 h).le
            have h4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
            rw [Real.tan_eq_sin_div_cos, le_div_iff₀ h4] at h3
            linarith
        calc g*x ≤ (C/p)*(1/(j*θ)) := mul_le_mul h1 h2 hx0 (by positivity)
          _ = C/(p*(j*θ)) := by field_simp
      · -- y² ≥ 1/φ² - 2/3
        have h1 := sin_sq_bound (p*(j*θ))
        have h2 : 0 < (Real.sin (p*(j*θ)))^2 := by positivity
        have hφ : 0 < p*(j*θ) := by positivity
        rw [hyd, div_pow, le_div_iff₀ h2, Real.cos_sq']
        have h3 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 3*(p*(j*θ))^2)
        have h4 : (Real.sin (p*(j*θ)))^2*(3+(p*(j*θ))^2)/(3*(p*(j*θ))^2)
            = (1/(p*(j*θ))^2-2/3)*(Real.sin (p*(j*θ)))^2 + (Real.sin (p*(j*θ)))^2 := by
          field_simp; ring
        have h5 : 3*(p*(j*θ))^2/(3*(p*(j*θ))^2) = 1 := div_self (by positivity)
        linarith
      · rw [hgd]; exact b3 _ (by nlinarith) (by linarith)
      · rw [hxd]; exact b3 _ (by nlinarith) (by linarith)

lemma geo (ψ : ℝ) (hψ : Real.sin ψ ≠ 0) (p : ℕ) :
    ∑ s ∈ Finset.range p, (cexp (-2*ψ*I))^s
      = (1-(cexp (-2*ψ*I))^p)*(1-I*((Real.cos ψ/Real.sin ψ : ℝ):ℂ))/2 := by
  have hs : ((Real.sin ψ : ℝ):ℂ) ≠ 0 := by exact_mod_cast hψ
  have hsc : ((Real.sin ψ : ℝ):ℂ)^2 + ((Real.cos ψ : ℝ):ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq ψ
  have hu : cexp (-2*ψ*I) = ((Real.cos ψ:ℝ) - (Real.sin ψ:ℝ)*I)^2 := by
    rw [show -2*(ψ:ℂ)*I = ((2:ℕ):ℂ)*((-ψ:ℝ)*I) by push_cast; ring, Complex.exp_nat_mul,
      Complex.exp_mul_I]
    push_cast [Complex.cos_neg, Complex.sin_neg]; ring
  have h1 : (1-cexp (-2*ψ*I))*(1-I*((Real.cos ψ/Real.sin ψ : ℝ):ℂ)) = 2 := by
    rw [hu, ofReal_div]
    generalize ((Real.sin ψ : ℝ):ℂ) = s at *
    generalize ((Real.cos ψ : ℝ):ℂ) = c at *
    field_simp
    linear_combination (norm := (ring_nf; simp only [I_sq, I_pow_three]; ring_nf)) (s + I*c)*hsc
  have h2 := mul_neg_geom_sum (cexp (-2*ψ*I)) p
  linear_combination (norm := ring_nf) (1/2)*(1-I*((Real.cos ψ/Real.sin ψ : ℝ):ℂ))*h2
    - (1/2)*(∑ s ∈ Finset.range p, (cexp (-2*ψ*I))^s)*h1

lemma expsq (ψ : ℝ) (p : ℕ) : (cexp (-2*ψ*I))^p
    = ((Real.cos (p*ψ):ℝ) - (Real.sin (p*ψ):ℝ)*I)^2 := by
  rw [← Complex.exp_nat_mul,
    show (p:ℂ)*(-2*(ψ:ℂ)*I) = ((2:ℕ):ℂ)*((-(p*ψ):ℝ)*I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_mul_I]
  push_cast [Complex.cos_neg, Complex.sin_neg]; ring

/-- closed form of one coefficient -/
lemma quot (θ ψ τ : ℝ) (p : ℕ) (hθ : Real.sin θ ≠ 0) (hψ : Real.sin ψ ≠ 0) (T L S K X : ℝ)
    (hT : T = 1-2*τ)
    (hL : L = Real.cos (p*θ)*T - Real.sin (p*θ)*(Real.cos θ/Real.sin θ))
    (hS : S = Real.sin (p*ψ-p*θ)) (hK : K = Real.cos (p*ψ-p*θ))
    (hX : X = -T*Real.sin (p*θ)*S + Real.sin (p*θ)*(Real.cos θ/Real.sin θ)*K
      - (Real.cos ψ/Real.sin ψ)*Real.sin (p*ψ)) :
    ((1-(cexp (-2*ψ*I))^p)/(∑ s ∈ Finset.range p, (cexp (-2*ψ*I))^s
      - ∑ s ∈ Finset.range p, (cexp (-2*θ*I))^s
      + (τ:ℂ)*((cexp (-2*ψ*I))^p - (cexp (-2*θ*I))^p))).im
    = -2*(Real.sin (p*ψ)*X/((L*S)^2+X^2)) := by
  rw [geo ψ hψ, geo θ hθ, expsq ψ, expsq θ]
  rw [Real.sin_sub] at hS
  rw [Real.cos_sub] at hK
  have hab := Real.sin_sq_add_cos_sq (p*ψ)
  have hcs := Real.sin_sq_add_cos_sq (p*θ)
  generalize Real.cos ψ/Real.sin ψ = G at *
  generalize Real.cos θ/Real.sin θ = C at *
  generalize Real.sin (p*ψ) = b at *
  generalize Real.cos (p*ψ) = a at *
  generalize Real.sin (p*θ) = s at *
  generalize Real.cos (p*θ) = c at *
  have hw : ((a:ℂ) - b*I) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    rw [h1, h2] at hab; norm_num at hab
  have hN : 1-((a:ℂ)-b*I)^2 = (I*((a:ℂ)-b*I))*((2*b:ℝ):ℂ) := by
    apply Complex.ext
    · simp [pow_two]; linear_combination -hab
    · simp [pow_two]; ring
  have hD : (1-((a:ℂ)-b*I)^2)*(1-I*(G:ℂ))/2 - (1-((c:ℂ)-s*I)^2)*(1-I*(C:ℂ))/2
      + (τ:ℂ)*(((a:ℂ)-b*I)^2 - ((c:ℂ)-s*I)^2) = (I*((a:ℂ)-b*I))*(((L*S:ℝ):ℂ)+(X:ℂ)*I) := by
    have hN' : 1-((c:ℂ)-s*I)^2 = (I*((c:ℂ)-s*I))*((2*s:ℝ):ℂ) := by
      apply Complex.ext
      · simp [pow_two]; linear_combination -hcs
      · simp [pow_two]; ring
    rw [hN, hN', hX, hL, hS, hK, hT]
    apply Complex.ext
    · simp [pow_two]
      linear_combination (C*c*s - 2*s^2*τ + s^2 + τ)*hab + (2*b^2*τ-b^2-τ)*hcs
    · simp [pow_two]
      linear_combination (-C*s^2 - 2*c*s*τ + c*s)*hab + (2*a*b*τ-a*b)*hcs
  rw [hD, hN, mul_div_mul_left _ _ (mul_ne_zero I_ne_zero hw), Complex.div_im]
  have : Complex.normSq (((L*S:ℝ):ℂ)+(X:ℂ)*I) = (L*S)^2+X^2 := by
    rw [Complex.normSq_add_mul_I]
  rw [this]
  simp
  ring

set_option maxHeartbeats 2000000 in
/-- the real pair inequality -/
lemma pair (n p j : ℕ) (hn : 5 ≤ n) (hp : 2 ≤ p) (hpn : 2*p < n) (hj : 2 ≤ j) (hjn : 2*j ≤ n)
    (θ : ℝ) (hθ : θ = Real.pi/n) (T L S K C s c Gp Gm Xp Xm : ℝ)
    (hC : C = Real.cos θ/Real.sin θ) (hs : s = Real.sin (p*θ)) (hc : c = Real.cos (p*θ))
    (hS : S = Real.sin (p*(j*θ))) (hK : K = Real.cos (p*(j*θ)))
    (hGp : Gp = Real.cos (θ+j*θ)/Real.sin (θ+j*θ)) (hGm : Gm = Real.cos (θ-j*θ)/Real.sin (θ-j*θ))
    (hT1 : -1 ≤ T) (hT2 : s*C*T ≤ c) (hL : L = c*T - s*C)
    (hXp : Xp = -T*s*S + s*C*K - Gp*(s*K+c*S)) (hXm : Xm = T*s*S + s*C*K - Gm*(s*K-c*S)) :
    0 ≤ (s*K+c*S)*Xp/((L*S)^2+Xp^2) + (s*K-c*S)*Xm/((L*S)^2+Xm^2) := by
  have hpi := Real.pi_pos
  have hn0 : (0:ℝ) < n := by positivity
  have hnr : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hnθ : n*θ = Real.pi := by rw [hθ]; field_simp
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hq : p*θ < Real.pi/2 := by
    have : (2:ℝ)*p < n := by exact_mod_cast hpn
    nlinarith
  have ha : j*θ ≤ Real.pi/2 := by
    have : (2:ℝ)*j ≤ n := by exact_mod_cast hjn
    nlinarith
  have hθ4 : θ < Real.pi/4 := by nlinarith
  have h2a : 2*θ ≤ j*θ := by nlinarith
  have sθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have sq : 0 < s := by
    rw [hs]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sa : 0 < Real.sin (j*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sp : 0 < Real.sin (θ+j*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sm : 0 < Real.sin (j*θ-θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have cm : 0 ≤ Real.cos (j*θ-θ) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hGm' : Gm = -(Real.cos (j*θ-θ)/Real.sin (j*θ-θ)) := by
    rw [hGm, ← Real.cos_neg, ← neg_neg (Real.sin (θ-j*θ)), ← Real.sin_neg, neg_sub, div_neg]
  have hCp : 0 < C := by
    rw [hC]; exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) sθ
  by_cases hS0 : S = 0
  · have h1 : Gp ≤ C := by rw [hGp, hC]; exact cot_anti hθ0 (by nlinarith) (by linarith)
    have h2 : Gm ≤ C := by
      have : 0 ≤ Real.cos (j*θ-θ)/Real.sin (j*θ-θ) := by positivity
      linarith
    have e1 : (s*K+c*S)*Xp = (s*K)^2*(C-Gp) := by rw [hXp, hS0]; ring
    have e2 : (s*K-c*S)*Xm = (s*K)^2*(C-Gm) := by rw [hXm, hS0]; ring
    rw [e1, e2]
    have := sub_nonneg.2 h1
    have := sub_nonneg.2 h2
    positivity
  obtain ⟨hC1, hg0, hx0, hxC, hLc, hA⟩ := condA n p j hn hp hpn hj hjn θ hθ (hS ▸ hS0)
    C (c/s) (Real.cos (j*θ)/Real.sin (j*θ)) (K/S) hC (by rw [hs, hc]) rfl (by rw [hS, hK])
  set x := Real.cos (j*θ)/Real.sin (j*θ) with hx
  have gp : (C+x)*Gp = x*C-1 := by
    rw [hGp, hC, hx, Real.sin_add, Real.cos_add]
    rw [Real.sin_add] at sp
    have := sp.ne'
    field_simp
    ring
  have gm : (C-x)*Gm = -(x*C+1) := by
    have e1 : C-x = Real.sin (j*θ-θ)/(Real.sin θ*Real.sin (j*θ)) := by
      rw [hC, hx, Real.sin_sub]; field_simp
    have e2 : x*C+1 = Real.cos (j*θ-θ)/(Real.sin θ*Real.sin (j*θ)) := by
      rw [hC, hx, Real.cos_sub]; field_simp
    rw [hGm', e1, e2]
    have h3 := sm.ne'
    generalize Real.sin (j*θ-θ) = σ at h3 ⊢
    generalize Real.cos (j*θ-θ) = κ
    field_simp
  have hsn := sq.ne'
  have t0 : 0 ≤ c/s - T*C := by
    have : c/s - T*C = (c-s*C*T)/s := by field_simp
    rw [this]; exact div_nonneg (by linarith) sq.le
  have main := core C (c/s) x (K/S) (c/s-T*C) hC1 hg0 hLc hxC (by linarith) t0
    (by nlinarith) hA (C*Xp/(S*s)) (-(C*Xm/(S*s)))
    (by rw [hXp]; field_simp; linear_combination (-(C*(s*K+c*S)))*gp)
    (by rw [hXm]; field_simp; linear_combination (-(C*(s*K-c*S)))*gm)
  have hLL : L = -(s*(C^2-(c/s)^2+(c/s)*(c/s-T*C))/C) := by
    rw [hL]; field_simp; ring
  set Λ := C^2-(c/s)^2+(c/s)*(c/s-T*C) with hΛ
  have hΛp : 0 < Λ := by nlinarith [mul_nonneg hg0 t0]
  have t1 : (s*K+c*S)*Xp/((L*S)^2+Xp^2)
      = C*((c/s+K/S)*(C*Xp/(S*s))/(Λ^2+(C*Xp/(S*s))^2)) := by
    have d1 : 0 < Λ^2+(C*Xp/(S*s))^2 := by positivity
    have d2 : (L*S)^2+Xp^2 = (S*s/C)^2*(Λ^2+(C*Xp/(S*s))^2) := by
      rw [hLL]; field_simp
    have n1 : (s*K+c*S)*Xp = (S*s/C)^2*(C*((c/s+K/S)*(C*Xp/(S*s)))) := by field_simp; ring
    rw [d2, n1, mul_div_mul_left _ _ (by positivity), mul_div_assoc]
  have t2 : (s*K-c*S)*Xm/((L*S)^2+Xm^2)
      = C*((c/s-K/S)*(-(C*Xm/(S*s)))/(Λ^2+(-(C*Xm/(S*s)))^2)) := by
    have d1 : 0 < Λ^2+(-(C*Xm/(S*s)))^2 := by positivity
    have d2 : (L*S)^2+Xm^2 = (S*s/C)^2*(Λ^2+(-(C*Xm/(S*s)))^2) := by
      rw [hLL]; field_simp
    have n1 : (s*K-c*S)*Xm = (S*s/C)^2*(C*((c/s-K/S)*(-(C*Xm/(S*s))))) := by field_simp; ring
    rw [d2, n1, mul_div_mul_left _ _ (by positivity), mul_div_assoc]
  rw [t1, t2, ← mul_add]
  exact mul_nonneg hCp.le main

/-- The root of unity `μ = exp(-2πi/n)` of the source. -/
noncomputable def mu (n : ℕ) : ℂ := cexp (-2 * Real.pi * I / n)

/-- `F(k) = ∑_{s=0}^{m} μ^{sk}`. -/
noncomputable def F (n m k : ℕ) : ℂ := ∑ s ∈ Finset.range (m + 1), mu n ^ (s * k)

/-- The coefficient `c_j(τ)` of `|η̂(j)|²` in the second-order expansion of Theorem 7 of the source:
`c_j(τ) = (2/n) sin(πp/n) Im[(1 - μ^{p(j+1)}) / (F(j+1) - F(1) + τ(μ^{p(j+1)} - μ^p))]`,
where `p = m + 1`. -/
noncomputable def coeff (n m j : ℕ) (τ : ℝ) : ℝ :=
  2 / n * Real.sin (Real.pi * (m + 1 : ℕ) / n) *
    ((1 - mu n ^ ((m + 1) * (j + 1))) /
      (F n m (j + 1) - F n m 1 + (τ : ℂ) * (mu n ^ ((m + 1) * (j + 1)) - mu n ^ (m + 1)))).im

/-- The threshold `τ*_m = sin(πm/n) / (2 cos(π/n) sin(π(m+1)/n))`. -/
noncomputable def tauStar (n m : ℕ) : ℝ :=
  Real.sin (Real.pi * m / n) / (2 * Real.cos (Real.pi / n) * Real.sin (Real.pi * (m + 1 : ℕ) / n))

/-- Conjecture 1 of P. Chebotarev, "How the eigenvalue region of standardized Laplacians leaves the
2005 polygon", arXiv:2611.02249: for all `n ≥ 5`, `m ≥ 1` with `2(m+1) < n`, every pair sum
`c_j(τ) + c_{n-j}(τ)`, `2 ≤ j ≤ n/2`, is nonpositive for `τ*_m ≤ τ ≤ 1`. -/
def Statement : Prop :=
  ∀ n m j : ℕ, 5 ≤ n → 1 ≤ m → 2 * (m + 1) < n → 2 ≤ j → 2 * j ≤ n →
    ∀ τ : ℝ, tauStar n m ≤ τ → τ ≤ 1 → coeff n m j τ + coeff n m (n - j) τ ≤ 0

set_option maxHeartbeats 2000000 in
theorem solution : Statement := by
  intro n m j hn hm hmn hj hjn τ hτ1 hτ2
  have hpi := Real.pi_pos
  have hn0 : (0:ℝ) < n := by positivity
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hnr : (5:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.pi/n := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hnθ : n*θ = Real.pi := by rw [hθ]; field_simp
  have hnθc : (n:ℂ)*(θ:ℂ) = (Real.pi:ℂ) := by exact_mod_cast hnθ
  obtain ⟨p, hp⟩ : ∃ p, p = m+1 := ⟨_, rfl⟩
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hq : p*θ < Real.pi/2 := by
    have : (2:ℝ)*p < n := by exact_mod_cast (by omega : 2*p < n)
    nlinarith
  have ha : j*θ ≤ Real.pi/2 := by
    have : (2:ℝ)*j ≤ n := by exact_mod_cast hjn
    nlinarith
  have hθ4 : θ < Real.pi/4 := by nlinarith
  have h2a : 2*θ ≤ j*θ := by nlinarith
  have sθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have cθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq : 0 < Real.sin (p*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sp : Real.sin (θ+j*θ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  have sm : Real.sin (θ-j*θ) ≠ 0 := by
    have : 0 < Real.sin (j*θ-θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [← neg_sub, Real.sin_neg]
    exact (neg_neg_of_pos this).ne
  have m1 : mu n = cexp (-2*(θ:ℂ)*I) := by
    unfold mu; congr 1; rw [hθ]; push_cast; ring
  have mp : mu n^(j+1) = cexp (-2*((θ+j*θ:ℝ):ℂ)*I) := by
    rw [m1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have mm : mu n^(n-j+1) = cexp (-2*((θ-j*θ:ℝ):ℂ)*I) := by
    rw [m1, ← Complex.exp_nat_mul]
    have h1 : ((n-j+1:ℕ):ℂ) = (n:ℂ)-j+1 := by
      push_cast [Nat.cast_sub (by omega : j ≤ n)]; ring
    have h2 : ((n-j+1:ℕ):ℂ)*(-2*(θ:ℂ)*I) = -2*((θ-j*θ:ℝ):ℂ)*I - 2*Real.pi*I := by
      rw [h1]; push_cast; linear_combination (-2*I)*hnθc
    rw [h2, Complex.exp_periodic.sub_eq]
  have hF : ∀ k, F n m k = ∑ s ∈ Finset.range p, (mu n^k)^s := by
    intro k; unfold F; rw [hp]
    exact Finset.sum_congr rfl fun s _ => by rw [← pow_mul, mul_comm]
  have hco : ∀ k, coeff n m k τ = 2/n*Real.sin (p*θ)*((1-(mu n^(k+1))^p)/
      (∑ s ∈ Finset.range p, (mu n^(k+1))^s - ∑ s ∈ Finset.range p, (cexp (-2*(θ:ℂ)*I))^s
        + (τ:ℂ)*((mu n^(k+1))^p - (cexp (-2*(θ:ℂ)*I))^p))).im := by
    intro k
    unfold coeff
    rw [hF, hF, ← hp, mul_comm p (k+1), pow_mul, pow_one, ← m1,
      show Real.pi*(p:ℝ)/n = p*θ by rw [hθ]; ring]
  have e1 : (p:ℝ)*(θ+j*θ)-p*θ = p*(j*θ) := by ring
  have e2 : (p:ℝ)*(θ-j*θ)-p*θ = -(p*(j*θ)) := by ring
  have e3 : Real.sin (p*(θ+j*θ))
      = Real.sin (p*θ)*Real.cos (p*(j*θ)) + Real.cos (p*θ)*Real.sin (p*(j*θ)) := by
    rw [mul_add, Real.sin_add]
  have e4 : Real.sin (p*(θ-j*θ))
      = Real.sin (p*θ)*Real.cos (p*(j*θ)) - Real.cos (p*θ)*Real.sin (p*(j*θ)) := by
    rw [mul_sub, Real.sin_sub]
  have q1 := quot θ (θ+j*θ) τ p sθ.ne' sp (1-2*τ) _ _ _ _ rfl rfl rfl rfl rfl
  have q2 := quot θ (θ-j*θ) τ p sθ.ne' sm (1-2*τ) _ _ _ _ rfl rfl rfl rfl rfl
  rw [e1, e3] at q1
  rw [e2, e4, Real.sin_neg, Real.cos_neg] at q2
  have hT2 : Real.sin (p*θ)*(Real.cos θ/Real.sin θ)*(1-2*τ) ≤ Real.cos (p*θ) := by
    unfold tauStar at hτ1
    rw [← hp, ← hθ, show Real.pi*(p:ℝ)/n = p*θ by rw [hθ]; ring,
      show Real.pi*(m:ℝ)/n = p*θ-θ by rw [hθ, hp]; push_cast; ring,
      div_le_iff₀ (by positivity), Real.sin_sub] at hτ1
    have : Real.sin (p*θ)*(Real.cos θ/Real.sin θ)*(1-2*τ)
      = Real.sin (p*θ)*Real.cos θ*(1-2*τ)/Real.sin θ := by ring
    rw [this, div_le_iff₀ sθ]
    linarith
  have key := pair n p j hn (by omega) (by omega) hj hjn θ hθ (1-2*τ) _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl (by linarith) hT2 rfl rfl rfl
  rw [hco, hco, mp, mm, q1, q2]
  have hpos : 0 ≤ 2/(n:ℝ)*Real.sin (p*θ) := by positivity
  have := mul_nonneg hpos key
  have fin : ∀ A B B' : ℝ, B = B' → 0 ≤ 2/(n:ℝ)*Real.sin (p*θ)*(A+B) →
      2/(n:ℝ)*Real.sin (p*θ)*(-2*A) + 2/(n:ℝ)*Real.sin (p*θ)*(-2*B') ≤ 0 := by
    intro A B B' h h'
    rw [← h]; linarith
  refine fin _ _ _ ?_ this
  ring_nf

end Swarm
