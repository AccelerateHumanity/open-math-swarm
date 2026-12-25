import Mathlib
namespace Swarm

set_option maxHeartbeats 1000000 in
/-- The purely arithmetical core. `a = x₂₅`, `b = x₃₃`; all other edge types are listed. -/
lemma core (n2 n3 n4 n5 a b p q r s t u v w : ℤ)
    (h2 : 2 * n2 = 2 * p + q + r + a) (h3 : 3 * n3 = q + 2 * b + s + t)
    (h4 : 4 * n4 = r + s + 2 * u + v) (h5 : 5 * n5 = a + t + v + 2 * w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (l1 : 0 < a → 0 < b → 0 < q + r + t + v) (l2 : 0 < a → 0 < b → 0 < q + s + t)
    (hn : n2 + n3 + n4 + n5 ≤ 45) :
    (p + q + r + a + b + s + t + u + v + w) * (4 * n2 + 9 * n3 + 16 * n4 + 25 * n5) ≤
    (n2 + n3 + n4 + n5) *
      (4 * p + 6 * q + 8 * r + 10 * a + 9 * b + 12 * s + 15 * t + 16 * u + 20 * v + 25 * w) := by
  by_contra hcon
  push Not at hcon
  have hn4 : 0 ≤ n4 := by omega
  -- weighted order
  have hW : 21 * a + 20 * b + 30 * p + 25 * q + (45 * r + 35 * s + 32 * t + 30 * u + 27 * v + 24 * w) / 2
      ≤ 1350 := by omega
  -- the key quadratic inequality
  have key : 2 * (a * b) > (108 * p + 32 * q + 6 * r + 14 * s + 50 * t + 72 * u + 150 * v + 270 * w) * a
      + (100 * p + 30 * q + 5 * r + 15 * s + 48 * t + 70 * u + 143 * v + 256 * w) * b := by
    have hrem : 0 ≤ 20*(p*q) + 60*(p*r) + 200*(p*s) + 308*(p*t) + 360*(p*u) + 528*(p*v) + 756*(p*w) + 10*(q*r) + 90*(q*s) + 162*(q*t) + 200*(q*u) + 322*(q*v) + 494*(q*w) + 40*(r*s) + 91*(r*t) + 120*(r*u) + 216*(r*v) + 357*(r*w) + 9*(s*t) + 20*(s*u) + 64*(s*v) + 143*(s*w) + 2*(t*u) + 25*(t*v) + 80*(t*w) + 12*(u*v) + 54*(u*w) + 15*(v*w) := by positivity
    have N : 60 * (n2 + n3 + n4 + n5) = 30 * (2 * p + q + r + a) + 20 * (q + 2 * b + s + t)
      + 15 * (r + s + 2 * u + v) + 12 * (a + t + v + 2 * w) := by linarith
    have M : 4 * n2 + 9 * n3 + 16 * n4 + 25 * n5 = 4 * p + 5 * q + 6 * r + 7 * a + 6 * b + 7 * s
      + 8 * t + 8 * u + 9 * v + 10 * w := by linarith
    have H : (60 * (n2 + n3 + n4 + n5)) *
      (4 * p + 6 * q + 8 * r + 10 * a + 9 * b + 12 * s + 15 * t + 16 * u + 20 * v + 25 * w)
      - 60 * ((p + q + r + a + b + s + t + u + v + w) * (4 * n2 + 9 * n3 + 16 * n4 + 25 * n5)) < 0 := by
      rw [mul_assoc]; exact sub_neg.2 (mul_lt_mul_of_pos_left hcon (by norm_num))
    rw [N, M] at H
    have I : (30 * (2 * p + q + r + a) + 20 * (q + 2 * b + s + t)
      + 15 * (r + s + 2 * u + v) + 12 * (a + t + v + 2 * w)) *
      (4 * p + 6 * q + 8 * r + 10 * a + 9 * b + 12 * s + 15 * t + 16 * u + 20 * v + 25 * w)
      - 60 * ((p + q + r + a + b + s + t + u + v + w) * (4 * p + 5 * q + 6 * r + 7 * a + 6 * b + 7 * s
      + 8 * t + 8 * u + 9 * v + 10 * w)) =
      ((108 * p + 32 * q + 6 * r + 14 * s + 50 * t + 72 * u + 150 * v + 270 * w) * a
      + (100 * p + 30 * q + 5 * r + 15 * s + 48 * t + 70 * u + 143 * v + 256 * w) * b)
      - 2 * (a * b) + (20*(p*q) + 60*(p*r) + 200*(p*s) + 308*(p*t) + 360*(p*u) + 528*(p*v) + 756*(p*w) + 10*(q*r) + 90*(q*s) + 162*(q*t) + 200*(q*u) + 322*(q*v) + 494*(q*w) + 40*(r*s) + 91*(r*t) + 120*(r*u) + 216*(r*v) + 357*(r*w) + 9*(s*t) + 20*(s*u) + 64*(s*v) + 143*(s*w) + 2*(t*u) + 25*(t*v) + 80*(t*w) + 12*(u*v) + 54*(u*w) + 15*(v*w)) := by ring
    rw [I] at H
    linarith only [H, hrem]
  obtain ⟨P, hP⟩ : ∃ P, P = 108 * p + 32 * q + 6 * r + 14 * s + 50 * t + 72 * u + 150 * v + 270 * w :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 100 * p + 30 * q + 5 * r + 15 * s + 48 * t + 70 * u + 143 * v + 256 * w :=
    ⟨_, rfl⟩
  rw [← hP, ← hR] at key
  have hP0 : 0 ≤ P := by omega
  have hR0 : 0 ≤ R := by omega
  have hab : 0 < a * b := by
    nlinarith [mul_nonneg hP0 ha, mul_nonneg hR0 hb]
  have ha' : 0 < a := lt_of_le_of_ne ha (by rintro rfl; simp at hab)
  have hb' : 0 < b := lt_of_le_of_ne hb (by rintro rfl; simp at hab)
  have L1 := l1 ha' hb'
  have L2 := l2 ha' hb'
  have hW1 : 21 * a + 20 * b ≤ 1350 := by omega
  have trich : (38 ≤ P ∧ 35 ≤ R) ∨ (q = 1 ∧ p = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0) ∨
      (q = 0 ∧ r = 3 ∧ s = 1 ∧ p = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0) := by omega
  rcases trich with ⟨h1, h2'⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have k : 2 * (a * b) > 38 * a + 35 * b := by
      nlinarith [mul_le_mul_of_nonneg_right h1 ha, mul_le_mul_of_nonneg_right h2' hb]
    nlinarith [sq_nonneg (21 * a - 20 * b)]
  · have hP' : P = 32 := by omega
    have hR' : R = 30 := by omega
    subst hP' hR'
    have : n5 ≤ 12 := by omega
    have : 0 ≤ n5 := by omega
    have e : a = 5 * n5 := by omega
    subst e
    interval_cases n5 <;> omega
  · have hP' : P = 32 := by omega
    have hR' : R = 30 := by omega
    subst hP' hR'
    have : a ≤ 64 := by omega
    interval_cases a <;> omega

end Swarm
