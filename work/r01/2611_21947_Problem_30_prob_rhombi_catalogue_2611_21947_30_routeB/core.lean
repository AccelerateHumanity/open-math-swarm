import Mathlib

namespace Swarm

/-- Planar equality configuration (auxiliary). -/
structure PC (α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K : ℝ) : Prop where
  ha1 : a1 * α1 = |a1| * MA
  ha2 : a2 * α2 = |a2| * MA
  hb1 : b1 * γ1 = |b1| * MB
  hb2 : b2 * γ2 = |b2| * MB
  ho1 : o1 * (α1 + γ1) = -(|o1| * K)
  ho2 : o2 * (α2 + γ2) = -(|o2| * K)
  la1 : |α1| ≤ MA
  la2 : |α2| ≤ MA
  lg1 : |γ1| ≤ MB
  lg2 : |γ2| ≤ MB
  lx1 : |α1 + γ1| ≤ K
  lx2 : |α2 + γ2| ≤ K
  na : |a1| + |a2| = 1
  nb : |b1| + |b2| = 1
  hK : K * (1 - (|o1| + |o2|)) = 1
  hM : MA + MB = 3 - K
  e1 : a1 * γ1 + a2 * γ2 = MB - 1
  e2 : b1 * α1 + b2 * α2 = MA - 1
  e3 : o1 * α1 + o2 * α2 = MA - 1
  e4 : o1 * γ1 + o2 * γ2 = MB - 1
  orth : (α1 + γ1) * (α2 + γ2) + γ1 * γ2 = 0

variable {α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K : ℝ}

lemma PC.swap (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K) :
    PC α2 α1 γ2 γ1 a2 a1 b2 b1 o2 o1 MA MB K := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21⟩ := h
  exact ⟨h2,h1,h4,h3,h6,h5,h8,h7,h10,h9,h12,h11,by linarith,by linarith,
    by rw [add_comm |o2|]; exact h15,h16,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma PC.flip (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K) :
    PC (-α1) α2 (-γ1) γ2 (-a1) a2 (-b1) b2 (-o1) o2 MA MB K := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21⟩ := h
  refine ⟨?_,h2,?_,h4,?_,h6,?_,h8,?_,h10,?_,h12,?_,?_,?_,h16,?_,?_,?_,?_,?_⟩ <;>
    (try rw [show -α1 + -γ1 = -(α1 + γ1) by ring]) <;> (try simp only [abs_neg]) <;>
    first | assumption | linarith

/-- if `u * v = |u| * M` and `u ≠ 0` then `v = ± M` according to the sign of `u` -/
lemma sgn {u v M : ℝ} (h : u * v = |u| * M) : u = 0 ∨ (0 < u ∧ v = M) ∨ (u < 0 ∧ v = -M) := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · right; right; refine ⟨hu, ?_⟩
    rw [abs_of_neg hu] at h
    have : u * (v + M) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> linarith
  · left; exact hu
  · right; left; refine ⟨hu, ?_⟩
    rw [abs_of_pos hu] at h
    have : u * (v - M) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> linarith

/-- `MA ≥ 1/2`, `MB ≥ 1/2` -/
lemma PC.half (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K) : 1 / 2 ≤ MA ∧ 1 / 2 ≤ MB := by
  have key : ∀ {u1 u2 v1 v2 M : ℝ}, |u1| + |u2| = 1 → |v1| ≤ M → |v2| ≤ M →
      -M ≤ u1 * v1 + u2 * v2 := by
    intro u1 u2 v1 v2 M hu h1 h2
    have e1 : -(|u1| * M) ≤ u1 * v1 := by
      have := neg_abs_le (u1 * v1); rw [abs_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg u1)]
    have e2 : -(|u2| * M) ≤ u2 * v2 := by
      have := neg_abs_le (u2 * v2); rw [abs_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg u2)]
    nlinarith
  have h1 := key h.nb h.la1 h.la2
  have h2 := key h.na h.lg1 h.lg2
  have := h.e1; have := h.e2
  constructor <;> linarith

lemma PC.caseI (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 0 0 MA MB K) : False := by
  have hK := h.hK; have e3 := h.e3; have e4 := h.e4
  simp only [abs_zero] at hK
  have hK1 : K = 1 := by linarith
  have hA : MA = 1 := by linarith
  have hB : MB = 1 := by linarith
  subst hK1 hA hB
  have na := h.na; have nb := h.nb; have e1 := h.e1; have e2 := h.e2; have orth := h.orth
  have l1 := abs_le.1 h.lx1; have l2 := abs_le.1 h.lx2
  rcases sgn h.ha1 with p1 | ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
  rcases sgn h.ha2 with p2 | ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
  rcases sgn h.hb1 with p3 | ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
  rcases sgn h.hb2 with p4 | ⟨p4, q4⟩ | ⟨p4, q4⟩ <;>
  (first | rw [p1, abs_zero] at na | rw [abs_of_pos p1] at na | rw [abs_of_neg p1] at na) <;>
  (first | rw [p2, abs_zero] at na | rw [abs_of_pos p2] at na | rw [abs_of_neg p2] at na) <;>
  (first | rw [p3, abs_zero] at nb | rw [abs_of_pos p3] at nb | rw [abs_of_neg p3] at nb) <;>
  (first | rw [p4, abs_zero] at nb | rw [abs_of_pos p4] at nb | rw [abs_of_neg p4] at nb) <;>
  simp_all <;> nlinarith

/-- with `o1 > 0` both `a1, b1 ≤ 0` -/
lemma PC.neg1 (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K) (ho : 0 < o1) :
    1 < K ∧ α1 + γ1 = -K ∧ a1 ≤ 0 ∧ b1 ≤ 0 := by
  obtain ⟨hA, hB⟩ := h.half
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) h.lx1
  have hK := h.hK
  rw [abs_of_pos ho] at hK
  have hKp : 0 < K := by
    rcases hK0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hK; norm_num at hK
  have hK1 : 1 < K := by nlinarith [mul_pos hKp ho, mul_nonneg hK0 (abs_nonneg o2)]
  have hx : α1 + γ1 = -K := by
    have := h.ho1
    rw [abs_of_pos ho] at this
    have : o1 * (α1 + γ1 + K) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> linarith
  have l1 := abs_le.1 h.la1; have l2 := abs_le.1 h.lg1; have hM := h.hM
  refine ⟨hK1, hx, ?_, ?_⟩
  · rcases sgn h.ha1 with p | ⟨p, q⟩ | ⟨p, q⟩
    · linarith
    · exfalso; linarith
    · linarith
  · rcases sgn h.hb1 with p | ⟨p, q⟩ | ⟨p, q⟩
    · linarith
    · exfalso; linarith
    · linarith

lemma PC.caseIIa (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K) (h1 : 0 < o1) (h2 : 0 < o2) :
    False := by
  obtain ⟨hK, x1, ha1, -⟩ := h.neg1 h1
  obtain ⟨-, x2, ha2, -⟩ := h.swap.neg1 h2
  have na := h.na
  rw [abs_of_nonpos ha1, abs_of_nonpos ha2] at na
  have e1 := h.e1; have k1 := h.ha1; have k2 := h.ha2
  rw [abs_of_nonpos ha1] at k1; rw [abs_of_nonpos ha2] at k2
  have : a1 * (α1 + γ1) + a2 * (α2 + γ2) = MA + MB - 1 := by
    have : a1 * α1 + a2 * α2 = MA := by rw [k1, k2]; linear_combination MA * na
    linarith
  rw [x1, x2] at this
  have := h.hM
  nlinarith

lemma PC.caseIIb (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 o1 0 MA MB K) (h1 : 0 < o1) : False := by
  obtain ⟨hK, x1, ha1, hb1⟩ := h.neg1 h1
  obtain ⟨hA, hB⟩ := h.half
  have hKe := h.hK; have hM := h.hM
  rw [abs_of_pos h1, abs_zero, add_zero] at hKe
  have o1lt : o1 < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have na := h.na; have nb := h.nb
  have e1 := h.e1; have e2 := h.e2; have e3 := h.e3; have e4 := h.e4; have orth := h.orth
  rw [zero_mul, add_zero] at e3 e4
  -- |a2| = 1 with a1 = 0
  have A0 : a1 = 0 → MB = 1/2 ∨ b2 = 0 := by
    intro h0
    rcases sgn h.hb2 with p | ⟨p, q⟩ | ⟨p, q⟩
    · right; exact p
    all_goals
      left
      rw [h0, abs_zero, zero_add] at na
      rw [h0, zero_mul, zero_add, q] at e1
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.1 na with r | r <;> rw [r] at e1 <;> linarith
  have B0 : b1 = 0 → MA = 1/2 ∨ a2 = 0 := by
    intro h0
    rcases sgn h.ha2 with p | ⟨p, q⟩ | ⟨p, q⟩
    · right; exact p
    all_goals
      left
      rw [h0, abs_zero, zero_add] at nb
      rw [h0, zero_mul, zero_add, q] at e2
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.1 nb with r | r <;> rw [r] at e2 <;> linarith
  rcases sgn h.ha1 with p1 | ⟨p1, q1⟩ | ⟨p1, q1⟩
  · -- a1 = 0
    have a2ne : a2 ≠ 0 := by rintro r; rw [p1, r] at na; norm_num at na
    rcases sgn h.hb1 with p3 | ⟨p3, q3⟩ | ⟨p3, q3⟩
    · have b2ne : b2 ≠ 0 := by rintro r; rw [p3, r] at nb; norm_num at nb
      have hB' := (A0 p1).resolve_right b2ne
      have hA' := (B0 p3).resolve_right a2ne
      have hK2 : K = 2 := by linarith
      have := abs_le.1 h.la1
      rw [hK2] at hKe
      have : o1 = 1/2 := by linarith
      rw [this, hA'] at e3
      linarith
    · linarith
    · rw [q3] at e4
      rcases A0 p1 with r | r
      · rw [r] at e4; linarith
      · rw [r, abs_zero, abs_of_neg p3] at nb
        have hb : b1 = -1 := by linarith
        rw [hb, r] at e2
        have : α1 * (1 + o1) = 0 := by linarith
        have hα : α1 = 0 := by
          rcases mul_eq_zero.1 this with t | t
          · exact t
          · linarith
        rw [hα] at e3
        have hMA : MA = 1 := by linarith
        have hKK : K = 2 - MB := by linarith
        rw [hKK] at hKe
        nlinarith [mul_pos h1 h1]
  · linarith
  · rcases sgn h.hb1 with p3 | ⟨p3, q3⟩ | ⟨p3, q3⟩
    · rw [q1] at e3
      rcases B0 p3 with r | r
      · rw [r] at e3; linarith
      · rw [r, abs_zero, abs_of_neg p1] at na
        have hb : a1 = -1 := by linarith
        rw [hb, r] at e1
        have : γ1 * (1 + o1) = 0 := by linarith
        have hα : γ1 = 0 := by
          rcases mul_eq_zero.1 this with t | t
          · exact t
          · linarith
        rw [hα] at e4
        have hMA : MB = 1 := by linarith
        have hKK : K = 2 - MA := by linarith
        rw [hKK] at hKe
        nlinarith [mul_pos h1 h1]
    · linarith
    · rw [q1] at e3; rw [q3] at e4
      have hAB : MA = MB := by
        have : (MA - MB) * (1 + o1) = 0 := by linarith
        rcases mul_eq_zero.1 this with t | t <;> linarith
      have hKK : K = 3 - 2 * MA := by linarith
      have ho : o1 = 1/3 := by
        have t1 : MA * (1 + o1) = 1 := by linarith
        rw [hKK] at hKe
        have : o1 * (3 * o1 - 1) = 0 := by linear_combination (-(1 + o1)) * hKe - 2 * (1 - o1) * t1
        rcases mul_eq_zero.1 this with t | t <;> linarith
      rw [ho] at e3
      have hMA : MA = 3/4 := by linarith
      have hMB : MB = 3/4 := by linarith
      rw [q1, q3, hMA, hMB] at orth
      have a2ne : a2 ≠ 0 := by
        rintro r
        rw [r, abs_zero, abs_of_neg p1] at na
        have hb : a1 = -1 := by linarith
        rw [hb, r, q3, hMB] at e1; norm_num at e1
      have b2ne : b2 ≠ 0 := by
        rintro r
        rw [r, abs_zero, abs_of_neg p3] at nb
        have hb : b1 = -1 := by linarith
        rw [hb, r, q1, hMA] at e2; norm_num at e2
      rcases sgn h.ha2 with p | ⟨p, q⟩ | ⟨p, q⟩
      · exact a2ne p
      all_goals
        rcases sgn h.hb2 with p' | ⟨p', q'⟩ | ⟨p', q'⟩
        · exact b2ne p'
        all_goals rw [q, q', hMA, hMB] at orth; norm_num at orth

lemma PC.pos1 (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K) (h1 : 0 < o1) : False := by
  rcases lt_trichotomy o2 0 with h2 | h2 | h2
  · exact h.swap.flip.swap.caseIIa h1 (by linarith)
  · subst h2; exact h.caseIIb h1
  · exact h.caseIIa h1 h2

lemma PC.false (h : PC α1 α2 γ1 γ2 a1 a2 b1 b2 o1 o2 MA MB K) : False := by
  rcases lt_trichotomy o1 0 with h1 | h1 | h1
  · exact h.flip.pos1 (by linarith)
  · rcases lt_trichotomy o2 0 with h2 | h2 | h2
    · exact h.swap.flip.pos1 (by linarith)
    · subst h1 h2; exact h.caseI
    · exact h.swap.pos1 h2
  · exact h.pos1 h1

end Swarm
