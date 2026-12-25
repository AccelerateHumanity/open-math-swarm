import Mathlib

namespace Swarm

open scoped RealInnerProductSpace

/-- The polar body `{z | ⟪z, y⟫ ≤ 1 for all y ∈ P}` of a set `P` in Euclidean `n`-space. -/
def polarBody {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ y ∈ P, ⟪z, y⟫ ≤ 1}

/-- `P` is a rectangular parallelotope with center at `0`: for some orthonormal basis `b` and
half-lengths `a i > 0` it is `{y | |⟪b i, y⟫| ≤ a i for all i}`. -/
def IsCenteredRectParallelotope {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ),
    (∀ i, 0 < a i) ∧ P = {y | ∀ i, |⟪b i, y⟫| ≤ a i}

/-- The class `R^n` of `n`-dimensional rectangular orthoplexes: the polars of rectangular
parallelotopes with center at `0`, and translates of such polars. -/
def IsRectOrthoplex {n : ℕ} (R : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)),
    IsCenteredRectParallelotope P ∧ R = (fun x => p + x) '' polarBody P

/-- The class `C^n` of convex bodies: compact convex sets with nonempty interior. -/
def IsConvexBody {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ C ∧ IsCompact C ∧ (interior C).Nonempty

/-- `d^class_BM(C, D)`: the infimum of all `lam > 0` for which there are a body `D` of the class
and a homothety `h x = lam • x + t` of ratio `lam` with `D ⊆ C ⊆ h(D)`. The infimum is taken in
`[0, ∞]`, so it is `∞` if there is no such `lam`. -/
noncomputable def dClass {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (Dcl : Set (EuclideanSpace ℝ (Fin n)) → Prop) : ENNReal :=
  sInf {d | ∃ (lam : ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) (t : EuclideanSpace ℝ (Fin n)),
    0 < lam ∧ Dcl D ∧ D ⊆ C ∧ C ⊆ (fun x => lam • x + t) '' D ∧ d = ENNReal.ofReal lam}

/-- Problem 30 of "Banach-Mazur distance and related methods of comparing convex bodies"
(arXiv:2611.21947), read as the affirmative answer to its question: for every dimension `n ≥ 1`
and every convex body `C` in Euclidean `n`-space, `d^class_BM(C, R^n) ≤ n`, where `R^n` is the
class of rectangular orthoplexes. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody C →
    dClass C IsRectOrthoplex ≤ (n : ENNReal)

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
    have e3 : (|u1| + |u2|) * M = M := by rw [hu, one_mul]
    rw [add_mul] at e3
    linarith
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
  simp_all <;> grind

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

/-- The planar part: equality forces a configuration `PC`, which does not exist. -/
lemma core2 {x1 y1 x2 y2 mA mB mK O1 O2 A1 A2 B1 B2 : ℝ}
    (hm : mA + mB + mK = 1)
    (hy1 : |y1| ≤ mB) (hy2 : |y2| ≤ mB) (hxy1 : |x1 - y1| ≤ mA) (hxy2 : |x2 - y2| ≤ mA)
    (hx1 : |x1| ≤ mK) (hx2 : |x2| ≤ mK) (nA : |A1| + |A2| ≤ 1) (nB : |B1| + |B2| ≤ 1)
    (hKs : 1 ≤ 3 * mK * (1 - (|O1| + |O2|)))
    (ax : 3 * ((A1 - O1) * x1 + (A2 - O2) * x2) = 1)
    (ay : 3 * ((A1 - O1) * y1 + (A2 - O2) * y2) = 0)
    (bx : 3 * ((B1 - O1) * x1 + (B2 - O2) * x2) = 1)
    (bY : 3 * ((B1 - O1) * y1 + (B2 - O2) * y2) = 1)
    (orth : x1 * x2 + y1 * y2 = 0) : False := by
  have bd : ∀ {u v M : ℝ}, |v| ≤ M → u * v ≤ |u| * M := by
    intro u v M h
    calc u * v ≤ |u * v| := le_abs_self _
      _ = |u| * |v| := abs_mul _ _
      _ ≤ |u| * M := mul_le_mul_of_nonneg_left h (abs_nonneg u)
  have la1 : |3 * (x1 - y1)| ≤ 3 * mA := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
  have la2 : |3 * (x2 - y2)| ≤ 3 * mA := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
  have lg1 : |3 * y1| ≤ 3 * mB := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
  have lg2 : |3 * y2| ≤ 3 * mB := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
  have lx1 : |3 * (x1 - y1) + 3 * y1| ≤ 3 * mK := by
    rw [show ∀ u v : ℝ, 3 * (u - v) + 3 * v = 3 * u by intros; ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
  have lx2 : |3 * (x2 - y2) + 3 * y2| ≤ 3 * mK := by
    rw [show ∀ u v : ℝ, 3 * (u - v) + 3 * v = 3 * u by intros; ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
  have p1 := bd (u := A1) la1
  have p2 := bd (u := A2) la2
  have p3 := bd (u := B1) lg1
  have p4 := bd (u := B2) lg2
  have p5 := bd (u := -O1) lx1
  have p6 := bd (u := -O2) lx2
  rw [abs_neg] at p5 p6
  have mA0 : 0 ≤ mA := le_trans (abs_nonneg _) hxy1
  have mB0 : 0 ≤ mB := le_trans (abs_nonneg _) hy1
  have q1 : (|A1| + |A2|) * (3 * mA) ≤ 3 * mA := by nlinarith
  have q2 : (|B1| + |B2|) * (3 * mB) ≤ 3 * mB := by nlinarith
  have tot : A1 * (3 * (x1 - y1)) + A2 * (3 * (x2 - y2)) + (B1 * (3 * y1) + B2 * (3 * y2))
      + (-O1 * (3 * (x1 - y1) + 3 * y1) + -O2 * (3 * (x2 - y2) + 3 * y2)) = 2 := by
    linear_combination ax - ay + bY
  have hKe : 3 * mK * (1 - (|O1| + |O2|)) = 1 := by linarith
  have mApos : 0 < mA := by
    rcases mA0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hxy1 hxy2
      have e1 := abs_nonpos_iff.1 hxy1
      have e2 := abs_nonpos_iff.1 hxy2
      have : 3 * ((A1 - O1) * (x1 - y1) + (A2 - O2) * (x2 - y2)) = 1 := by linarith
      rw [e1, e2] at this; norm_num at this
  have mBpos : 0 < mB := by
    rcases mB0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hy1 hy2
      have e1 := abs_nonpos_iff.1 hy1
      have e2 := abs_nonpos_iff.1 hy2
      rw [e1, e2] at bY; norm_num at bY
  have na : |A1| + |A2| = 1 := by
    have : (|A1| + |A2|) * (3 * mA) = 1 * (3 * mA) := by linarith
    exact mul_right_cancel₀ (by positivity) this
  have nb : |B1| + |B2| = 1 := by
    have : (|B1| + |B2|) * (3 * mB) = 1 * (3 * mB) := by linarith
    exact mul_right_cancel₀ (by positivity) this
  have pc : PC (3 * (x1 - y1)) (3 * (x2 - y2)) (3 * y1) (3 * y2) A1 A2 B1 B2 O1 O2
      (3 * mA) (3 * mB) (3 * mK) := by
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      la1, la2, lg1, lg2, lx1, lx2, na, nb, hKe, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linear_combination 9 * orth⟩
  exact pc.false

/-- The limit configuration with one vertical axis is impossible. -/
lemma core3 {l x1 y1 z1 x2 y2 z2 t mA mB mZ mO o1 o2 o3 w1 w2 w3 a1 a2 a3 b1 b2 b3 : ℝ}
    (hl0 : 0 ≤ l) (hl : l ≤ 3) (hm : mA + mB + mZ + mO = 1)
    (hy1 : |y1| ≤ mB) (hy2 : |y2| ≤ mB) (hxy1 : |x1 - y1| ≤ mA) (hxy2 : |x2 - y2| ≤ mA)
    (hz1 : |z1| ≤ mZ) (hz2 : |z2| ≤ mZ) (hxz1 : |x1 + z1| ≤ mO) (hxz2 : |x2 + z2| ≤ mO)
    (ht1 : |t| ≤ mZ) (ht2 : |t| ≤ mO)
    (ho : |o1| + |o2| + |o3| ≤ 1) (hw : |w1| + |w2| + |w3| ≤ 1)
    (ha : |a1| + |a2| + |a3| ≤ 1) (hb : |b1| + |b2| + |b3| ≤ 1)
    (wx : l * ((w1 - o1) * x1 + (w2 - o2) * x2) = 0)
    (wy : l * ((w1 - o1) * y1 + (w2 - o2) * y2) = 0)
    (wz : l * ((w1 - o1) * z1 + (w2 - o2) * z2 + (w3 - o3) * t) = 1)
    (ax : l * ((a1 - o1) * x1 + (a2 - o2) * x2) = 1)
    (ay : l * ((a1 - o1) * y1 + (a2 - o2) * y2) = 0)
    (bx : l * ((b1 - o1) * x1 + (b2 - o2) * x2) = 1)
    (bY : l * ((b1 - o1) * y1 + (b2 - o2) * y2) = 1)
    (orth : x1 * x2 + y1 * y2 = 0) : False := by
  obtain ⟨r, hr⟩ : ∃ r, r = l / 3 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  have hlr : l = 3 * r := by rw [hr]; ring
  subst hlr
  have scale : ∀ {u1 u2 u3 : ℝ}, |u1| + |u2| + |u3| ≤ 1 → |r*u1| + |r*u2| + |r*u3| ≤ 1 := by
    intro u1 u2 u3 h
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0]
    nlinarith [abs_nonneg u1, abs_nonneg u2, abs_nonneg u3]
  replace ho := scale ho
  replace hw := scale hw
  replace ha := scale ha
  replace hb := scale hb
  obtain ⟨O1, hO1⟩ : ∃ u, u = r * o1 := ⟨_, rfl⟩
  obtain ⟨O2, hO2⟩ : ∃ u, u = r * o2 := ⟨_, rfl⟩
  obtain ⟨O3, hO3⟩ : ∃ u, u = r * o3 := ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ u, u = r * w1 := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ u, u = r * w2 := ⟨_, rfl⟩
  obtain ⟨W3, hW3⟩ : ∃ u, u = r * w3 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ u, u = r * a1 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ u, u = r * a2 := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ u, u = r * b1 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ u, u = r * b2 := ⟨_, rfl⟩
  rw [← hO1, ← hO2, ← hO3] at ho
  rw [← hW1, ← hW2, ← hW3] at hw
  rw [← hA1, ← hA2] at ha
  rw [← hB1, ← hB2] at hb
  replace wx : 3 * ((W1 - O1) * x1 + (W2 - O2) * x2) = 0 := by
    rw [hW1, hW2, hO1, hO2]; linear_combination wx
  replace wy : 3 * ((W1 - O1) * y1 + (W2 - O2) * y2) = 0 := by
    rw [hW1, hW2, hO1, hO2]; linear_combination wy
  replace wz : 3 * ((W1 - O1) * z1 + (W2 - O2) * z2 + (W3 - O3) * t) = 1 := by
    rw [hW1, hW2, hW3, hO1, hO2, hO3]; linear_combination wz
  replace ax : 3 * ((A1 - O1) * x1 + (A2 - O2) * x2) = 1 := by
    rw [hA1, hA2, hO1, hO2]; linear_combination ax
  replace ay : 3 * ((A1 - O1) * y1 + (A2 - O2) * y2) = 0 := by
    rw [hA1, hA2, hO1, hO2]; linear_combination ay
  replace bx : 3 * ((B1 - O1) * x1 + (B2 - O2) * x2) = 1 := by
    rw [hB1, hB2, hO1, hO2]; linear_combination bx
  replace bY : 3 * ((B1 - O1) * y1 + (B2 - O2) * y2) = 1 := by
    rw [hB1, hB2, hO1, hO2]; linear_combination bY
  clear hO1 hO2 hO3 hW1 hW2 hW3 hA1 hA2 hB1 hB2 hl hl0 hr
  -- the planar determinant does not vanish
  have hdet : 9 * ((A1 - O1) * (B2 - O2) - (A2 - O2) * (B1 - O1)) * (x1 * y2 - x2 * y1) = 1 := by
    have : 9 * ((A1 - O1) * (B2 - O2) - (A2 - O2) * (B1 - O1)) * (x1 * y2 - x2 * y1)
      = (3 * ((A1 - O1) * x1 + (A2 - O2) * x2)) * (3 * ((B1 - O1) * y1 + (B2 - O2) * y2))
        - (3 * ((A1 - O1) * y1 + (A2 - O2) * y2)) * (3 * ((B1 - O1) * x1 + (B2 - O2) * x2)) := by
      ring
    rw [this, ax, ay, bx, bY]; norm_num
  have hd : x1 * y2 - x2 * y1 ≠ 0 := by
    intro h; rw [h] at hdet; norm_num at hdet
  have hW1 : W1 - O1 = 0 := by
    have : (W1 - O1) * (x1 * y2 - x2 * y1) = 0 := by
      linear_combination (y2 / 3) * wx - (x2 / 3) * wy
    exact (mul_eq_zero.1 this).resolve_right hd
  have hW2 : W2 - O2 = 0 := by
    have : (W2 - O2) * (x1 * y2 - x2 * y1) = 0 := by
      linear_combination (x1 / 3) * wy - (y1 / 3) * wx
    exact (mul_eq_zero.1 this).resolve_right hd
  rw [hW1, hW2] at wz
  have eW1 : W1 = O1 := by linarith
  have eW2 : W2 = O2 := by linarith
  rw [eW1, eW2] at hw
  have hs0 := abs_nonneg O1
  have hs0' := abs_nonneg O2
  -- fiber estimate
  have hKs : 1 ≤ 3 * (mZ + mO) * (1 - (|O1| + |O2|)) := by
    have h1 : (W3 - O3) * t ≤ |W3 - O3| * |t| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |W3 - O3| ≤ 2 * (1 - (|O1| + |O2|)) := by
      have := abs_sub W3 O3; linarith
    have h3 : |W3 - O3| * |t| ≤ 2 * (1 - (|O1| + |O2|)) * |t| :=
      mul_le_mul_of_nonneg_right h2 (abs_nonneg t)
    have h4 : 0 ≤ 1 - (|O1| + |O2|) := by have := abs_nonneg W3; linarith
    have h5 : (1 - (|O1| + |O2|)) * (2 * |t|) ≤ (1 - (|O1| + |O2|)) * (mZ + mO) :=
      mul_le_mul_of_nonneg_left (by linarith) h4
    linarith
  have nA : |A1| + |A2| ≤ 1 := by have := abs_nonneg (r * a3); linarith
  have nB : |B1| + |B2| ≤ 1 := by have := abs_nonneg (r * b3); linarith
  exact core2 (mK := mZ + mO) (by linarith) hy1 hy2 hxy1 hxy2 (by rw [abs_le] at *; constructor <;> linarith)
    (by rw [abs_le] at *; constructor <;> linarith) nA nB hKs ax ay bx bY orth

/-- Rescaled vertices of the flat tetrahedron. -/
def V : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0]]

/-- Rescaled configurations: `e` is the flatness, `l` the ratio, `β i` the half-axes, `c k i` the
coordinates of the vertices in the outer orthoplex, `p` the center of the inner one. -/
structure Cfg (e l : ℝ) (β : Fin 3 → Fin 3 → ℝ) (c : Fin 4 → Fin 3 → ℝ) (p : Fin 3 → ℝ) :
    Prop where
  e0 : 0 ≤ e
  e1 : e ≤ 1
  l0 : 0 ≤ l
  l3 : l ≤ 3 + e
  hy : ∀ i, |β i 1| ≤ p 1
  hxy : ∀ i, |β i 0 - β i 1| ≤ p 0 - p 1
  hz : ∀ i, |β i 2| ≤ p 2
  hxz : ∀ i, |β i 0 + β i 2| ≤ 1 - p 0 - p 2
  hc : ∀ k, |c k 0| + |c k 1| + |c k 2| ≤ 1
  hV : ∀ k j, l * ((c k 0 - c 0 0) * β 0 j + (c k 1 - c 0 1) * β 1 j + (c k 2 - c 0 2) * β 2 j)
    = V k j
  orth : ∀ i k, i ≠ k → β i 0 * β k 0 + β i 1 * β k 1 + e ^ 2 * (β i 2 * β k 2) = 0

lemma cfg_zero {l : ℝ} {β : Fin 3 → Fin 3 → ℝ} {c : Fin 4 → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    (h : Cfg 0 l β c p) : False := by
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      (∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f i + f j + f k) → β k 0 = 0 → β k 1 = 0 → False := by
    intro i j k hij hjk hik hs h0 h1
    have hc : ∀ m, |c m i| + |c m j| + |c m k| ≤ 1 := by
      intro m; have := hs (fun x => |c m x|); have := h.hc m; simp only at *; linarith
    have hV : ∀ m q, l * ((c m i - c 0 i) * β i q + (c m j - c 0 j) * β j q
        + (c m k - c 0 k) * β k q) = V m q := by
      intro m q; rw [← h.hV m q]
      have := hs (fun x => (c m x - c 0 x) * β x q); simp only at this; rw [this]
    have wx := hV 1 0
    have wy := hV 1 1
    have wz := hV 1 2
    have ax := hV 2 0
    have ay := hV 2 1
    have bx := hV 3 0
    have bY := hV 3 1
    rw [h0] at wx ax bx
    rw [h1] at wy ay bY
    have vwx : V 1 0 = 0 := by simp [V]
    have vwy : V 1 1 = 0 := by simp [V]
    have vwz : V 1 2 = 1 := by simp [V]
    have vax : V 2 0 = 1 := by simp [V]
    have vay : V 2 1 = 0 := by simp [V]
    have vbx : V 3 0 = 1 := by simp [V]
    have vbY : V 3 1 = 1 := by simp [V]
    have ho := h.orth i j hij
    have t1 := h.hz k
    have t2 := h.hxz k
    rw [h0, zero_add] at t2
    have hl := h.l3
    refine core3 (l := l) (x1 := β i 0) (y1 := β i 1) (z1 := β i 2) (x2 := β j 0) (y2 := β j 1)
      (z2 := β j 2) (t := β k 2) (mA := p 0 - p 1) (mB := p 1) (mZ := p 2) (mO := 1 - p 0 - p 2)
      (o1 := c 0 i) (o2 := c 0 j) (o3 := c 0 k) (w1 := c 1 i) (w2 := c 1 j) (w3 := c 1 k)
      (a1 := c 2 i) (a2 := c 2 j) (a3 := c 2 k) (b1 := c 3 i) (b2 := c 3 j) (b3 := c 3 k)
      h.l0 (by linarith) (by ring) (h.hy i) (h.hy j) (h.hxy i) (h.hxy j) (h.hz i) (h.hz j)
      (h.hxz i) (h.hxz j) t1 t2 (hc 0) (hc 1) (hc 2) (hc 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · linear_combination wx + vwx
    · linear_combination wy + vwy
    · linear_combination wz + vwz
    · linear_combination ax + vax
    · linear_combination ay + vay
    · linear_combination bx + vbx
    · linear_combination bY + vbY
    · linarith
  -- three pairwise orthogonal vectors in the plane: one of them is zero
  have z2 : ∀ {u v : ℝ}, u * u + v * v = 0 → u = 0 ∧ v = 0 := by
    intro u v h; constructor <;> nlinarith [mul_self_nonneg u, mul_self_nonneg v]
  have o01 := h.orth 0 1 (by decide)
  have o02 := h.orth 0 2 (by decide)
  have o12 := h.orth 1 2 (by decide)
  have hd : (β 0 0 * β 1 1 - β 0 1 * β 1 0) = 0 ∨ (β 2 0 = 0 ∧ β 2 1 = 0) := by
    by_cases hd : (β 0 0 * β 1 1 - β 0 1 * β 1 0) = 0
    · left; exact hd
    · right
      constructor
      · have : (β 0 0 * β 1 1 - β 0 1 * β 1 0) * β 2 0 = 0 := by
          linear_combination β 1 1 * o02 - β 0 1 * o12
        exact (mul_eq_zero.1 this).resolve_left hd
      · have : (β 0 0 * β 1 1 - β 0 1 * β 1 0) * β 2 1 = 0 := by
          linear_combination β 0 0 * o12 - β 1 0 * o02
        exact (mul_eq_zero.1 this).resolve_left hd
  rcases hd with hd | ⟨r1, r2⟩
  · have prod : (β 0 0 * β 0 0 + β 0 1 * β 0 1) * (β 1 0 * β 1 0 + β 1 1 * β 1 1) = 0 := by
      linear_combination (β 0 0 * β 1 0 + β 0 1 * β 1 1) * o01
        + (β 0 0 * β 1 1 - β 0 1 * β 1 0) * hd
    rcases mul_eq_zero.1 prod with r | r
    · obtain ⟨r1, r2⟩ := z2 r
      exact key 1 2 0 (by decide) (by decide) (by decide) (fun f => by ring) r1 r2
    · obtain ⟨r1, r2⟩ := z2 r
      exact key 0 2 1 (by decide) (by decide) (by decide) (fun f => by ring) r1 r2
  · exact key 0 1 2 (by decide) (by decide) (by decide) (fun f => by ring) r1 r2

/-- The parameter space of configurations. -/
abbrev X := ℝ × ℝ × (Fin 3 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- The set of all configurations. -/
def S : Set X := {q | Cfg q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2}

lemma S_eq : S = {q : X | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 3 + q.1 ∧
    (∀ i, |q.2.2.1 i 1| ≤ q.2.2.2.2 1) ∧
    (∀ i, |q.2.2.1 i 0 - q.2.2.1 i 1| ≤ q.2.2.2.2 0 - q.2.2.2.2 1) ∧
    (∀ i, |q.2.2.1 i 2| ≤ q.2.2.2.2 2) ∧
    (∀ i, |q.2.2.1 i 0 + q.2.2.1 i 2| ≤ 1 - q.2.2.2.2 0 - q.2.2.2.2 2) ∧
    (∀ k, |q.2.2.2.1 k 0| + |q.2.2.2.1 k 1| + |q.2.2.2.1 k 2| ≤ 1) ∧
    (∀ k j, q.2.1 * ((q.2.2.2.1 k 0 - q.2.2.2.1 0 0) * q.2.2.1 0 j
      + (q.2.2.2.1 k 1 - q.2.2.2.1 0 1) * q.2.2.1 1 j
      + (q.2.2.2.1 k 2 - q.2.2.2.1 0 2) * q.2.2.1 2 j) = V k j) ∧
    (∀ i k, i ≠ k → q.2.2.1 i 0 * q.2.2.1 k 0 + q.2.2.1 i 1 * q.2.2.1 k 1
      + q.1 ^ 2 * (q.2.2.1 i 2 * q.2.2.1 k 2) = 0)} := by
  ext q
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

lemma S_closed : IsClosed S := by
  rw [S_eq]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  repeat' apply IsClosed.inter
  all_goals
    repeat' (refine isClosed_iInter fun _ => ?_)
    first
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)

lemma S_compact : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded S_closed ?_
  refine (Metric.isBounded_closedBall (x := (0 : X)) (r := 4)).subset ?_
  intro q hq
  have h : Cfg q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have b1 := fun i => abs_le.1 (h5 i)
  have b2 := fun i => abs_le.1 (h6 i)
  have b3 := fun i => abs_le.1 (h7 i)
  have b4 := fun i => abs_le.1 (h8 i)
  have c1 := b1 0; have c2 := b2 0; have c3 := b3 0; have c4 := b4 0
  rw [mem_closedBall_zero_iff]
  simp only [Prod.norm_def, sup_le_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
    have d1 := b1 i; have d2 := b2 i; have d3 := b3 i; have d4 := b4 i
    rw [Real.norm_eq_abs, abs_le]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      constructor <;> linarith
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
    have := h9 i
    have a0 := abs_nonneg (q.2.2.2.1 i 0)
    have a1 := abs_nonneg (q.2.2.2.1 i 1)
    have a2 := abs_nonneg (q.2.2.2.1 i 2)
    rw [Real.norm_eq_abs]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_le]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      constructor <;> linarith

/-- For some flatness `e` there is no configuration of ratio at most `3 + e`. -/
lemma exists_flat : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ l β c p, ¬ Cfg e l β c p := by
  by_contra hcon
  push Not at hcon
  have hcl : IsClosed (Prod.fst '' S) := (S_compact.image continuous_fst).isClosed
  have hmem : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) ∈ Prod.fst '' S := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨l, β, c, p, h⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
      (by rw [div_le_one hk]; have : (0 : ℝ) ≤ k := by positivity
          linarith)
    exact ⟨(1 / ((k : ℝ) + 1), l, β, c, p), h, rfl⟩
  have h0 : (0 : ℝ) ∈ Prod.fst '' S :=
    hcl.mem_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall hmem)
  obtain ⟨⟨e, l, β, c, p⟩, hq, he⟩ := h0
  simp only at he
  subst he
  exact cfg_zero hq

/-- The flat tetrahedron `conv(0, e e₃, e₁, e₁ + e₂)`, written by its facet inequalities. -/
def T (e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ e * (1 - x 0)}

lemma T_convex (e : ℝ) : Convex ℝ (T e) := by
  rintro x ⟨h1, h2, h3, h4⟩ y ⟨g1, g2, g3, g4⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · positivity
  · nlinarith
  · positivity
  · have : e * (1 - (a * x 0 + b * y 0)) = a * (e * (1 - x 0)) + b * (e * (1 - y 0)) := by
      linear_combination (-e) * hab
    rw [this]; nlinarith

lemma T_closed (e : ℝ) : IsClosed (T e) := by
  unfold T
  simp only [Set.ofPred_and]
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

lemma T_body {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : IsConvexBody (T e) := by
  refine ⟨T_convex e, ?_, ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded (T_closed e) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset ?_
    rintro x ⟨h1, h2, h3, h4⟩
    have hx : x 0 ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    have hz : x 2 ≤ 1 := by nlinarith
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [Real.sqrt_le_left (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  · have ho : IsOpen {x : EuclideanSpace ℝ (Fin 3) |
        0 < x 1 ∧ x 1 < x 0 ∧ 0 < x 2 ∧ x 2 < e * (1 - x 0)} := by
      simp only [Set.ofPred_and]
      repeat' apply IsOpen.inter
      all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
    have hs : {x : EuclideanSpace ℝ (Fin 3) |
        0 < x 1 ∧ x 1 < x 0 ∧ 0 < x 2 ∧ x 2 < e * (1 - x 0)} ⊆ T e := by
      rintro x ⟨h1, h2, h3, h4⟩; exact ⟨h1.le, h2.le, h3.le, h4.le⟩
    refine ⟨!₂[1/2, 1/4, e/4], interior_maximal hs ho ?_⟩
    simp only [Set.mem_ofPred_eq]
    simp
    refine ⟨by norm_num, he, by linarith⟩

/-- Coordinates of a point of an orthoplex: `ℓ¹`-norm at most one. -/
lemma l1_of_polar (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ polarBody {y | ∀ i, |⟪b i, y⟫| ≤ a i}) :
    |⟪b 0, x⟫ * a 0| + |⟪b 1, x⟫ * a 1| + |⟪b 2, x⟫ * a 2| ≤ 1 := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, ∀ i, |s i| = 1 ∧ s i * ⟪b i, x⟫ = |⟪b i, x⟫| := by
    refine ⟨fun i => if 0 ≤ ⟪b i, x⟫ then 1 else -1, fun i => ?_⟩
    by_cases h : 0 ≤ ⟪b i, x⟫
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]
  have hy := hx (∑ i, (s i * a i) • b i) (by
    intro j
    rw [inner_sum]
    simp only [inner_smul_right, b.inner_eq_ite]
    simp [abs_mul, (hs j).1, abs_of_pos (ha j)])
  rw [inner_sum, Fin.sum_univ_three] at hy
  simp only [inner_smul_right] at hy
  have e : ∀ i, |⟪b i, x⟫ * a i| = s i * a i * ⟪b i, x⟫ := by
    intro i
    rw [abs_mul, abs_of_pos (ha i), ← (hs i).2]; ring
  rw [e, e, e]
  simpa [real_inner_comm] using hy

lemma vertex_mem (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (i : Fin 3) (s : ℝ) (hs : |s| = 1) :
    (s * (a i)⁻¹) • b i ∈ polarBody {y | ∀ i, |⟪b i, y⟫| ≤ a i} := by
  intro y hy
  rw [real_inner_smul_left]
  have h1 := hy i
  calc s * (a i)⁻¹ * ⟪b i, y⟫ ≤ |s * (a i)⁻¹ * ⟪b i, y⟫| := le_abs_self _
    _ = (a i)⁻¹ * |⟪b i, y⟫| := by
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos (inv_pos.2 (ha i))]
    _ ≤ (a i)⁻¹ * a i := mul_le_mul_of_nonneg_left h1 (inv_pos.2 (ha i)).le
    _ = 1 := inv_mul_cancel₀ (ha i).ne'

/-- The true vertices. -/
noncomputable def W (e : ℝ) (k : Fin 4) : EuclideanSpace ℝ (Fin 3) := !₂[V k 0, V k 1, e * V k 2]

lemma W_mem {e : ℝ} (he : 0 < e) (k : Fin 4) : W e k ∈ T e := by
  fin_cases k <;> simp [W, V, T, he.le]

/-- An orthoplex sandwich of ratio `l ≤ 3 + e` for `T e` gives a configuration. -/
lemma cfg_of_sandwich {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) {l : ℝ} (hl : 0 < l) (hl3 : l ≤ 3 + e)
    {R : Set (EuclideanSpace ℝ (Fin 3))} (t : EuclideanSpace ℝ (Fin 3)) (hR : IsRectOrthoplex R)
    (h1 : R ⊆ T e) (h2 : T e ⊆ (fun x => l • x + t) '' R) : ∃ β c p, Cfg e l β c p := by
  obtain ⟨P, p, ⟨b, a, ha, rfl⟩, rfl⟩ := hR
  have hx : ∀ k, ∃ x ∈ polarBody {y | ∀ i, |⟪b i, y⟫| ≤ a i}, W e k = l • (p + x) + t := by
    intro k
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := h2 (W_mem he k)
    exact ⟨x, hx, h.symm⟩
  choose x hx hW using hx
  have hin : ∀ (i : Fin 3) (s : ℝ), |s| = 1 → p + (s * (a i)⁻¹) • b i ∈ T e :=
    fun i s hs => h1 ⟨_, vertex_mem b a ha i s hs, rfl⟩
  have hin1 := fun i => hin i 1 (by norm_num)
  have hin2 := fun i => hin i (-1) (by norm_num)
  simp only [T, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
    neg_mul] at hin1 hin2
  have hexp : ∀ k j, (x k) j = ⟪b 0, x k⟫ * b 0 j + ⟪b 1, x k⟫ * b 1 j + ⟪b 2, x k⟫ * b 2 j := by
    intro k j
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) (b.sum_repr' (x k))
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hdiff : ∀ k j, l * ((x k) j - (x 0) j) = W e k j - W e 0 j := by
    intro k j
    rw [hW k, hW 0]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcomb : ∀ k j, l * ((⟪b 0, x k⟫ * a 0 - ⟪b 0, x 0⟫ * a 0) * ((a 0)⁻¹ * b 0 j)
      + (⟪b 1, x k⟫ * a 1 - ⟪b 1, x 0⟫ * a 1) * ((a 1)⁻¹ * b 1 j)
      + (⟪b 2, x k⟫ * a 2 - ⟪b 2, x 0⟫ * a 2) * ((a 2)⁻¹ * b 2 j)) = W e k j - W e 0 j := by
    intro k j
    rw [← hdiff k j, hexp k j, hexp 0 j]
    have e0 := mul_inv_cancel₀ (ha 0).ne'
    have e1 := mul_inv_cancel₀ (ha 1).ne'
    have e2 := mul_inv_cancel₀ (ha 2).ne'
    linear_combination l * (⟪b 0, x k⟫ - ⟪b 0, x 0⟫) * b 0 j * e0
      + l * (⟪b 1, x k⟫ - ⟪b 1, x 0⟫) * b 1 j * e1 + l * (⟪b 2, x k⟫ - ⟪b 2, x 0⟫) * b 2 j * e2
  have hdiv : ∀ u v : ℝ, u ≤ e * v → u / e ≤ v := fun u v h => by
    rw [div_le_iff₀ he]; linarith
  refine ⟨fun i => ![(a i)⁻¹ * b i 0, (a i)⁻¹ * b i 1, (a i)⁻¹ * b i 2 / e],
    fun k i => ⟪b i, x k⟫ * a i, ![p 0, p 1, p 2 / e], ?_⟩
  refine ⟨he.le, he1, hl.le, hl3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have g1 := hin1 i; have g2 := hin2 i
    simp
    rw [← abs_inv, ← abs_mul, abs_le]; constructor <;> linarith [g1.1, g2.1]
  · intro i
    have g1 := (hin1 i).2.1; have g2 := (hin2 i).2.1
    simp only [Matrix.cons_val]
    rw [abs_le]; constructor <;> linarith
  · intro i
    have g1 := (hin1 i).2.2.1; have g2 := (hin2 i).2.2.1
    simp only [Matrix.cons_val]
    rw [abs_div, abs_of_pos he]
    apply div_le_div_of_nonneg_right _ he.le
    rw [abs_le]; constructor <;> linarith
  · intro i
    have g1 := hdiv _ _ (hin1 i).2.2.2; have g2 := hdiv _ _ (hin2 i).2.2.2
    simp only [Matrix.cons_val]
    rw [add_div] at g1 g2
    rw [neg_div] at g2
    rw [abs_le]; constructor <;> linarith
  · intro k
    exact l1_of_polar b a ha (x k) (hx k)
  · intro k j
    have g := hcomb k
    fin_cases j
    · have := g 0
      simp [W, V] at this ⊢
      linarith
    · have := g 1
      simp [W, V] at this ⊢
      linarith
    · have := g 2
      have w0 : W e k 2 - W e 0 2 = e * V k 2 := by simp [W, V]
      rw [w0] at this
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      field_simp at this ⊢
      linarith
  · intro i k hik
    have ho : ⟪b i, b k⟫ = (0 : ℝ) := b.orthonormal.2 hik
    rw [PiLp.inner_apply, Fin.sum_univ_three] at ho
    simp only [RCLike.inner_apply, conj_trivial] at ho
    simp only [Matrix.cons_val]
    have : e ^ 2 * ((a i)⁻¹ * b i 2 / e * ((a k)⁻¹ * b k 2 / e))
        = (a i)⁻¹ * b i 2 * ((a k)⁻¹ * b k 2) := by
      field_simp
    rw [this]
    linear_combination ((a i)⁻¹ * (a k)⁻¹) * ho

/-- The answer to the question is negative, already for tetrahedra in dimension three. -/
theorem solution : ¬ Statement := by
  intro hS
  obtain ⟨e, he, he1, hno⟩ := exists_flat
  have h := hS 3 (by norm_num) (T e) (T_body he he1)
  have hlt : dClass (T e) IsRectOrthoplex < ENNReal.ofReal (3 + e) := by
    refine lt_of_le_of_lt h ?_
    rw [ENNReal.lt_ofReal_iff_toReal_lt (by simp)]
    simp [he]
  obtain ⟨d, ⟨l, R, t, hl, hR, h1, h2, rfl⟩, hd⟩ := sInf_lt_iff.1 hlt
  have hl3 : l < 3 + e := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hd
  obtain ⟨β, c, p, hc⟩ := cfg_of_sandwich he he1 hl hl3.le t hR h1 h2
  exact hno l β c p hc

end Swarm
