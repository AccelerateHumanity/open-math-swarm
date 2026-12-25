import Mathlib

namespace Swarm

/-! ### Part C: the hyperbolicity condition, and girth of Cayley graphs -/

/-- The inequalities for `a = 2cos(π/p)`, `b = 2cos(π/q)`, `c = 2cos(π/r)` that are needed. -/
def Hyp (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 1 ≤ b ∧ 0 < c ∧ 2 < c * (b * c + a) - b ∧ 0 < a ^ 2 + b ^ 2 + c ^ 2 + a * b * c - 4

lemma cos_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.cos (Real.pi / m) ≤ Real.cos (Real.pi / n) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · exact div_le_self Real.pi_pos.le hm0
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hmn'

lemma two_cos_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ 2 * Real.cos (Real.pi / n) := by
  have h := cos_mono (m := 2) (by norm_num) hn
  have h2 : Real.cos (Real.pi / (2 : ℕ)) = 0 := by
    push_cast
    exact Real.cos_pi_div_two
  linarith

lemma one_le_two_cos {n : ℕ} (hn : 3 ≤ n) : 1 ≤ 2 * Real.cos (Real.pi / n) := by
  have h := cos_mono (m := 3) (by norm_num) hn
  have h2 : Real.cos (Real.pi / (3 : ℕ)) = 1 / 2 := by
    push_cast
    exact Real.cos_pi_div_three
  linarith

lemma sqrt_two_le_two_cos {n : ℕ} (hn : 4 ≤ n) : √2 ≤ 2 * Real.cos (Real.pi / n) := by
  have h := cos_mono (m := 4) (by norm_num) hn
  have h2 : Real.cos (Real.pi / (4 : ℕ)) = √2 / 2 := by
    push_cast
    exact Real.cos_pi_div_four
  linarith

lemma golden_le_two_cos {n : ℕ} (hn : 5 ≤ n) : (1 + √5) / 2 ≤ 2 * Real.cos (Real.pi / n) := by
  have h := cos_mono (m := 5) (by norm_num) hn
  have h2 : Real.cos (Real.pi / (5 : ℕ)) = (1 + √5) / 4 := by
    push_cast
    exact Real.cos_pi_div_five
  linarith

lemma sqrt_three_lt_two_cos {n : ℕ} (hn : 7 ≤ n) : √3 < 2 * Real.cos (Real.pi / n) := by
  have h := cos_mono (m := 7) (by norm_num) hn
  have h1 : Real.cos (Real.pi / 6) < Real.cos (Real.pi / (7 : ℕ)) := by
    push_cast
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · positivity
    · linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
  rw [Real.cos_pi_div_six] at h1
  linarith

/-- The three families of ordered hyperbolic triples. -/
lemma sorted_cases {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : (1 / p + 1 / q + 1 / r : ℚ) < 1) :
    2 ≤ p ∧ ((3 ≤ q ∧ 7 ≤ r) ∨ (4 ≤ q ∧ 5 ≤ r) ∨ (3 ≤ p ∧ 3 ≤ q ∧ 4 ≤ r)) := by
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have h1 : q * r + p * r + p * q < p * q * r := by
    have h2 : (1 / p + 1 / q + 1 / r : ℚ) = (q * r + p * r + p * q) / (p * q * r) := by
      field_simp
    rw [h2, div_lt_one (by positivity)] at h
    exact_mod_cast h
  have hp2 : 2 ≤ p := by
    by_contra hcon
    have : p = 1 := by omega
    subst this
    nlinarith
  refine ⟨hp2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · have hp4 : p = 2 := by omega
    subst hp4
    rcases Nat.lt_or_ge q 3 with hq3 | hq3
    · have : q = 2 := by omega
      subst this
      omega
    · have hr6 := c1 hq3
      rcases Nat.lt_or_ge q 4 with hq4 | hq4
      · have : q = 3 := by omega
        subst this
        omega
      · have hr4 := c2 hq4
        have h4 : q = 4 := by omega
        have h5 : r = 4 := by omega
        subst h4 h5
        omega
  · have hr3 := c3 hp3 (by omega)
    have h3 : p = 3 := by omega
    have h4 : q = 3 := by omega
    have h5 : r = 3 := by omega
    subst h3 h4 h5
    omega

lemma hyp_sorted {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : (1 / p + 1 / q + 1 / r : ℚ) < 1) :
    Hyp (2 * Real.cos (Real.pi / p)) (2 * Real.cos (Real.pi / q))
      (2 * Real.cos (Real.pi / r)) := by
  obtain ⟨hp2, hcase⟩ := sorted_cases hp hpq hqr h
  have ha := two_cos_nonneg hp2
  set a := 2 * Real.cos (Real.pi / p)
  rcases hcase with ⟨hq, hr⟩ | ⟨hq, hr⟩ | ⟨hp3, hq, hr⟩
  · have hb := one_le_two_cos hq
    have hc := sqrt_three_lt_two_cos hr
    set b := 2 * Real.cos (Real.pi / q)
    set c := 2 * Real.cos (Real.pi / r)
    have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc0 : 0 < c := by linarith
    have hc2 : 3 < c ^ 2 := by nlinarith
    have hac : 0 ≤ a * c := mul_nonneg ha hc0.le
    have habc : 0 ≤ a * b * c := by positivity
    refine ⟨ha, hb, hc0, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · have hb := sqrt_two_le_two_cos hq
    have hc := golden_le_two_cos hr
    set b := 2 * Real.cos (Real.pi / q)
    set c := 2 * Real.cos (Real.pi / r)
    have h2 : (1.4 : ℝ) ≤ √2 := by
      rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h5 : (2.2 : ℝ) ≤ √5 := by
      rw [show (2.2 : ℝ) = √(2.2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc0 : 0 < c := by linarith
    have hc1 : (1.6 : ℝ) ≤ c := by linarith
    have hb2 : 2 ≤ b ^ 2 := by nlinarith
    have hc2 : (2.56 : ℝ) ≤ c ^ 2 := by nlinarith
    have hb0 : 0 < b := by linarith
    have hac : 0 ≤ a * c := mul_nonneg ha hc0.le
    have habc : 0 ≤ a * b * c := by positivity
    refine ⟨ha, by linarith, hc0, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · have ha1 := one_le_two_cos hp3
    have hb := one_le_two_cos hq
    have hc := sqrt_two_le_two_cos hr
    set b := 2 * Real.cos (Real.pi / q)
    set c := 2 * Real.cos (Real.pi / r)
    have h2 : (1.4 : ℝ) ≤ √2 := by
      rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc0 : 0 < c := by linarith
    have hc2 : 2 ≤ c ^ 2 := by nlinarith
    have hac : c ≤ a * c := by nlinarith
    have habc : 0 < a * b * c := by
      have : 0 < a := by linarith
      have : 0 < b := by linarith
      positivity
    refine ⟨ha, hb, hc0, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-! ### Girth -/

open Classical in
/-- `girth(Γ, S)`: the least length `|w|` of a nontrivial element `w` of the free group on `S`
whose value in `Γ` is trivial; it is `∞` if there is none. -/
noncomputable def wordGirth {Γ : Type*} [Group Γ] (S : Set Γ) : ℕ∞ :=
  ⨅ (w : FreeGroup S) (_ : w ≠ 1 ∧ FreeGroup.lift ((↑) : S → Γ) w = 1), (w.norm : ℕ∞)

/-- A trail in the Cayley graph is labelled by a reduced word. -/
lemma exists_reduced_word {Γ : Type*} [Group Γ] (S : Set Γ) {g h : Γ}
    (p : (SimpleGraph.mulCayley S).Walk g h) (hp : p.IsTrail) :
    ∃ w : List (S × Bool), FreeGroup.IsReduced w ∧ w.length = p.length ∧
      g * FreeGroup.lift ((↑) : S → Γ) (FreeGroup.mk w) = h ∧
      ∀ l ∈ w.head?, s(g, g * cond l.2 (l.1 : Γ) (l.1 : Γ)⁻¹) ∈ p.edges := by
  induction p with
  | nil => exact ⟨[], by simp, by simp, by simp [FreeGroup.lift_mk], by simp⟩
  | @cons g g' h hadj p ih =>
    rw [SimpleGraph.Walk.isTrail_cons] at hp
    obtain ⟨w, hw, hlen, hprod, hhead⟩ := ih hp.1
    obtain ⟨l, hl⟩ : ∃ l : S × Bool, g' = g * cond l.2 (l.1 : Γ) (l.1 : Γ)⁻¹ := by
      rw [SimpleGraph.mulCayley_adj] at hadj
      rcases hadj.2 with h1 | h1
      · exact ⟨(⟨_, h1⟩, true), by simp⟩
      · exact ⟨(⟨_, h1⟩, false), by simp⟩
    refine ⟨l :: w, ?_, by simp [hlen], ?_, ?_⟩
    · cases w with
      | nil => exact FreeGroup.IsReduced.singleton
      | cons l' w' =>
        rw [FreeGroup.isReduced_cons_cons]
        refine ⟨fun h1 => ?_, hw⟩
        by_contra h2
        have h3 := hhead l' (by simp)
        apply hp.2
        have h4 : g' * cond l'.2 (l'.1 : Γ) (l'.1 : Γ)⁻¹ = g := by
          rw [hl, ← h1]
          cases hb : l.2 <;> cases hb' : l'.2 <;> simp_all
        rw [h4] at h3
        rwa [Sym2.eq_swap] at h3
    · rw [← hprod, hl, FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_cons, List.prod_cons,
        mul_assoc]
    · intro l₀ hl₀
      have h5 : l = l₀ := by simpa using hl₀
      subst h5
      rw [← hl]
      simp

/-- The word girth is a lower bound for the girth of the Cayley graph. -/
lemma wordGirth_le_egirth {Γ : Type*} [Group Γ] (S : Set Γ) :
    wordGirth S ≤ (SimpleGraph.mulCayley S).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro g p hp
  obtain ⟨w, hw, hlen, hprod, -⟩ := exists_reduced_word S p hp.isCircuit.isTrail
  have h3 := hp.three_le_length
  have h1 : FreeGroup.lift ((↑) : S → Γ) (FreeGroup.mk w) = 1 := mul_eq_left.1 hprod
  have hred : (FreeGroup.mk w).toWord = w := by rw [FreeGroup.toWord_mk, hw.reduce_eq]
  have hne : FreeGroup.mk w ≠ 1 := by
    intro h4
    rw [h4, FreeGroup.toWord_one] at hred
    rw [← hred] at hlen
    simp at hlen
    omega
  have h5 : wordGirth S ≤ ((FreeGroup.mk w).norm : ℕ∞) := by
    unfold wordGirth
    refine iInf₂_le_of_le (FreeGroup.mk w) ⟨hne, h1⟩ ?_
    exact le_of_eq (by congr!)
  refine h5.trans (le_of_eq ?_)
  rw [FreeGroup.norm, hred, hlen]

end Swarm

/-- Probe only: this stub is deliberately false, so that a partial file can never be accepted. -/
def Statement : Prop := False
namespace Swarm
def Statement' : Prop := False
theorem solution : Statement' := by exact PROBE_END
end Swarm
