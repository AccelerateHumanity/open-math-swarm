import FormalConjectures.ErdosProblems.«820»

open Filter

namespace Swarm
open Erdos820

lemma loglog_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.log (Real.log (n : ℝ)) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp 1 < n := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
  have h1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he
  exact Real.log_pos h1

lemma f_strictMono {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hxy : x < y) :
    Real.exp ((n : ℝ) ^ (x / Real.log (Real.log (n : ℝ)))) <
      Real.exp ((n : ℝ) ^ (y / Real.log (Real.log (n : ℝ)))) := by
  have h3 : (1 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply Real.exp_strictMono
  exact Real.rpow_lt_rpow_of_exponent_lt h3 (div_lt_div_of_pos_right hxy (loglog_pos hn))

/-- Reduction: the upper half (proved below in the full file) and a lower bound of the shape
`exp(n^{c₂/loglog n}) < H n` infinitely often together imply the target. -/
theorem reduction
    (hup : ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (H n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))))
    (hlow : ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)))) < (H n : ℝ)) :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ),
      (∃ᶠ n : ℕ in atTop,
        Real.exp ((n : ℝ) ^ ((c - ε) / Real.log (Real.log (n : ℝ)))) < (H n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (H n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) := by
  obtain ⟨C, hC, hup⟩ := hup
  obtain ⟨c₂, hc₂, hlow⟩ := hlow
  set S : Set ℝ := {x | ∃ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ (x / Real.log (Real.log (n : ℝ)))) < (H n : ℝ)} with hS
  -- downward closed
  have hdown : ∀ x y, x ≤ y → y ∈ S → x ∈ S := by
    intro x y hxy hy
    rcases hxy.lt_or_eq with h | h
    · have hy' : ∃ᶠ n : ℕ in atTop,
          Real.exp ((n : ℝ) ^ (y / Real.log (Real.log (n : ℝ)))) < (H n : ℝ) := hy
      show ∃ᶠ n : ℕ in atTop,
          Real.exp ((n : ℝ) ^ (x / Real.log (Real.log (n : ℝ)))) < (H n : ℝ)
      refine (hy'.and_eventually (eventually_ge_atTop 3)).mono ?_
      rintro n ⟨h1, h2⟩
      exact lt_trans (f_strictMono h2 h) h1
    · rw [h]; exact hy
  -- not in S above C + 1
  have hnot : ∀ x, C < x → x ∉ S := by
    intro x hx hxS
    have hxS' : ∃ᶠ n : ℕ in atTop,
        Real.exp ((n : ℝ) ^ (x / Real.log (Real.log (n : ℝ)))) < (H n : ℝ) := hxS
    have hev := hup ((x - C) / 2) (by linarith)
    have := hxS'.and_eventually (hev.and (eventually_ge_atTop 3))
    obtain ⟨n, h1, h2, h3⟩ := this.exists
    have := f_strictMono h3 (show C + (x - C) / 2 < x by linarith)
    linarith
  have hbdd : BddAbove S := ⟨C, fun x hx => by
    by_contra h; exact hnot x (lt_of_not_ge h) hx⟩
  have hc₂S : c₂ ∈ S := hlow
  refine ⟨sSup S, lt_of_lt_of_le hc₂ (le_csSup hbdd hc₂S), fun ε hε => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup ⟨c₂, hc₂S⟩ (show sSup S - ε < sSup S by linarith)
    exact hdown _ _ hy.le hyS
  · have hn : sSup S + ε / 2 ∉ S := by
      intro h
      have := le_csSup hbdd h
      linarith
    have hn' : ¬ ∃ᶠ n : ℕ in atTop,
        Real.exp ((n : ℝ) ^ ((sSup S + ε / 2) / Real.log (Real.log (n : ℝ)))) < (H n : ℝ) := hn
    rw [not_frequently] at hn'
    filter_upwards [hn', eventually_ge_atTop 3] with n h1 h2
    exact lt_of_le_of_lt (not_lt.mp h1) (f_strictMono h2 (by linarith))

end Swarm
