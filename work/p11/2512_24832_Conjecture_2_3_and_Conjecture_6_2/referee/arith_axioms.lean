import Mathlib

namespace Swarm

/-- The spiral word, read from the left: start with `0 1 2`; at stage `i` read the `i`-th letter `a`
and append `k-3-a` letters `2` and one letter `3` (for `k = 7` this is Proposition 4.1 of the paper). -/
def spiralWord (k : ℕ) : ℕ → List ℕ
  | 0 => [0, 1, 2]
  | i + 1 => spiralWord k i ++ (List.replicate (k - 3 - (spiralWord k i).getD i 0) 2 ++ [3])

/-- Sum of the first `n` letters of the spiral word. -/
def spiralEdges (k n : ℕ) : ℕ := ((spiralWord k n).take n).sum

/-- The defect `s² - Q(n)` where `s = k n - 2 e`. -/
def defect (k n e : ℤ) : ℤ :=
  (k * n - 2 * e) ^ 2 - ((k - 2) * (k - 6) * n ^ 2 + 12 * (k - 2) * n - 4 * (k - 3))

/-- The pair `(n,e)` satisfies the two-sided estimate equivalent to the floor formula. -/
def Good (k n e : ℤ) : Prop :=
  0 ≤ defect k n e ∧ defect k n e < 4 * (k * n - 2 * e) - 4 ∧ 0 ≤ e ∧ e ≤ 3 * n

theorem good_mid (k m E a j : ℤ) (hk : 7 ≤ k) (hm : 0 ≤ m) (ha0 : 0 ≤ a) (ha : a ≤ 3)
    (hE0 : 0 ≤ E) (hE : E ≤ 3 * m)
    (hD : 0 ≤ defect k m E) (h0 : m = 0 → E = 0) (h1 : 1 ≤ m → Good k m E)
    (h2 : Good k (m + 1) (E + a)) (hj : 0 ≤ j) (hj2 : j ≤ k - 3 - a) :
    Good k (3 + (k - 2) * m - E + j) (3 + (2 * k - 3) * m - 2 * E + 2 * j) := by
  have key : defect k (3 + (k - 2) * m - E + j) (3 + (2 * k - 3) * m - 2 * E + 2 * j)
      = defect k m E + 4 * j * (k * m - 2 * E + j) := by unfold defect; ring
  have hs : 0 ≤ k * m - 2 * E := by nlinarith
  have hU0 : 0 < 4 * (k * (3 + (k - 2) * m - E) - 2 * (3 + (2 * k - 3) * m - 2 * E)) - 4
      - defect k m E := by
    rcases hm.eq_or_lt with h | h
    · subst h
      rw [h0 rfl]; unfold defect; nlinarith
    · have := (h1 h).2.1
      nlinarith [mul_nonneg hs (by linarith : (0:ℤ) ≤ k - 6),
        mul_nonneg hm (mul_nonneg (by linarith : (0:ℤ) ≤ k - 2) (by linarith : (0:ℤ) ≤ k - 6))]
  have hU1 := h2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key]; positivity
  · rw [key]
    obtain ⟨J, hJ⟩ : ∃ J, J = k - 3 - a := ⟨_, rfl⟩
    rw [← hJ] at hj2
    have hJpos : 0 < J := by omega
    have e1 : 4 * (k * (m + 1) - 2 * (E + a)) - 4 - defect k (m + 1) (E + a)
        = 4 * (k * (3 + (k - 2) * m - E + J) - 2 * (3 + (2 * k - 3) * m - 2 * E + 2 * J)) - 4
          - (defect k m E + 4 * J * (k * m - 2 * E + J)) := by
      have : a = k - 3 - J := by omega
      subst this
      unfold defect; ring
    have hU1' : 0 < 4 * (k * (m + 1) - 2 * (E + a)) - 4 - defect k (m + 1) (E + a) := by linarith
    rw [e1] at hU1'
    by_contra hcon
    have hle : 4 * (k * (3 + (k - 2) * m - E + j) - 2 * (3 + (2 * k - 3) * m - 2 * E + 2 * j)) - 4
          - (defect k m E + 4 * j * (k * m - 2 * E + j)) ≤ 0 := by linarith
    generalize defect k m E = D at *
    have comb : J * (4 * (k * (3 + (k - 2) * m - E + j)
          - 2 * (3 + (2 * k - 3) * m - 2 * E + 2 * j)) - 4 - (D + 4 * j * (k * m - 2 * E + j)))
        = (J - j) * (4 * (k * (3 + (k - 2) * m - E) - 2 * (3 + (2 * k - 3) * m - 2 * E)) - 4 - D)
          + j * (4 * (k * (3 + (k - 2) * m - E + J)
              - 2 * (3 + (2 * k - 3) * m - 2 * E + 2 * J)) - 4 - (D + 4 * J * (k * m - 2 * E + J)))
          + 4 * j * (J - j) * J := by ring
    have hJj : 0 ≤ J - j := by linarith
    have t3 : 0 ≤ 4 * j * (J - j) * J := by positivity
    have t0 := mul_nonpos_of_nonneg_of_nonpos hJpos.le hle
    rcases hj.eq_or_lt with h | h
    · have t1 := mul_pos (show 0 < J - j by linarith) hU0
      have t2 := mul_nonneg hj hU1'.le
      linarith
    · have t1 := mul_nonneg hJj hU0.le
      have t2 := mul_pos h hU1'
      linarith
  · nlinarith
  · nlinarith

/-- Everything needed about the word at stage `i`. -/
structure Inv (k i : ℕ) : Prop where
  letters : ∀ x ∈ spiralWord k i, x ≤ 3
  len : ((spiralWord k i).length : ℤ) = 3 + (k - 2) * i - ((spiralWord k i).take i).sum
  tot : ((spiralWord k i).sum : ℤ) = 3 + (2 * k - 3) * i - 2 * ((spiralWord k i).take i).sum
  lt : i < (spiralWord k i).length
  good : ∀ n, 1 ≤ n → n ≤ (spiralWord k i).length → Good k n ((spiralWord k i).take n).sum

set_option maxHeartbeats 1000000 in
theorem inv (k : ℕ) (hk : 7 ≤ k) (i : ℕ) : Inv k i := by
  have hk' : (7:ℤ) ≤ k := by exact_mod_cast hk
  induction i with
  | zero =>
    refine ⟨by simp [spiralWord], by simp [spiralWord], by simp [spiralWord], by simp [spiralWord], ?_⟩
    intro n h1 h2
    have h2 : n ≤ 3 := by simpa [spiralWord] using h2
    interval_cases n <;> simp [spiralWord, Good, defect] <;> constructor <;> nlinarith
  | succ i ih =>
    obtain ⟨hl, hlen, htot, hlt, hg⟩ := ih
    obtain ⟨L, hL⟩ : ∃ L, L = spiralWord k i := ⟨_, rfl⟩
    rw [← hL] at hl hlen htot hlt hg
    obtain ⟨a, ha⟩ : ∃ a, a = L.getD i 0 := ⟨_, rfl⟩
    have hget : L.getD i 0 = L[i] := by simp [List.getD, hlt]
    have ha3 : a ≤ 3 := by rw [ha, hget]; exact hl _ (List.getElem_mem _)
    have hW : spiralWord k (i + 1) = L ++ (List.replicate (k - 3 - a) 2 ++ [3]) := by
      simp only [spiralWord, ← hL, ← ha]
    have hs1 : (L.take (i + 1)).sum = (L.take i).sum + a := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, ha, hget, List.sum_append]; simp
    have htake : ∀ n, n ≤ L.length → (spiralWord k (i + 1)).take n = L.take n := by
      intro n hn; rw [hW, List.take_append_of_le_length hn]
    have hJ : ((k - 3 - a : ℕ) : ℤ) = k - 3 - a := by omega
    have hlenW : (spiralWord k (i + 1)).length = L.length + (k - 3 - a) + 1 := by
      rw [hW]; simp; omega
    have hsumW : (spiralWord k (i + 1)).sum = L.sum + 2 * (k - 3 - a) + 3 := by
      rw [hW]; simp; ring
    have hE3 : ((L.take i).sum : ℤ) ≤ 3 * i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp
      · exact (hg i h hlt.le).2.2.2
    have hE0 : (0:ℤ) ≤ ((L.take i).sum : ℤ) := by positivity
    have hg1 : Good k ((i:ℤ) + 1) (((L.take i).sum : ℤ) + a) := by
      have := hg (i + 1) (by omega) hlt
      rw [hs1] at this; push_cast [-Nat.cast_list_sum] at this; exact this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hW] at hx
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with h | ⟨_, h⟩ | h
      · exact hl x h
      · omega
      · omega
    · rw [htake _ hlt, hlenW, hs1]; push_cast [-Nat.cast_list_sum, hJ]; linarith
    · rw [htake _ hlt, hsumW, hs1]; push_cast [-Nat.cast_list_sum, hJ]; linarith
    · rw [hlenW]; omega
    · intro n h1 h2
      by_cases hn : n ≤ L.length
      · rw [htake n hn]; exact hg n h1 hn
      · have hmid : ∀ j : ℕ, j ≤ k - 3 - a →
            Good k (L.length + j : ℤ) (L.sum + 2 * j : ℤ) := by
          intro j hj
          have := good_mid k i (L.take i).sum a j hk' (by positivity) (by positivity)
            (by exact_mod_cast ha3) hE0 hE3 ?_ ?_ ?_ hg1 (by positivity) (by omega)
          · rw [hlen, htot]; exact this
          · rcases Nat.eq_zero_or_pos i with h | h
            · rw [h]; simp [defect]; linarith
            · exact (hg i h hlt.le).1
          · intro h; have : i = 0 := by exact_mod_cast h
            rw [this]; simp
          · intro h; exact hg i (by exact_mod_cast h) hlt.le
        rw [hlenW] at h2
        by_cases hlast : n = L.length + (k - 3 - a) + 1
        · -- the full new stage: same defect as `(i+1, ·)`
          have hfull : (spiralWord k (i + 1)).take n = spiralWord k (i + 1) := by
            rw [List.take_of_length_le]; rw [hlenW, hlast]
          rw [hfull, hsumW, hlast]
          have key : defect k (L.length + (k - 3 - a) + 1 : ℤ) (L.sum + 2 * (k - 3 - a) + 3 : ℤ)
              = defect k ((i:ℤ) + 1) (((L.take i).sum : ℤ) + a) := by
            rw [hlen, htot]; unfold defect; ring
          have hm := hmid (k - 3 - a) le_rfl
          rw [hJ] at hm
          push_cast [-Nat.cast_list_sum, hJ]
          obtain ⟨g1, g2, g3, g4⟩ := hg1
          obtain ⟨m1, m2, m3, m4⟩ := hm
          refine ⟨by rw [key]; exact g1, ?_, by linarith, by linarith⟩
          rw [key]
          refine lt_of_lt_of_le g2 ?_
          rw [hlen, htot]
          have hs : (0:ℤ) ≤ k * i - 2 * (L.take i).sum := by nlinarith
          have hs' : (0:ℤ) ≤ k * (i + 1) - 2 * ((L.take i).sum + a) := by
            have : (a:ℤ) ≤ 3 := by exact_mod_cast ha3
            nlinarith
          have hii : (0:ℤ) ≤ i := by positivity
          linarith [mul_nonneg hs' (by linarith : (0:ℤ) ≤ k - 6),
            mul_nonneg (by linarith : (0:ℤ) ≤ (i:ℤ) + 1) (mul_nonneg (by linarith : (0:ℤ) ≤ k - 2)
              (by linarith : (0:ℤ) ≤ (k:ℤ) - 6))]
        · obtain ⟨j, rfl⟩ : ∃ j, n = L.length + j := ⟨n - L.length, by omega⟩
          have hj : j ≤ k - 3 - a := by omega
          have hst : ((spiralWord k (i + 1)).take (L.length + j)).sum = L.sum + 2 * j := by
            rw [hW, List.take_length_add_append, List.take_append_of_le_length (by simpa using hj),
              List.take_replicate, min_eq_left hj]
            simp; ring
          rw [hst]; push_cast [-Nat.cast_list_sum]; exact hmid j hj

/-- The arithmetic half of the conjecture: the letter sums of the spiral word are given by the
floor formula, for all `k ≥ 7` and `n ≥ 1`. -/
theorem spiralEdges_eq (k n : ℕ) (hk : 7 ≤ k) (hn : 1 ≤ n) :
    (spiralEdges k n : ℤ) = ⌊(k / 2 : ℝ) * n
      - √((k / 2 - 1 : ℝ) * (k / 2 - 3) * n ^ 2 + 6 * (k / 2 - 1) * n - 2 * (k / 2) + 3)⌋ := by
  have h := inv k hk n
  obtain ⟨g1, g2, g3, g4⟩ := h.good n hn h.lt.le
  change (0:ℤ) ≤ defect k n (spiralEdges k n) at g1
  change defect k n (spiralEdges k n) < 4 * ((k:ℤ) * n - 2 * (spiralEdges k n)) - 4 at g2
  change ((spiralEdges k n : ℕ) : ℤ) ≤ 3 * n at g4
  generalize spiralEdges k n = e at *
  have hs : (1:ℤ) ≤ k * n - 2 * e := by
    have : (7:ℤ) ≤ k := by exact_mod_cast hk
    have : (1:ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  unfold defect at g1 g2
  have g1' : (0:ℝ) ≤ ((k:ℝ) * n - 2 * e) ^ 2
      - ((k - 2) * (k - 6) * n ^ 2 + 12 * (k - 2) * n - 4 * (k - 3)) := by exact_mod_cast g1
  have g2' : ((k:ℝ) * n - 2 * e) ^ 2
      - ((k - 2) * (k - 6) * n ^ 2 + 12 * (k - 2) * n - 4 * (k - 3))
      < 4 * ((k:ℝ) * n - 2 * e) - 4 := by exact_mod_cast g2
  have hs' : (1:ℝ) ≤ (k:ℝ) * n - 2 * e := by exact_mod_cast hs
  symm
  rw [Int.floor_eq_iff]
  push_cast [-Nat.cast_list_sum]
  constructor
  · have : √((k / 2 - 1 : ℝ) * (k / 2 - 3) * n ^ 2 + 6 * (k / 2 - 1) * n - 2 * (k / 2) + 3)
        ≤ ((k:ℝ) * n - 2 * e) / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  · have : ((k:ℝ) * n - 2 * e) / 2 - 1
        < √((k / 2 - 1 : ℝ) * (k / 2 - 3) * n ^ 2 + 6 * (k / 2 - 1) * n - 2 * (k / 2) + 3) := by
      apply Real.lt_sqrt_of_sq_lt; nlinarith
    linarith

end Swarm

#print axioms Swarm.spiralEdges_eq
