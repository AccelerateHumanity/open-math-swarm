import Mathlib

/-!
# The range of `⌊α² n⌋ - ⌊α ⌊α n⌋⌋` contains `1, …, ⌊α⌋` for irrational `α > 0`

Conjecture 4.3 of A. Bényi and B. Ćurgus, *Floor, ceiling and the space between*,
arXiv:2507.14244.

With `v = {α n}` and `u = {α² n}` one has `f_α(n) = ⌈α v - u⌉`. Fix `1 ≤ k ≤ ⌊α⌋`. Walking along the
multiples of an `n₀` for which `α n₀` is slightly above an integer and `α² n₀` is close to one, the
value `f_α` starts at most `k` and is later at least `k`; it can jump over `k` only near the point
`(v, u) = (k/α, 0)` of the torus. If that always happens, multiples of such points fill the circle
`u = 0`, and translating by the point `n = 1` gives an `n` with `f_α(n) = k`.
-/

namespace Swarm

/-- The function `f_α : ℕ → ℤ`, `f_α(n) = ⌊α² n⌋ - ⌊α ⌊α n⌋⌋`, formula (1.2) of the paper. -/
noncomputable def f (α : ℝ) (n : ℕ) : ℤ := ⌊α ^ 2 * (n : ℝ)⌋ - ⌊α * (⌊α * (n : ℝ)⌋ : ℝ)⌋

/-- Conjecture 4.3 of Bényi and Ćurgus, *Floor, ceiling and the space between* (arXiv:2507.14244):
for every positive irrational number `α`, every integer in `{1, …, ⌊α⌋}` belongs to the range of
`f_α`, where `f_α` is defined on the positive integers. -/
def Statement : Prop :=
  ∀ α : ℝ, 0 < α → Irrational α → Set.Icc (1 : ℤ) ⌊α⌋ ⊆ f α '' {n : ℕ | 1 ≤ n}

/-- `f_α(n) ≤ k` iff `α {α n} - {α² n} ≤ k`. -/
lemma f_le_iff (α : ℝ) (n : ℕ) (k : ℤ) :
    f α n ≤ k ↔ α * Int.fract (α * n) - Int.fract (α ^ 2 * n) ≤ k := by
  unfold f
  rw [sub_le_comm, Int.le_floor]
  push_cast
  have h1 := Int.self_sub_floor (α * (n : ℝ))
  have h2 := Int.self_sub_floor (α ^ 2 * (n : ℝ))
  rw [← h1, ← h2]
  constructor <;> intro h <;> nlinarith

/-- A criterion for `f_α(n) = k`. -/
lemma f_eq_of (α : ℝ) (n : ℕ) (k p q : ℤ) (x y : ℝ) (hx : α * n = p + x) (hy : α ^ 2 * n = q + y)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (h1 : (k : ℝ) - 1 < α * x - y) (h2 : α * x - y ≤ k) : f α n = k := by
  have e1 : Int.fract (α * n) = x := by
    rw [hx, Int.fract_intCast_add]; exact Int.fract_eq_self.2 ⟨hx0, hx1⟩
  have e2 : Int.fract (α ^ 2 * n) = y := by
    rw [hy, Int.fract_intCast_add]; exact Int.fract_eq_self.2 ⟨hy0, hy1⟩
  apply le_antisymm
  · rw [f_le_iff, e1, e2]; exact h2
  · by_contra h
    have h' : f α n ≤ k - 1 := by omega
    rw [f_le_iff, e1, e2] at h'
    push_cast at h'
    linarith

/-- Simultaneous approximation (pigeonhole in the unit square). -/
lemma simul (α β ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ p q : ℤ, |n * α - p| < ε ∧ |n * β - q| < ε := by
  let x : ℕ → ℝ × ℝ := fun n => (Int.fract (n * α), Int.fract (n * β))
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq ε hε
  have h := hN (N + 1) (by omega)
  have hlt : φ N < φ (N + 1) := hφ (by omega)
  simp only [Function.comp, x, Prod.dist_eq, max_lt_iff, Real.dist_eq] at h
  refine ⟨φ (N + 1) - φ N, by omega, ⌊(φ (N + 1) : ℝ) * α⌋ - ⌊(φ N : ℝ) * α⌋,
    ⌊(φ (N + 1) : ℝ) * β⌋ - ⌊(φ N : ℝ) * β⌋, ?_, ?_⟩
  · rw [Nat.cast_sub hlt.le]
    push_cast
    convert h.1 using 2
    simp only [Int.fract]; ring
  · rw [Nat.cast_sub hlt.le]
    push_cast
    convert h.2 using 2
    simp only [Int.fract]; ring

lemma irr_ne {θ : ℝ} (h : Irrational θ) {n : ℕ} (hn : 1 ≤ n) (p : ℤ) : (n : ℝ) * θ - p ≠ 0 := by
  intro h0
  exact (h.natCast_mul (by omega : n ≠ 0)).ne_int p (by linarith)

/-- One-dimensional density of the positive multiples of an irrational number. -/
lemma dens {θ : ℝ} (hθ : Irrational θ) (c a b : ℝ) (hab : a < b) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ m : ℤ, a < c + j * θ - m ∧ c + j * θ - m < b := by
  obtain ⟨n, hn, p, -, hp, -⟩ := simul θ θ (b - a) (by linarith)
  have hne := irr_ne hθ hn p
  set δ := (n : ℝ) * θ - p with hδ
  rw [abs_lt] at hp
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- negative step
    obtain ⟨K, hK⟩ := exists_int_gt (b - c)
    have hr : 0 < (K - (b - c)) / (-δ) := div_pos (by linarith) (by linarith)
    refine ⟨n * (⌊(K - (b - c)) / (-δ)⌋₊ + 1), Nat.mul_pos hn (by omega),
      p * (⌊(K - (b - c)) / (-δ)⌋₊ + 1) - K, ?_⟩
    have h1 := Nat.floor_le hr.le
    have h2 := Nat.lt_floor_add_one ((K - (b - c)) / (-δ))
    rw [le_div_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ (by linarith)] at h2
    push_cast
    set t := (⌊(K - (b - c)) / (-δ)⌋₊ : ℝ)
    have e : c + (n : ℝ) * (t + 1) * θ - (p * (t + 1) - K) = c + (t + 1) * δ + K := by
      rw [hδ]; ring
    rw [e]
    constructor <;> nlinarith
  · obtain ⟨K, hK⟩ := exists_int_gt (c - a)
    have hr : 0 < (K - (c - a)) / δ := div_pos (by linarith) hpos
    refine ⟨n * (⌊(K - (c - a)) / δ⌋₊ + 1), Nat.mul_pos hn (by omega),
      p * (⌊(K - (c - a)) / δ⌋₊ + 1) + K, ?_⟩
    have h1 := Nat.floor_le hr.le
    have h2 := Nat.lt_floor_add_one ((K - (c - a)) / δ)
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    push_cast
    set t := (⌊(K - (c - a)) / δ⌋₊ : ℝ)
    have e : c + (n : ℝ) * (t + 1) * θ - (p * (t + 1) + K) = c + (t + 1) * δ - K := by
      rw [hδ]; ring
    rw [e]
    constructor <;> nlinarith

/-- Simultaneous approximation with a positive error in the first coordinate. -/
lemma simul_pos {α : ℝ} (hα : Irrational α) (β ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ p q : ℤ, 0 < n * α - p ∧ n * α - p < ε ∧ |n * β - q| < ε := by
  obtain ⟨n, hn, p, q, hp, hq⟩ := simul α β (min ε 1 / 2) (by positivity)
  have hm1 := min_le_left ε 1
  have hm2 := min_le_right ε 1
  have hne := irr_ne hα hn p
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨M, hM, r, s, hr, hs⟩ := simul (n * α - p) (n * β - q)
      (min (min ε 1 / 2) (-(n * α - p))) (lt_min (by positivity) (by linarith))
    have hr1 := lt_of_lt_of_le hr (min_le_left _ _)
    have hr2 := lt_of_lt_of_le hr (min_le_right _ _)
    have hs1 := lt_of_lt_of_le hs (min_le_left _ _)
    rw [abs_lt] at hp hq hr1 hr2 hs1
    have hM2 : 2 ≤ M := by
      by_contra hcon
      have hM1 : M = 1 := by omega
      subst hM1
      push_cast at hr1 hr2
      -- `r` is an integer strictly between `-1` and `0`
      have r1 : (r : ℝ) < 0 := by linarith [hr2.1]
      have r2 : (-1 : ℝ) < r := by linarith [hr2.2, hp.1]
      have r1' : r < 0 := by exact_mod_cast r1
      have r2' : -1 < r := by exact_mod_cast r2
      omega
    refine ⟨n * (M - 1), Nat.mul_pos hn (by omega), p * (M - 1) + r, q * (M - 1) + s, ?_, ?_, ?_⟩
    all_goals
      push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
    · linarith [hr2.1]
    · linarith [hr1.2]
    · rw [abs_lt]; constructor <;> linarith [hs1.1, hs1.2]
  · rw [abs_lt] at hp
    exact ⟨n, hn, p, q, hpos, by linarith, by linarith⟩

/-- One step of the walk that jumps from at most `k - 1` to above `k`: the second coordinate wraps
around and the first does not, so the new point is close to `(k/α, 0)`. -/
lemma jump {α ε η k v u v' u' d1 d2 : ℝ} {w1 w2 : ℤ} (h1α : 1 < α) (hη1 : 3 * η ≤ ε)
    (hη2 : (α + 1) * η ≤ 1 / 2) (hη0 : 0 < η) (hd1 : 0 < d1) (hd1' : d1 < η) (hd2 : -η < d2)
    (hd2' : d2 < η) (v0 : 0 ≤ v) (_v1 : v < 1) (_u0 : 0 ≤ u) (u1 : u < 1) (_v0' : 0 ≤ v')
    (v1' : v' < 1) (u0' : 0 ≤ u') (_u1' : u' < 1) (ev : v' = v + d1 - w1) (eu : u' = u + d2 - w2)
    (ha : α * v - u ≤ k - 1) (hb : k < α * v' - u') :
    0 < v' - k / α ∧ v' - k / α < ε ∧ 0 ≤ u' ∧ u' < ε := by
  have hα0 : 0 < α := by linarith
  have hαη : α * d1 ≤ α * η := by gcongr
  have hη3 : α * η + η ≤ 1 / 2 := by linarith
  have e0 : α * v' = α * v + α * d1 - α * w1 := by rw [ev]; ring
  have hw1 : 0 ≤ w1 := by
    by_contra h
    have : (w1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : w1 ≤ -1)
    linarith
  have hη4 : 0 < α * η := by positivity
  have hw2 : w2 ≤ 1 := by
    by_contra h
    have : (2 : ℝ) ≤ w2 := by exact_mod_cast (by omega : 2 ≤ w2)
    linarith
  have hw2' : (w2 : ℝ) ≤ 1 := by exact_mod_cast hw2
  have hw10 : w1 = 0 := by
    by_contra h
    have h1 : (1 : ℝ) ≤ w1 := by exact_mod_cast (by omega : 1 ≤ w1)
    have h2 : α * 1 ≤ α * w1 := by gcongr
    linarith
  have hw21 : w2 = 1 := by
    by_contra h
    have h1 : (w2 : ℝ) ≤ 0 := by exact_mod_cast (by omega : w2 ≤ 0)
    rw [hw10] at e0
    push_cast at e0
    linarith
  subst hw10 hw21
  push_cast at ev eu e0
  have e3 : v' - k / α = (α * v' - k) / α := by field_simp
  have hηα : η ≤ α * η := by nlinarith
  refine ⟨?_, ?_, u0', by linarith⟩
  · rw [e3]; apply div_pos _ hα0; linarith
  · rw [e3, div_lt_iff₀ hα0]
    have : α * (3 * η) ≤ α * ε := by gcongr
    linarith

/-- If `f_α` misses `k`, then the orbit `(α n, α² n)` comes arbitrarily close to `(k/α, 0)`
modulo `1`. -/
lemma near {α : ℝ} (hα : Irrational α) (h1α : 1 < α) (k : ℤ) (hk1 : 1 ≤ k) (hkα : (k : ℝ) < α)
    (hmiss : ∀ n : ℕ, 1 ≤ n → f α n ≠ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ p q : ℤ, |n * α - p - k / α| < ε ∧ |n * α ^ 2 - q| < ε := by
  have hα0 : 0 < α := by linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set η := min (ε / 3) (1 / (2 * (α + 1))) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 : 3 * η ≤ ε := by linarith [min_le_left (ε / 3) (1 / (2 * (α + 1)))]
  have hη2 : (α + 1) * η ≤ 1 / 2 := by
    have := min_le_right (ε / 3) (1 / (2 * (α + 1)))
    calc (α + 1) * η ≤ (α + 1) * (1 / (2 * (α + 1))) := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨n, hn, p, q, hp0, hp1, hq⟩ := simul_pos hα (α ^ 2) η hη0
  rw [abs_lt] at hq
  -- the start of the walk
  have hstart : f α (n * 1) ≤ k - 1 := by
    have hle : f α (n * 1) ≤ k := by
      rw [f_le_iff]
      have e : Int.fract (α * ((n * 1 : ℕ) : ℝ)) = n * α - p := by
        rw [Int.fract_eq_iff]
        exact ⟨hp0.le, by nlinarith, p, by push_cast; ring⟩
      rw [e]
      have := Int.fract_nonneg (α ^ 2 * ((n * 1 : ℕ) : ℝ))
      nlinarith
    have := hmiss (n * 1) (by omega)
    omega
  -- the end of the walk
  obtain ⟨J, hJ, m, hm1, hm2⟩ := dens (hα.natCast_mul (by omega : n ≠ 0)) 0 (k / α) 1
    ((div_lt_one hα0).2 hkα)
  have hend : ¬ f α (n * J) ≤ k - 1 := by
    rw [f_le_iff]
    have hkpos : 0 < (k : ℝ) / α := by positivity
    have e : Int.fract (α * ((n * J : ℕ) : ℝ)) = 0 + J * (n * α) - m := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, hm2, m, by push_cast; ring⟩
    rw [e]
    have := Int.fract_lt_one (α ^ 2 * ((n * J : ℕ) : ℝ))
    rw [div_lt_iff₀ hα0] at hm1
    push_cast at this ⊢
    intro h
    linarith
  -- the jump
  obtain ⟨j, hj, hja, hjb⟩ : ∃ j : ℕ, 1 ≤ j ∧ f α (n * j) ≤ k - 1 ∧ ¬ f α (n * (j + 1)) ≤ k - 1 := by
    by_contra hcon
    push Not at hcon
    exact hend (Nat.le_induction hstart (fun j hj h => hcon j hj h) J hJ)
  have hjb' : ¬ f α (n * (j + 1)) ≤ k := by
    have := hmiss (n * (j + 1)) (Nat.mul_pos hn (by omega))
    omega
  rw [f_le_iff] at hja hjb'
  push_cast at hja hjb'
  have v0 := Int.fract_nonneg (α * ((n : ℝ) * j))
  have v1 := Int.fract_lt_one (α * ((n : ℝ) * j))
  have u0 := Int.fract_nonneg (α ^ 2 * ((n : ℝ) * j))
  have u1 := Int.fract_lt_one (α ^ 2 * ((n : ℝ) * j))
  have v0' := Int.fract_nonneg (α * ((n : ℝ) * (j + 1)))
  have v1' := Int.fract_lt_one (α * ((n : ℝ) * (j + 1)))
  have u0' := Int.fract_nonneg (α ^ 2 * ((n : ℝ) * (j + 1)))
  have u1' := Int.fract_lt_one (α ^ 2 * ((n : ℝ) * (j + 1)))
  have ev : Int.fract (α * ((n : ℝ) * (j + 1))) = Int.fract (α * ((n : ℝ) * j)) + (n * α - p)
      - ((⌊α * ((n : ℝ) * (j + 1))⌋ - ⌊α * ((n : ℝ) * j)⌋ - p : ℤ) : ℝ) := by
    simp only [Int.fract]; push_cast; ring
  have eu : Int.fract (α ^ 2 * ((n : ℝ) * (j + 1))) = Int.fract (α ^ 2 * ((n : ℝ) * j))
      + (n * α ^ 2 - q)
      - ((⌊α ^ 2 * ((n : ℝ) * (j + 1))⌋ - ⌊α ^ 2 * ((n : ℝ) * j)⌋ - q : ℤ) : ℝ) := by
    simp only [Int.fract]; push_cast; ring
  generalize ⌊α * ((n : ℝ) * (j + 1))⌋ - ⌊α * ((n : ℝ) * j)⌋ - p = w1 at ev
  generalize ⌊α ^ 2 * ((n : ℝ) * (j + 1))⌋ - ⌊α ^ 2 * ((n : ℝ) * j)⌋ - q = w2 at eu
  obtain ⟨a1, a2, a3, a4⟩ := jump h1α hη1 hη2 hη0 hp0 hp1 hq.1 hq.2 v0 v1 u0 u1 v0' v1' u0'
    u1' ev eu hja (not_le.1 hjb')
  refine ⟨n * (j + 1), Nat.mul_pos hn (by omega), ⌊α * ((n : ℝ) * (j + 1))⌋,
    ⌊α ^ 2 * ((n : ℝ) * (j + 1))⌋, ?_, ?_⟩
  · have e : ((n * (j + 1) : ℕ) : ℝ) * α - ⌊α * ((n : ℝ) * (j + 1))⌋
        = Int.fract (α * ((n : ℝ) * (j + 1))) := by
      simp only [Int.fract]; push_cast; ring
    rw [e]
    rw [abs_lt]; constructor <;> linarith
  · have e : ((n * (j + 1) : ℕ) : ℝ) * α ^ 2 - ⌊α ^ 2 * ((n : ℝ) * (j + 1))⌋
        = Int.fract (α ^ 2 * ((n : ℝ) * (j + 1))) := by
      simp only [Int.fract]; push_cast; ring
    rw [e, abs_lt]
    constructor <;> linarith

/-- The conjecture for a single `k`. -/
lemma main {α : ℝ} (hα : Irrational α) (h1α : 1 < α) (k : ℤ) (hk1 : 1 ≤ k) (hkα : (k : ℝ) < α) :
    ∃ n : ℕ, 1 ≤ n ∧ f α n = k := by
  by_contra hcon
  push Not at hcon
  have hα0 : 0 < α := by linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hu0 := Int.fract_nonneg (α ^ 2)
  have hu1 := Int.fract_lt_one (α ^ 2)
  have eu : α ^ 2 = ⌊α ^ 2⌋ + Int.fract (α ^ 2) := (Int.floor_add_fract _).symm
  set u := Int.fract (α ^ 2)
  set A := ⌊α ^ 2⌋
  rcases hu0.eq_or_lt with h0 | hpos
  · -- `α²` is an integer
    obtain ⟨j, hj, m, h1, h2⟩ := dens hα 0 ((k - 1) / α) (k / α) (by gcongr; linarith)
    have hm0 : 0 ≤ ((k : ℝ) - 1) / α := div_nonneg (by linarith) hα0.le
    have hm1 : (k : ℝ) / α < 1 := (div_lt_one hα0).2 hkα
    refine hcon j hj (f_eq_of α j k m (A * j) (0 + j * α - m) 0 (by ring) ?_ (by linarith)
      (by linarith) le_rfl one_pos ?_ ?_)
    · rw [eu, ← h0]; push_cast; ring
    · rw [div_lt_iff₀ hα0] at h1; linarith
    · rw [lt_div_iff₀ hα0] at h2; linarith
  · have hirr : Irrational ((k : ℝ) / α) := hα.intCast_div (by omega)
    obtain ⟨j, hj, m, h1, h2⟩ := dens hirr α ((k - 1 + u) / α) (min 1 ((k + u) / α)) (by
      apply lt_min
      · rw [div_lt_one hα0]; linarith
      · gcongr; linarith)
    rw [lt_min_iff] at h2
    obtain ⟨h2, h3⟩ := h2
    have h0 : 0 < ((k : ℝ) - 1 + u) / α := div_pos (by linarith) hα0
    set x := α + j * ((k : ℝ) / α) - m with hx
    have hx0 : 0 < x := lt_trans h0 h1
    rw [div_lt_iff₀ hα0] at h1
    rw [lt_div_iff₀ hα0] at h3
    obtain ⟨μ, hμ0, m1, m2, m3, m4, m5, m6⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ x ∧ μ ≤ 1 - x ∧ μ ≤ u ∧
        μ ≤ 1 - u ∧ μ ≤ α * x - u - (k - 1) ∧ μ ≤ k - (α * x - u) := by
      refine ⟨min x (min (1 - x) (min u (min (1 - u) (min (α * x - u - (k - 1))
        (k - (α * x - u)))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lt_min_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      all_goals simp
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    obtain ⟨n, hn, p, q, hp, hq⟩ := near hα h1α k hk1 hkα hcon (μ / ((α + 1) * j)) (by positivity)
    set d1 := (n : ℝ) * α - p - k / α with hd1
    set d2 := (n : ℝ) * α ^ 2 - q with hd2
    rw [lt_div_iff₀ (by positivity)] at hp hq
    have b1 : (α + 1) * |j * d1| < μ := by
      rw [abs_mul, Nat.abs_cast]; linarith
    have b2 : (α + 1) * |j * d2| < μ := by
      rw [abs_mul, Nat.abs_cast]; linarith
    set e1 := (j : ℝ) * d1 with he1
    set e2 := (j : ℝ) * d2 with he2
    have c1 := abs_nonneg e1
    have c2 := abs_nonneg e2
    have c3 := le_abs_self e1
    have c4 := neg_abs_le e1
    have c5 := le_abs_self e2
    have c6 := neg_abs_le e2
    have c7 : 0 ≤ α * |e1| := by positivity
    have c8 : 0 ≤ α * |e2| := by positivity
    -- the total error
    have key : α * |e1| + |e2| < μ := by
      rcases le_total |e1| |e2| with h | h
      · have : α * |e1| ≤ α * |e2| := by gcongr
        linarith
      · linarith
    have k1 : α * e1 ≤ α * |e1| := by gcongr
    have k2 : -(α * |e1|) ≤ α * e1 := by nlinarith
    refine hcon (1 + n * j) (by omega) (f_eq_of α (1 + n * j) k (j * p + m) (A + j * q) (x + e1)
      (u + e2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · push_cast; rw [he1, hd1, hx]; ring
    · push_cast; rw [he2, hd2]; linear_combination eu
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [mul_add]; linarith
    · rw [mul_add]; linarith

theorem solution : Statement := by
  intro α hα hirr k hk
  obtain ⟨hk1, hk2⟩ := hk
  have h1 : (k : ℝ) ≤ α := Int.le_floor.1 hk2
  have h2 : (k : ℝ) < α := lt_of_le_of_ne h1 (fun h => hirr.ne_int k h.symm)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨n, hn, hf⟩ := main hirr (by linarith) k hk1 h2
  exact ⟨n, hn, hf⟩

end Swarm
