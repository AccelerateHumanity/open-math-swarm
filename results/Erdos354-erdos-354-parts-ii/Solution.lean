import FormalConjectures.ErdosProblems.«354»

/-!
Erdős Problem 354, part (ii), exactly as stated in Formal Conjectures: there is `γ ∈ (1, 2)` such
that for all `α, β > 0` with `α / β` irrational, the sequence obtained by interleaving
`⌊γ ^ n * α⌋` and `⌊γ ^ n * β⌋` is complete.

The golden ratio works, and it works for all `α, β > 0`.  Write `F g a n = ⌊g ^ n * a⌋`, where
`g ^ 2 = g + 1`.  Then `F g a (n + 2) = F g a (n + 1) + F g a n + ε` with `ε ∈ {0, 1}`.

* `ε = 1` infinitely often.  Otherwise the fractional parts of `g ^ n * a` would eventually be a
  bounded nonnegative solution of the Fibonacci recurrence, hence zero, and `g` would be rational.
* An index with `ε = 1` gives two sums of terms of the `α`-sequence, `F (n + 2)` and
  `F (n + 1) + F n`, that differ by one.  So `K` disjoint triples give a run `S, S + 1, …, S + K`.
* `F g β (n + 2) ≤ F g β (n + 1) + F g β n + 1`, so the terms of the `β`-sequence extend the run
  `0, 1, …, K` to all natural numbers once `K ≥ F g β 0` and `K ≥ F g β 1`.
-/

namespace Swarm

open Finset

/-- The floor sequence `⌊g ^ n * a⌋`. -/
noncomputable def F (g a : ℝ) (n : ℕ) : ℤ := ⌊g ^ n * a⌋

theorem pow_rec {g : ℝ} (hg : g ^ 2 = g + 1) (a : ℝ) (n : ℕ) :
    g ^ (n + 2) * a = g ^ (n + 1) * a + g ^ n * a := by
  have h : g ^ (n + 2) = g ^ n * g ^ 2 := pow_add g n 2
  rw [h, hg]
  ring

theorem F_lower {g : ℝ} (hg : g ^ 2 = g + 1) (a : ℝ) (n : ℕ) :
    F g a (n + 1) + F g a n ≤ F g a (n + 2) := by
  unfold F
  rw [pow_rec hg]
  exact Int.le_floor_add _ _

theorem F_upper {g : ℝ} (hg : g ^ 2 = g + 1) (a : ℝ) (n : ℕ) :
    F g a (n + 2) ≤ F g a (n + 1) + F g a n + 1 := by
  unfold F
  rw [pow_rec hg]
  have h := Int.le_floor_add_floor (g ^ (n + 1) * a) (g ^ n * a)
  linarith

theorem F_nonneg {g a : ℝ} (hg : 0 < g) (ha : 0 < a) (n : ℕ) : 0 ≤ F g a n := by
  unfold F
  exact Int.floor_nonneg.2 (mul_nonneg (pow_nonneg hg.le n) ha.le)

theorem F_unbounded {g a : ℝ} (hg : 1 < g) (ha : 0 < a) (m : ℤ) : ∃ n, m ≤ F g a n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((m : ℝ) / a) hg
  rw [div_lt_iff₀ ha] at hn
  refine ⟨n, ?_⟩
  unfold F
  exact Int.le_floor.2 hn.le

/-- A nonnegative solution of the Fibonacci recurrence that stays below `1` vanishes at `1`. -/
theorem fib_bounded (u : ℕ → ℝ) (h0 : ∀ k, 0 ≤ u k) (h1 : ∀ k, u k < 1)
    (hr : ∀ k, u (k + 2) = u (k + 1) + u k) : u 1 = 0 := by
  have hm : ∀ k, u 1 ≤ u (k + 1) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have e : u (k + 1 + 1) = u (k + 1) + u k := hr k
      rw [e]
      linarith [h0 k]
  have hl : ∀ k : ℕ, (k : ℝ) * u 1 ≤ u (k + 2) := by
    intro k
    induction k with
    | zero => simpa using h0 2
    | succ k ih =>
      have e : u (k + 1 + 2) = u (k + 2) + u (k + 1) := hr (k + 1)
      rw [e]
      push_cast
      linarith [hm k]
  by_contra hne
  have hpos : 0 < u 1 := lt_of_le_of_ne (h0 1) (Ne.symm hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / u 1)
  have h7 : 1 < (k : ℝ) * u 1 := by
    rwa [div_lt_iff₀ hpos] at hk
  linarith [hl k, h1 (k + 2)]

/-- The carry `F (n + 2) - F (n + 1) - F n` equals `1` for arbitrarily large `n`. -/
theorem exists_carry {g a : ℝ} (hg : g ^ 2 = g + 1) (hg0 : 0 < g) (hirr : Irrational g)
    (ha : 0 < a) (N : ℕ) :
    ∃ n, N ≤ n ∧ F g a (n + 2) = F g a (n + 1) + F g a n + 1 := by
  by_contra hcon
  have hrec : ∀ n, N ≤ n → F g a (n + 2) = F g a (n + 1) + F g a n := by
    intro n hn
    have h1 : ¬ F g a (n + 2) = F g a (n + 1) + F g a n + 1 := fun h => hcon ⟨n, hn, h⟩
    have h2 := F_lower hg a n
    have h3 := F_upper hg a n
    omega
  have hfr : ∀ n, N ≤ n → Int.fract (g ^ (n + 2) * a)
      = Int.fract (g ^ (n + 1) * a) + Int.fract (g ^ n * a) := by
    intro n hn
    have h1 : ((F g a (n + 2) : ℤ) : ℝ) = ((F g a (n + 1) : ℤ) : ℝ) + ((F g a n : ℤ) : ℝ) := by
      exact_mod_cast hrec n hn
    have h2 := pow_rec hg a n
    unfold F at h1
    unfold Int.fract
    linarith
  have e1 : Int.fract (g ^ (N + 1) * a) = 0 :=
    fib_bounded (fun k => Int.fract (g ^ (N + k) * a))
      (fun k => Int.fract_nonneg _) (fun k => Int.fract_lt_one _)
      (fun k => hfr (N + k) (by omega))
  have e2 : Int.fract (g ^ (N + 2) * a) = 0 :=
    fib_bounded (fun k => Int.fract (g ^ (N + 1 + k) * a))
      (fun k => Int.fract_nonneg _) (fun k => Int.fract_lt_one _)
      (fun k => hfr (N + 1 + k) (by omega))
  have i1 : g ^ (N + 1) * a = ((F g a (N + 1) : ℤ) : ℝ) := by
    have h := Int.self_sub_floor (g ^ (N + 1) * a)
    rw [e1] at h
    unfold F
    linarith
  have i2 : g ^ (N + 2) * a = ((F g a (N + 2) : ℤ) : ℝ) := by
    have h := Int.self_sub_floor (g ^ (N + 2) * a)
    rw [e2] at h
    unfold F
    linarith
  have hpos : 0 < g ^ (N + 1) * a := mul_pos (pow_pos hg0 _) ha
  apply hirr
  refine ⟨(F g a (N + 2) : ℚ) / (F g a (N + 1) : ℚ), ?_⟩
  push_cast
  rw [← i1, ← i2, div_eq_iff hpos.ne']
  ring

/-- `K` disjoint triples with carry `1` give a run of `K + 1` consecutive subset sums. -/
theorem exists_run (A : ℕ → ℤ) (hA : ∀ N, ∃ n, N ≤ n ∧ A (n + 2) = A (n + 1) + A n + 1) (K : ℕ) :
    ∃ (S : ℤ) (M : ℕ), ∀ j : ℕ, j ≤ K →
      ∃ B : Finset ℕ, (∀ i ∈ B, i < M) ∧ ∑ i ∈ B, A i = S + j := by
  induction K with
  | zero =>
    refine ⟨0, 0, fun j hj => ⟨∅, by simp, ?_⟩⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ K ih =>
    obtain ⟨S, M, h⟩ := ih
    obtain ⟨n, hn, hc⟩ := hA M
    refine ⟨S + (A (n + 1) + A n), n + 3, fun j hj => ?_⟩
    rcases Nat.lt_or_ge K j with hlt | hle
    · have hj' : j = K + 1 := by omega
      subst hj'
      obtain ⟨B, hB, hs⟩ := h K le_rfl
      have hnB : n + 2 ∉ B := fun hmem => by
        have := hB _ hmem
        omega
      refine ⟨insert (n + 2) B, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with hi | hi
        · omega
        · have := hB i hi
          omega
      · rw [Finset.sum_insert hnB, hs, hc]
        push_cast
        ring
    · obtain ⟨B, hB, hs⟩ := h j hle
      have h1 : n + 1 ∉ B := fun hmem => by
        have := hB _ hmem
        omega
      have h2 : n ∉ insert (n + 1) B := by
        intro hmem
        rcases Finset.mem_insert.1 hmem with hi | hi
        · omega
        · have := hB _ hi
          omega
      refine ⟨insert n (insert (n + 1) B), ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with hi | hi
        · omega
        · rcases Finset.mem_insert.1 hi with hi | hi
          · omega
          · have := hB i hi
            omega
      · rw [Finset.sum_insert h2, Finset.sum_insert h1, hs]
        ring

/-- A sequence with `b (n + 2) ≤ b (n + 1) + b n + 1` extends the run `0, …, K`. -/
theorem fill (b : ℕ → ℤ) (K : ℕ) (hb : ∀ n, 0 ≤ b n) (h0 : b 0 ≤ K) (h1 : b 1 ≤ K)
    (hr : ∀ n, b (n + 2) ≤ b (n + 1) + b n + 1) :
    ∀ (n : ℕ) (m : ℤ), 0 ≤ m → m ≤ K + ∑ i ∈ range n, b i →
      ∃ (j : ℕ) (C : Finset ℕ), j ≤ K ∧ (∀ i ∈ C, i < n) ∧ m = j + ∑ i ∈ C, b i := by
  have hK : (0 : ℤ) ≤ K := Int.natCast_nonneg K
  have hstep : ∀ n, b n ≤ K + ∑ i ∈ range n, b i + 1 := by
    intro n
    match n with
    | 0 =>
      rw [Finset.range_zero, Finset.sum_empty]
      linarith
    | 1 =>
      rw [Finset.sum_range_one]
      linarith [hb 0]
    | k + 2 =>
      have e : ∑ i ∈ range (k + 2), b i = ∑ i ∈ range k, b i + b k + b (k + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs : 0 ≤ ∑ i ∈ range k, b i := Finset.sum_nonneg (fun i _ => hb i)
      rw [e]
      linarith [hr k]
  intro n
  induction n with
  | zero =>
    intro m hm0 hm
    rw [Finset.range_zero, Finset.sum_empty, add_zero] at hm
    refine ⟨m.toNat, ∅, by omega, by simp, ?_⟩
    rw [Finset.sum_empty, add_zero, Int.toNat_of_nonneg hm0]
  | succ n ih =>
    intro m hm0 hm
    rw [Finset.sum_range_succ] at hm
    rcases le_or_gt m (K + ∑ i ∈ range n, b i) with h | h
    · obtain ⟨j, C, hj, hC, he⟩ := ih m hm0 h
      exact ⟨j, C, hj, fun i hi => Nat.lt_succ_of_lt (hC i hi), he⟩
    · have h2 := hstep n
      obtain ⟨j, C, hj, hC, he⟩ := ih (m - b n) (by linarith) (by linarith)
      have hnC : n ∉ C := fun hmem => lt_irrefl _ (hC n hmem)
      refine ⟨j, insert n C, hj, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with hi | hi
        · omega
        · have := hC i hi
          omega
      · rw [Finset.sum_insert hnC]
        linarith

theorem interleave_even (α β γ : ℝ) (i : ℕ) :
    Erdos354.FloorMultiples.interleave α β γ (2 * i) = F γ α i := by
  have h1 : 2 * i % 2 = 0 := by omega
  have h2 : 2 * i / 2 = i := by omega
  unfold Erdos354.FloorMultiples.interleave Erdos354.FloorMultiples F
  rw [if_pos h1, h2]

theorem interleave_odd (α β γ : ℝ) (i : ℕ) :
    Erdos354.FloorMultiples.interleave α β γ (2 * i + 1) = F γ β i := by
  have h1 : ¬ (2 * i + 1) % 2 = 0 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  unfold Erdos354.FloorMultiples.interleave Erdos354.FloorMultiples F
  rw [if_neg h1, h2]

/-- For `g ^ 2 = g + 1`, `g > 1`, the interleaved sequence is complete for all `α, β > 0`. -/
theorem complete_of_sq_eq {g : ℝ} (hg : g ^ 2 = g + 1) (hg1 : 1 < g) (hirr : Irrational g)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsAddCompleteNatSeq' (Erdos354.FloorMultiples.interleave α β g) := by
  have hg0 : 0 < g := lt_trans one_pos hg1
  have hb0 := F_nonneg hg0 hβ 0
  have hb1 := F_nonneg hg0 hβ 1
  obtain ⟨S, M, hrun⟩ := exists_run (F g α) (exists_carry hg hg0 hirr hα)
    ((F g β 0).toNat + (F g β 1).toNat)
  refine Filter.eventually_atTop.2 ⟨S, fun k hk => ?_⟩
  obtain ⟨n, hn⟩ := F_unbounded hg1 hβ (k - S)
  have hsum : k - S ≤ (((F g β 0).toNat + (F g β 1).toNat : ℕ) : ℤ)
      + ∑ i ∈ range (n + 1), F g β i := by
    rw [Finset.sum_range_succ]
    have hs : 0 ≤ ∑ i ∈ range n, F g β i := Finset.sum_nonneg (fun i _ => F_nonneg hg0 hβ i)
    have hK : (0 : ℤ) ≤ (((F g β 0).toNat + (F g β 1).toNat : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith
  obtain ⟨j, C, hj, _, he⟩ := fill (F g β) ((F g β 0).toNat + (F g β 1).toNat)
    (F_nonneg hg0 hβ) (by omega) (by omega) (F_upper hg β) (n + 1) (k - S) (by linarith) hsum
  obtain ⟨B, _, hs⟩ := hrun j hj
  have hdisj : Disjoint (B.image (fun i => 2 * i)) (C.image (fun i => 2 * i + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hx
    obtain ⟨i', _, hi'⟩ := Finset.mem_image.1 hy
    have hi2 : 2 * i = x := hi
    have hi3 : 2 * i' + 1 = x := hi'
    omega
  have inj1 : Set.InjOn (fun i : ℕ => 2 * i) (B : Set ℕ) := by
    intro x _ y _ h
    have h' : 2 * x = 2 * y := h
    omega
  have inj2 : Set.InjOn (fun i : ℕ => 2 * i + 1) (C : Set ℕ) := by
    intro x _ y _ h
    have h' : 2 * x + 1 = 2 * y + 1 := h
    omega
  refine ⟨B.image (fun i => 2 * i) ∪ C.image (fun i => 2 * i + 1), ?_⟩
  rw [Finset.sum_union hdisj, Finset.sum_image inj1, Finset.sum_image inj2]
  simp only [interleave_even, interleave_odd]
  linarith

theorem solution : type_of% @Erdos354.erdos_354.parts.ii := by
  refine ⟨Real.goldenRatio, ⟨Real.one_lt_goldenRatio, Real.goldenRatio_lt_two⟩, ?_⟩
  intro α hα β hβ _
  exact complete_of_sq_eq Real.goldenRatio_sq Real.one_lt_goldenRatio
    Real.goldenRatio_irrational hα hβ

end Swarm
