import Mathlib

namespace Swarm

open Finset Classical

/-- The modified total sigma-irregularity `σ_t^p(G)`: the sum of `|d(u) - d(v)|^p` over all
unordered pairs `{u, v}` of distinct vertices (each pair is listed once, as `u < v`). -/
noncomputable def sigmaT {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
    |(G.degree q.1 : ℝ) - (G.degree q.2 : ℝ)| ^ p

/-- A graph on `n` vertices is antiregular if its vertices have exactly `n - 1` distinct
degrees (so exactly one degree is repeated, once). -/
def IsAntiregular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (univ.image (fun v => G.degree v)).card = n - 1

/-- For exponent `p`, the maximum of `σ_t^p` over all graphs on `n` vertices is achieved by
antiregular graphs: such graphs exist, and each of them attains the maximum. -/
def MaximizedByAntiregular (n : ℕ) (p : ℝ) : Prop :=
  (∃ A : SimpleGraph (Fin n), IsAntiregular A) ∧
  ∀ A : SimpleGraph (Fin n), IsAntiregular A →
    ∀ G : SimpleGraph (Fin n), sigmaT p G ≤ sigmaT p A

/-- Problems 5 and 6 of Knor, Skrekovski, Filipovski, Dimitrov, "Extremizing antiregular graphs
by modifying total sigma-irregularity" (arXiv:2411.01530), both answered affirmatively.
The paper takes `n ≥ 4`.
Problem 5: for `f(n) = 1/n`, the maximum of `σ_t^{f(n)}` is achieved by antiregular graphs.
Problem 6: the same for `f(n) = c`, for every real constant `c` in `(0, 1)`. -/
def Statement : Prop :=
  (∀ n : ℕ, 4 ≤ n → MaximizedByAntiregular n (1 / (n : ℝ))) ∧
  (∀ c : ℝ, 0 < c → c < 1 → ∀ n : ℕ, 4 ≤ n → MaximizedByAntiregular n c)

/-- Increments of `k ↦ k^c` decrease. -/
lemma incr_antitone {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) ^ c - ((k + 1 : ℕ) : ℝ) ^ c ≤ ((k + 1 : ℕ) : ℝ) ^ c - (k : ℝ) ^ c := by
  have h := (Real.concaveOn_rpow h0.le h1.le).2
    (show (k : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.2 (by positivity))
    (show (k : ℝ) + 2 ∈ Set.Ici 0 from Set.mem_Ici.2 (by positivity))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : (1 / 2 : ℝ) * k + 1 / 2 * (k + 2) = k + 1 := by ring
  rw [e] at h
  push_cast
  linarith

/-- The tangent line at `m, m + 1` lies above a discretely concave function. -/
lemma tangent (f : ℕ → ℝ) (hf : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (m k : ℕ) :
    f k ≤ f m + (f (m + 1) - f m) * ((k : ℝ) - m) := by
  have anti : Antitone (fun k => f (k + 1) - f k) := antitone_nat_of_succ_le hf
  rcases le_total m k with h | h
  · induction k, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have := anti hk
      simp only at this
      push_cast
      nlinarith
  · induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ k hk ih =>
      have := anti hk.le
      simp only at this
      push_cast at ih
      nlinarith

/-- Two disjoint vertex sets of the same size `k`: the degree sums differ by at most
`k (n - k - 1)`. -/
lemma degree_gap {n : ℕ} (G : SimpleGraph (Fin n)) (P Q : Finset (Fin n)) (hd : Disjoint P Q)
    (k : ℕ) (hP : P.card = k) (hQ : Q.card = k) :
    (∑ v ∈ P, (G.degree v : ℝ)) - ∑ v ∈ Q, (G.degree v : ℝ) ≤ (k : ℝ) * ((n : ℝ) - k - 1) := by
  have h1 : ∀ v ∈ P, (G.degree v : ℝ) ≤
      ((n : ℝ) - k - 1) + ∑ u ∈ Q, (if G.Adj v u then (1 : ℝ) else 0) := by
    intro v hv
    have hvQ : v ∉ Q := Finset.disjoint_left.1 hd hv
    have hsub : G.neighborFinset v ⊆ (univ \ (insert v Q)) ∪ Q.filter (fun u => G.Adj v u) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have : u ≠ v := hu.ne'
      by_cases hq : u ∈ Q <;> simp [hq, hu, this]
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hi : (insert v Q).card = k + 1 := by rw [card_insert_of_notMem hvQ, hQ]
    have hs : (univ \ (insert v Q)).card + (k + 1) = n := by
      have := card_sdiff_add_card_eq_card (subset_univ (insert v Q))
      rw [hi] at this
      simpa using this
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hs' : ((univ \ (insert v Q)).card : ℝ) + (k + 1) = n := by exact_mod_cast hs
    have hc' : (G.degree v : ℝ) ≤ (univ \ (insert v Q)).card
      + (Q.filter (fun u => G.Adj v u)).card := by exact_mod_cast hc
    rw [Finset.sum_boole]
    linarith
  have h2 : ∀ u ∈ Q, ∑ v ∈ P, (if G.Adj v u then (1 : ℝ) else 0) ≤ (G.degree u : ℝ) := by
    intro u _
    rw [Finset.sum_boole]
    have : P.filter (fun v => G.Adj v u) ⊆ G.neighborFinset u := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset]
      exact (mem_filter.1 hv).2.symm
    have := card_le_card this
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    exact_mod_cast this
  have h3 := sum_le_sum h1
  have h4 := sum_le_sum h2
  rw [sum_add_distrib, sum_const, hP, nsmul_eq_mul, sum_comm] at h3
  linarith

/-- Regrouping a sum over pairs `i < j` by the difference `j - i`. -/
lemma regroup (n : ℕ) (l z : ℕ → ℝ) :
    ∑ j ∈ range n, ∑ i ∈ range j, l (j - i) * (z j - z i) =
      ∑ m ∈ range n, l m * ∑ i ∈ range (n - m), (z (i + m) - z i) := by
  have e : ∀ j ∈ range n, ∑ i ∈ range j, l (j - i) * (z j - z i)
      = ∑ i ∈ range (j + 1), l (j - i) * (z j - z i) := by
    intro j _
    rw [sum_range_succ]; simp
  rw [sum_congr rfl e]
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1 - p.2, p.2⟩) (fun p => ⟨p.2 + p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
  · rintro ⟨j, i⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
  · rintro ⟨j, i⟩ h
    simp only [mem_sigma, mem_range] at h
    have : i + (j - i) = j := by omega
    simp [this]
  · rintro ⟨j, i⟩ h; simp
  · rintro ⟨j, i⟩ h
    simp only [mem_sigma, mem_range] at h
    have : i + (j - i) = j := by omega
    simp [this]

/-- The sum of `z (i + m) - z i` is top block minus bottom block, of size `min m (n - m)`. -/
lemma shift_sum (n m : ℕ) (hm : m ≤ n) (z : ℕ → ℝ) :
    ∑ i ∈ range (n - m), (z (i + m) - z i) =
      ∑ i ∈ range (min m (n - m)), (z (n - 1 - i) - z i) := by
  have key : ∀ a b : ℕ, a ≤ n → b ≤ n → a + b = n →
      ∑ i ∈ range a, z (i + b) = ∑ i ∈ range a, z (n - 1 - i) := by
    intro a b ha hb hab
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    congr 1; omega
  rcases le_total (n - m) m with h | h
  · rw [min_eq_right h, sum_sub_distrib, sum_sub_distrib, key (n - m) m (by omega) hm (by omega)]
  · rw [min_eq_left h, sum_sub_distrib, sum_sub_distrib]
    have h1 : ∑ i ∈ range n, z i = ∑ i ∈ range m, z i + ∑ i ∈ range (n - m), z (i + m) := by
      have := sum_range_add z m (n - m)
      rw [show m + (n - m) = n by omega] at this
      rw [this]; simp [add_comm]
    have h2 : ∑ i ∈ range n, z i = ∑ i ∈ range (n - m), z i
        + ∑ i ∈ range m, z (i + (n - m)) := by
      have := sum_range_add z (n - m) m
      rw [show n - m + m = n by omega] at this
      rw [this]; simp [add_comm]
    rw [key m (n - m) hm (by omega) (by omega)] at h2
    linarith

/-- Main inequality for ordered real sequences. -/
lemma main_ineq (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k)
    (hmono : Monotone f) (x y : ℕ → ℕ)
    (hx : ∀ i j, i ≤ j → j < n → x i ≤ x j)
    (hy1 : ∀ i j, i < j → j < n → y i + (j - i) ≤ y j + 1)
    (hy2 : ∀ i j, i < j → j < n → y j ≤ y i + (j - i))
    (hy0 : ∀ i j, i ≤ j → j < n → y i ≤ y j)
    (hgap : ∀ k, 2 * k ≤ n → ∑ i ∈ range k, ((x (n - 1 - i) : ℝ) - x i) ≤ k * ((n : ℝ) - k - 1)) :
    ∑ j ∈ range n, ∑ i ∈ range j, f (x j - x i) ≤
      ∑ j ∈ range n, ∑ i ∈ range j, f (y j - y i) := by
  set l : ℕ → ℝ := fun m => f m - f (m - 1) with hl
  set z : ℕ → ℝ := fun i => (x i : ℝ) - y i with hz
  have step : ∀ j ∈ range n, ∀ i ∈ range j,
      f (x j - x i) - f (y j - y i) ≤ l (j - i) * (z j - z i) := by
    intro j hj i hi
    rw [mem_range] at hj hi
    obtain ⟨m, hm⟩ : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
    have t := tangent f hf m (x j - x i)
    have a1 := hy1 i j hi hj
    have a2 := hy2 i j hi hj
    have a3 := hy0 i j hi.le hj
    have a4 := hx i j hi.le hj
    have b1 : ((x j - x i : ℕ) : ℝ) = x j - x i := by push_cast [a4]; ring
    have b2 : f (y j - y i) = f m + (f (m + 1) - f m) * (((y j : ℝ) - y i) - m) := by
      have : y j = y i + m ∨ y j = y i + (m + 1) := by omega
      rcases this with h | h
      · rw [h]; simp
      · rw [h]; simp
    rw [b1] at t
    rw [b2, hm]
    simp only [hl, hz, Nat.add_sub_cancel]
    linarith
  have sumstep := sum_le_sum fun j hj => sum_le_sum (step j hj)
  rw [regroup] at sumstep
  simp only [sum_sub_distrib] at sumstep
  have neg : ∑ m ∈ range n, l m * ∑ i ∈ range (n - m), (z (i + m) - z i) ≤ 0 := by
    refine sum_nonpos fun m hm => ?_
    rw [mem_range] at hm
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmono (Nat.sub_le _ _))) ?_
    rw [shift_sum n m hm.le]
    set k := min m (n - m) with hk
    have hk2 : 2 * k ≤ n := by omega
    have g1 := hgap k hk2
    have g2 : (k : ℝ) * ((n : ℝ) - k - 1) ≤ ∑ i ∈ range k, ((y (n - 1 - i) : ℝ) - y i) := by
      have e : ∀ k : ℕ, ∑ i ∈ range k, ((n : ℝ) - 2 - 2 * i) = (k : ℝ) * ((n : ℝ) - k - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [← e]
      refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      have := hy1 i (n - 1 - i) (by omega) (by omega)
      have : y i + n ≤ y (n - 1 - i) + 2 + 2 * i := by omega
      have : (y i : ℝ) + n ≤ y (n - 1 - i) + 2 + 2 * i := by exact_mod_cast this
      linarith
    have e2 : ∑ i ∈ range k, (z (n - 1 - i) - z i) =
        ∑ i ∈ range k, ((x (n - 1 - i) : ℝ) - x i) - ∑ i ∈ range k, ((y (n - 1 - i) : ℝ) - y i) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [hz]; ring
    rw [e2]; linarith
  simp only [sum_sub_distrib] at neg
  linarith

/-- The degrees of `G` in nondecreasing order. -/
lemma sorted_degrees {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) (hp : 0 < p) :
    ∃ (s : Equiv.Perm (Fin n)) (x : ℕ → ℕ), (∀ i : Fin n, x i = G.degree (s i)) ∧
      (∀ i j, i ≤ j → j < n → x i ≤ x j) ∧
      sigmaT p G = ∑ j ∈ range n, ∑ i ∈ range j, ((x j - x i : ℕ) : ℝ) ^ p := by
  let d : Fin n → ℕ := fun v => G.degree v
  let s := Tuple.sort d
  have hs : Monotone (d ∘ s) := Tuple.monotone_sort d
  let x : ℕ → ℕ := fun i => if h : i < n then d (s ⟨i, h⟩) else 0
  have hxi : ∀ i : Fin n, x i = d (s i) := fun i => by simp [x]
  have hxm : ∀ i j, i ≤ j → j < n → x i ≤ x j := by
    intro i j hij hj
    have := hs (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    simpa [x, hj, lt_of_le_of_lt hij hj] using this
  refine ⟨s, x, hxi, hxm, ?_⟩
  -- symmetric double sums
  have dbl : ∀ F : Fin n → Fin n → ℝ, (∀ u v, F u v = F v u) → (∀ u, F u u = 0) →
      ∑ u, ∑ v, F u v = 2 * ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
        F q.1 q.2 := by
    intro F hsym hdiag
    rw [← Fintype.sum_prod_type']
    have sw : ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.2 < q.1), F q.1 q.2
        = ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), F q.1 q.2 := by
      refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp
      intro a b _; exact hsym _ _
    rw [two_mul]
    nth_rewrite 1 [← sw]
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · simp [h, h.not_gt]
    · simp [h, hdiag]
    · simp [h, h.not_gt]
  have z0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  have A := dbl (fun u v => |(d u : ℝ) - d v| ^ p) (fun u v => by simp only [abs_sub_comm])
    (fun u => by simp [z0])
  have B := dbl (fun u v => |(d (s u) : ℝ) - d (s v)| ^ p) (fun u v => by simp only [abs_sub_comm])
    (fun u => by simp [z0])
  have C : ∑ u, ∑ v, |(d (s u) : ℝ) - d (s v)| ^ p = ∑ u, ∑ v, |(d u : ℝ) - d v| ^ p := by
    rw [← Equiv.sum_comp s (fun u => ∑ v, |(d u : ℝ) - d v| ^ p)]
    refine sum_congr rfl fun u _ => ?_
    exact Equiv.sum_comp s (fun v => |(d (s u) : ℝ) - d v| ^ p)
  have D : sigmaT p G = ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
      |(d (s q.1) : ℝ) - d (s q.2)| ^ p := by
    have : sigmaT p G = ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
      |(d q.1 : ℝ) - d q.2| ^ p := rfl
    linarith
  rw [D, sum_sigma']
  refine sum_bij (fun q _ => ⟨(q.2 : ℕ), (q.1 : ℕ)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    simp only [mem_sigma, mem_range]
    exact ⟨b.2, h⟩
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
  · rintro ⟨j, i⟩ h
    simp only [mem_sigma, mem_range] at h
    exact ⟨(⟨i, by omega⟩, ⟨j, h.1⟩), by simpa using h.2, rfl⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    have m := hxm a b (le_of_lt h) b.2
    simp only
    rw [Nat.cast_sub m, abs_sub_comm, abs_of_nonneg, hxi, hxi]
    rw [sub_nonneg, ← hxi, ← hxi]
    exact_mod_cast m

/-- Sorted degrees of any graph satisfy the top-minus-bottom inequality. -/
lemma sorted_gap {n : ℕ} (G : SimpleGraph (Fin n)) (s : Equiv.Perm (Fin n)) (x : ℕ → ℕ)
    (hx : ∀ i : Fin n, x i = G.degree (s i)) (k : ℕ) (hk : 2 * k ≤ n) :
    ∑ i ∈ range k, ((x (n - 1 - i) : ℝ) - x i) ≤ k * ((n : ℝ) - k - 1) := by
  let q : Fin k → Fin n := fun i => s ⟨i, by omega⟩
  let p : Fin k → Fin n := fun i => s ⟨n - 1 - i, by omega⟩
  have hq : Function.Injective q := by
    intro a b h
    have := s.injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext this
  have hp : Function.Injective p := by
    intro a b h
    have := s.injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have hd : Disjoint (univ.image p) (univ.image q) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [mem_image, mem_univ, true_and] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, h⟩ := h2
    have := s.injective h
    simp only [Fin.mk.injEq] at this
    omega
  have := degree_gap G _ _ hd k (by rw [card_image_of_injective _ hp]; simp)
    (by rw [card_image_of_injective _ hq]; simp)
  rw [sum_image (fun a _ b _ h => hp h), sum_image (fun a _ b _ h => hq h)] at this
  rw [sum_sub_distrib, sum_range, sum_range]
  refine le_trans (le_of_eq ?_) this
  congr 1
  · exact sum_congr rfl fun i _ => by
      have := hx ⟨n - 1 - i, by omega⟩
      simp only at this
      rw [this]
  · exact sum_congr rfl fun i _ => by
      have := hx ⟨i, by omega⟩
      simp only at this
      rw [this]

/-- Sorted degrees of an antiregular graph: `y j - y i` is `j - i` or `j - i - 1`. -/
lemma antiregular_sorted {n : ℕ} (A : SimpleGraph (Fin n)) (hA : IsAntiregular A)
    (hn : 2 ≤ n) (s : Equiv.Perm (Fin n)) (y : ℕ → ℕ)
    (hy : ∀ i : Fin n, y i = A.degree (s i)) (hm : ∀ i j, i ≤ j → j < n → y i ≤ y j) :
    (∀ i j, i < j → j < n → y i + (j - i) ≤ y j + 1) ∧
    (∀ i j, i < j → j < n → y j ≤ y i + (j - i)) := by
  have himg : ((range n).image y).card = n - 1 := by
    rw [← hA]
    congr 1
    ext v
    simp only [mem_image, mem_range, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨s ⟨i, hi⟩, (hy ⟨i, hi⟩).symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨(s.symm u : Fin n), (s.symm u).2, ?_⟩
      have e : ∀ w, w = u → A.degree w = A.degree u := by rintro _ rfl; rfl
      exact (hy (s.symm u)).trans (e _ (s.apply_symm_apply u))
  have hlt : ∀ i, i < n → y i < n := by
    intro i hi
    have := A.degree_lt_card_verts (s ⟨i, hi⟩)
    rw [← hy ⟨i, hi⟩] at this
    simpa using this
  constructor
  · intro i j hij hj
    have h1 : (range n).image y ⊆ (range n \ Icc i j).image y ∪ Icc (y i) (y j) := by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
      by_cases h : t ∈ Icc i j
      · refine mem_union_right _ ?_
        rw [mem_Icc] at h ⊢
        exact ⟨hm _ _ h.1 (by omega), hm _ _ h.2 hj⟩
      · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.2 ⟨ht, h⟩))
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : ((range n \ Icc i j).image y).card ≤ (range n \ Icc i j).card := card_image_le
    have h4 : (range n \ Icc i j).card + (Icc i j).card = n := by
      have : Icc i j ⊆ range n := by
        intro t ht; rw [mem_Icc] at ht; rw [mem_range]; omega
      simpa using card_sdiff_add_card_eq_card this
    have h5 := hm i j hij.le hj
    rw [himg] at h2
    simp only [Nat.card_Icc] at h2 h4
    omega
  · -- all values strictly between `0` and `n - 1` occur
    have notboth : ¬ (0 ∈ (range n).image y ∧ n - 1 ∈ (range n).image y) := by
      rintro ⟨h0, h1⟩
      obtain ⟨i, hi, hi0⟩ := mem_image.1 h0
      obtain ⟨j, hj, hj0⟩ := mem_image.1 h1
      rw [mem_range] at hi hj
      have e0 := hy ⟨i, hi⟩
      have e1 := hy ⟨j, hj⟩
      simp only at e0 e1
      rw [hi0] at e0
      rw [hj0] at e1
      have hne : s ⟨j, hj⟩ ≠ s ⟨i, hi⟩ := by
        intro h; rw [h] at e1; omega
      have hadj : A.Adj (s ⟨j, hj⟩) (s ⟨i, hi⟩) := by
        by_contra hna
        have hsub : A.neighborFinset (s ⟨j, hj⟩) ⊆
            (univ.erase (s ⟨j, hj⟩)).erase (s ⟨i, hi⟩) := by
          intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          simp only [mem_erase, mem_univ, and_true]
          exact ⟨fun h => hna (h ▸ hu), hu.ne'⟩
        have := card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, card_erase_of_mem (by simp [hne.symm]),
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
        omega
      have : 0 < A.degree (s ⟨i, hi⟩) := (A.degree_pos_iff_exists_adj _).2 ⟨_, hadj.symm⟩
      omega
    have hocc : ∀ v, 0 < v → v < n - 1 → v ∈ (range n).image y := by
      intro v h0 h1
      by_contra hv
      have hs : (range n).image y ⊆ (range n).erase v := by
        intro w hw
        rw [mem_erase]
        refine ⟨fun h => hv (h ▸ hw), ?_⟩
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        exact mem_range.2 (hlt t (mem_range.1 ht))
      have hc : ((range n).erase v).card = n - 1 := by
        rw [card_erase_of_mem (mem_range.2 (by omega)), card_range]
      have he := eq_of_subset_of_card_le hs (by rw [hc, himg])
      apply notboth
      rw [he]
      simp only [mem_erase, mem_range]
      omega
    intro i j hij hj
    have hs : Ioo (y i) (y j) ⊆ (Ioo i j).image y := by
      intro v hv
      rw [mem_Ioo] at hv
      have := hlt j hj
      obtain ⟨t, ht, rfl⟩ := mem_image.1 (hocc v (by omega) (by omega))
      rw [mem_range] at ht
      refine mem_image_of_mem _ (mem_Ioo.2 ⟨?_, ?_⟩)
      · by_contra h
        have := hm t i (by omega) (by omega)
        omega
      · by_contra h
        have := hm j t (by omega) ht
        omega
    have := (card_le_card hs).trans card_image_le
    simp only [Nat.card_Ioo] at this
    omega

/-- The graph on `Fin n` with `i ~ j` iff `i ≠ j` and `i + j ≥ n - 1` is antiregular. -/
lemma exists_antiregular (n : ℕ) (hn : 2 ≤ n) : ∃ A : SimpleGraph (Fin n), IsAntiregular A := by
  let A : SimpleGraph (Fin n) :=
    { Adj := fun i j => i ≠ j ∧ n ≤ (i : ℕ) + j + 1
      symm := ⟨fun i j h => ⟨h.1.symm, by omega⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have hdeg : ∀ i : Fin n, A.degree i = if 2 * (i : ℕ) + 1 < n then (i : ℕ) + 1 else i := by
    intro i
    have h1 : A.neighborFinset i = (univ.filter (fun j : Fin n => n ≤ (i : ℕ) + j + 1)).erase i := by
      ext j
      rw [SimpleGraph.mem_neighborFinset]
      simp only [A, mem_erase, mem_filter, mem_univ, true_and, ne_eq, eq_comm]
    have h2 : (univ.filter (fun j : Fin n => n ≤ (i : ℕ) + j + 1)).card = i + 1 := by
      have : (univ.filter (fun j : Fin n => n ≤ (i : ℕ) + j + 1)).map Fin.valEmbedding
          = Ico (n - 1 - i) n := by
        ext t
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
        constructor
        · rintro ⟨j, h, rfl⟩; omega
        · intro h; exact ⟨⟨t, h.2⟩, by simp only; omega, rfl⟩
      rw [← card_map Fin.valEmbedding, this, Nat.card_Ico]
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h1]
    split_ifs with h
    · rw [erase_eq_of_notMem, h2]
      simp only [mem_filter, mem_univ, true_and]; omega
    · rw [card_erase_of_mem, h2]
      · rfl
      · simp only [mem_filter, mem_univ, true_and]; omega
  refine ⟨A, ?_⟩
  have : univ.image (fun v => A.degree v) = Ico 1 n := by
    ext t
    simp only [mem_image, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hdeg]; split_ifs <;> omega
    · rintro ⟨h1, h2⟩
      by_cases h : 2 * t < n + 1
      · exact ⟨⟨t - 1, by omega⟩, by rw [hdeg]; simp only; split_ifs <;> omega⟩
      · exact ⟨⟨t, h2⟩, by rw [hdeg]; simp only; split_ifs <;> omega⟩
  unfold IsAntiregular
  rw [← Nat.card_Ico 1 n, ← this]
  congr!

/-- The main theorem, for every `n ≥ 2` and every exponent in `(0, 1)`. -/
theorem maximized (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (h0 : 0 < c) (h1 : c < 1) :
    MaximizedByAntiregular n c := by
  refine ⟨exists_antiregular n hn, fun A hA G => ?_⟩
  obtain ⟨s, x, hx, hxm, hxs⟩ := sorted_degrees G c h0
  obtain ⟨t, y, hy, hym, hys⟩ := sorted_degrees A c h0
  obtain ⟨a1, a2⟩ := antiregular_sorted A hA hn t y hy hym
  rw [hxs, hys]
  exact main_ineq n (fun k => (k : ℝ) ^ c) (fun k => incr_antitone h0 h1 k)
    (fun a b hab => Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) h0.le)
    x y hxm a1 a2 hym (fun k hk => sorted_gap G s x hx k hk)

theorem solution : Statement := by
  refine ⟨fun n hn => ?_, fun c h0 h1 n hn => maximized n (by omega) c h0 h1⟩
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  refine maximized n (by omega) _ (by positivity) ?_
  rw [div_lt_one (by linarith)]
  linarith

end Swarm
