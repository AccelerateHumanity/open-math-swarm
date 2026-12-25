import Mathlib
namespace Swarm
open Finset

/-- The first Zagreb index `M₁(G) = ∑_v d(v)²`. -/
def zagreb1 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v, G.degree v ^ 2

/-- The second Zagreb index `M₂(G) = ∑_{uv ∈ E(G)} d(u) d(v)`. -/
def zagreb2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => G.degree u * G.degree v, fun _ _ => Nat.mul_comm _ _⟩ e

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma two_zagreb2 : 2 * zagreb2 G = ∑ u, ∑ v, if G.Adj u v then G.degree u * G.degree v else 0 := by
  classical
  let f : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v => G.degree u * G.degree v, fun _ _ => Nat.mul_comm _ _⟩
  have h1 : ∑ d : G.Dart, f d.edge = 2 * zagreb2 G := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := G.edgeFinset) (g := fun d : G.Dart => d.edge)
      (fun d _ => by simpa using d.edge_mem)]
    rw [zagreb2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f e) (fun d hd => by rw [(Finset.mem_filter.1 hd).2])]
    rw [Finset.sum_const, G.dart_edge_fiber_card e (by simpa using he)]
    simp [f]
  rw [← h1, ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij' (fun d _ => d.toProd) (fun p hp => ⟨p, (Finset.mem_filter.1 hp).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro d _; simpa using d.adj
  · intros; simp
  · intros; rfl
  · intros; rfl
  · intro d _; rfl

/-- Number of ordered adjacent pairs with degrees `(i, j)`. -/
def cnt (i j : ℕ) : ℕ := ∑ u, ∑ v, if G.Adj u v ∧ G.degree u = i ∧ G.degree v = j then 1 else 0

/-- Number of vertices of degree `i`. -/
def num (i : ℕ) : ℕ := ∑ u, if G.degree u = i then 1 else 0

lemma cnt_symm (i j : ℕ) : cnt G i j = cnt G j i := by
  unfold cnt
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm v u]
  congr 1
  apply propext; tauto

lemma cnt_even (i : ℕ) : ∃ k, cnt G i i = 2 * k := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ G.degree u = i ∧ G.degree v = i
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  refine ⟨#H.edgeFinset, ?_⟩
  rw [← H.sum_degrees_eq_twice_card_edges]
  unfold cnt
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.card_filter, ← H.card_neighborFinset_eq_degree]
  congr 1
  ext v; simp [H]

variable (h : ∀ v, G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 ∨ G.degree v = 5)
include h

lemma row (i : ℕ) : i * num G i = cnt G i 2 + cnt G i 3 + cnt G i 4 + cnt G i 5 := by
  unfold num cnt
  rw [mul_sum]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : G.degree u = i
  · have : G.degree u = ∑ v, if G.Adj u v then 1 else 0 := by
      rw [← Finset.card_filter, ← G.card_neighborFinset_eq_degree]
      congr 1; ext v; simp
    simp only [hu, if_true, mul_one, true_and]
    conv_lhs => rw [← hu, this]
    refine sum_congr rfl fun v _ => ?_
    rcases h v with h | h | h | h <;> simp [h]
  · simp [hu]

lemma order_eq : Fintype.card V = num G 2 + num G 3 + num G 4 + num G 5 := by
  unfold num
  simp only [← sum_add_distrib]
  rw [Fintype.card_eq_sum_ones]
  refine sum_congr rfl fun u _ => ?_
  rcases h u with h | h | h | h <;> simp [h]

lemma z1_eq : zagreb1 G = 4 * num G 2 + 9 * num G 3 + 16 * num G 4 + 25 * num G 5 := by
  unfold num zagreb1
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rcases h u with h | h | h | h <;> simp [h]

lemma deg_eq : 2 * #G.edgeFinset = 2 * num G 2 + 3 * num G 3 + 4 * num G 4 + 5 * num G 5 := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  unfold num
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rcases h u with h | h | h | h <;> simp [h]

lemma z2_eq : 2 * zagreb2 G =
    4 * cnt G 2 2 + 6 * cnt G 2 3 + 8 * cnt G 2 4 + 10 * cnt G 2 5 +
    6 * cnt G 3 2 + 9 * cnt G 3 3 + 12 * cnt G 3 4 + 15 * cnt G 3 5 +
    8 * cnt G 4 2 + 12 * cnt G 4 3 + 16 * cnt G 4 4 + 20 * cnt G 4 5 +
    10 * cnt G 5 2 + 15 * cnt G 5 3 + 20 * cnt G 5 4 + 25 * cnt G 5 5 := by
  rw [two_zagreb2]
  unfold cnt
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases ha : G.Adj u v
  · rcases h u with h1 | h1 | h1 | h1 <;> rcases h v with h2 | h2 | h2 | h2 <;> simp [h1, h2, ha]
  · simp [ha]

omit h in
lemma cnt_pos {u v : V} {i j : ℕ} (ha : G.Adj u v) (hu : G.degree u = i) (hv : G.degree v = j) :
    0 < cnt G i j := by
  unfold cnt
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨u, mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨v, mem_univ _, ?_⟩
  simp [ha, hu, hv]

omit h in
lemma exists_of_cnt_pos {i j : ℕ} (hc : 0 < cnt G i j) :
    ∃ u v, G.Adj u v ∧ G.degree u = i ∧ G.degree v = j := by
  by_contra hne
  push Not at hne
  have : cnt G i j = 0 := by
    unfold cnt
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    rw [if_neg]; rintro ⟨h1, h2, h3⟩; exact hne u v h1 h2 h3
  omega

lemma link (hG : G.Connected) (h1 : 0 < cnt G 2 5) (h2 : 0 < cnt G 3 3) :
    0 < cnt G 2 3 + cnt G 2 4 + cnt G 3 5 + cnt G 4 5 ∧ 0 < cnt G 2 3 + cnt G 3 4 + cnt G 3 5 := by
  obtain ⟨x, _, _, hx, _⟩ := exists_of_cnt_pos G h1
  obtain ⟨y, _, _, hy, _⟩ := exists_of_cnt_pos G h2
  obtain ⟨p⟩ := hG.preconnected x y
  have s23 := cnt_symm G 2 3
  have s24 := cnt_symm G 2 4
  have s34 := cnt_symm G 3 4
  have s35 := cnt_symm G 3 5
  have s45 := cnt_symm G 4 5
  constructor
  · obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | G.degree v = 2 ∨ G.degree v = 5}
      (by simp [hx]) (by simp [hy])
    simp only [Set.mem_setOf_eq] at hd1 hd2
    rcases h d.snd with e | e | e | e <;> rcases hd1 with f | f <;>
      first
      | (exfalso; omega)
      | (have := cnt_pos G d.adj f e; omega)
  · obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | G.degree v ≠ 3}
      (by simp [hx]) (by simp [hy])
    simp only [Set.mem_setOf_eq, not_not] at hd1 hd2
    rcases h d.fst with e | e | e | e <;>
      first
      | (exfalso; omega)
      | (have := cnt_pos G d.adj e hd2; omega)
end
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

/-- Neighbourhoods of the 46-vertex example, as bit masks: `u` is adjacent to `v` iff bit `u` of entry `v` is set. -/
def masks : List ℕ := [62, 65, 129, 257, 513, 1025, 30722, 233476, 3932168, 6373392, 9046048, 1088, 192, 16777280, 576, 16777344, 640, 1152, 16777472, 1280, 33554688, 768, 16777728, 16778240, 12886016, 202375168, 838860800, 3254779904, 12952010752, 9730785280, 17850957824, 51673825280, 206426865664, 69524783104, 278099132416, 826781204480, 1112396529664, 3302829850624, 4449586118656, 13228499271680, 17798344474624, 52913997086720, 36009005809664, 53326313947136, 12094627905536, 15393162788864]

/-- A neighbour with a smaller label (for `v ≠ 0`), which shows connectivity. -/
def par : List ℕ := [0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 9, 10, 13, 20, 25, 25, 26, 26, 27, 27, 28, 28, 30, 31, 32, 32, 34, 35, 36, 37, 38, 39, 40, 41]

/-- The degrees in the example. -/
def degs : List ℕ := [5, 2, 2, 2, 2, 2, 5, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

/-- A connected graph with 18 vertices of degree 2, 21 of degree 3 and 7 of degree 5. -/
def ex : SimpleGraph (Fin 46) where
  Adj u v := (masks.getD v.val 0).testBit u.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel ex.Adj := fun u v =>
  inferInstanceAs (Decidable ((masks.getD v.val 0).testBit u.val = true))

lemma ex_deg : ∀ v, ex.degree v = degs.getD v.val 0 := by decide +kernel

lemma ex_par : ∀ v : Fin 46, v.val ≠ 0 →
    ∃ u : Fin 46, u.val = par.getD v.val 0 ∧ u.val < v.val ∧ ex.Adj v u := by decide +kernel

lemma ex_conn : ex.Connected := by
  have key : ∀ n : ℕ, ∀ v : Fin 46, v.val = n → ex.Reachable v 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases h0 : v.val = 0
      · have : v = 0 := Fin.ext h0
        rw [this]
      · obtain ⟨u, -, hlt, ha⟩ := ex_par v h0
        exact ha.reachable.trans (ih u.val (by omega) u rfl)
  exact { preconnected := fun u v => (key _ u rfl).trans (key _ v rfl).symm
          nonempty := ⟨0⟩ }

lemma ex_min : ex.minDegree = 2 := by
  apply le_antisymm
  · have := ex.minDegree_le_degree 1
    rw [ex_deg] at this; exact this
  · refine ex.le_minDegree_of_forall_le_degree 2 fun v => ?_
    rw [ex_deg]; revert v; decide +kernel

lemma ex_max : ex.maxDegree = 5 := by
  apply le_antisymm
  · refine ex.maxDegree_le_of_forall_degree_le 5 fun v => ?_
    rw [ex_deg]; revert v; decide +kernel
  · have := ex.degree_le_maxDegree 0
    rw [ex_deg] at this; exact this

lemma ex_m : #ex.edgeFinset = 67 := by
  have := ex.sum_degrees_eq_twice_card_edges
  simp only [ex_deg] at this
  have e : ∑ v : Fin 46, degs.getD v.val 0 = 134 := by decide +kernel
  omega

lemma ex_z1 : zagreb1 ex = 436 := by
  unfold zagreb1
  simp only [ex_deg]
  decide +kernel

lemma ex_z2 : zagreb2 ex = 635 := by
  have := two_zagreb2 ex
  simp only [ex_deg] at this
  have e : (∑ u : Fin 46, ∑ v : Fin 46,
      if ex.Adj u v then degs.getD u.val 0 * degs.getD v.val 0 else 0) = 1270 := by decide +kernel
  omega

/-- **Question I** of A. Ghalavand, "On a Conjecture about Comparing the First and Second Zagreb
Indices of Graphs" (arXiv:2509.07434, Section 3): what is the maximum integer `n` such that
`M₁(G)/n(G) ≤ M₂(G)/m(G)` holds for every connected graph `G` with minimum degree 2, maximum
degree 5 and order at most `n`? The statement says that the answer is `45`. -/
def Statement : Prop :=
  IsGreatest {n : ℕ | ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.Connected → G.minDegree = 2 → G.maxDegree = 5 → Fintype.card V ≤ n →
      (zagreb1 G : ℚ) / Fintype.card V ≤ (zagreb2 G : ℚ) / #G.edgeFinset} 45

theorem solution : Statement := by
  constructor
  · intro V _ _ G _ hG hmin hmax hn
    have h : ∀ v, G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 ∨ G.degree v = 5 := by
      intro v
      have := G.minDegree_le_degree v
      have := G.degree_le_maxDegree v
      omega
    haveI := hG.nonempty
    have hV : 0 < Fintype.card V := Fintype.card_pos
    have r2 := row G h 2
    have r3 := row G h 3
    have r4 := row G h 4
    have r5 := row G h 5
    have o := order_eq G h
    have z1 := z1_eq G h
    have z2 := z2_eq G h
    have de := deg_eq G h
    have l := link G h hG
    obtain ⟨p, hp⟩ := cnt_even G 2
    obtain ⟨b, hb⟩ := cnt_even G 3
    obtain ⟨u, hu⟩ := cnt_even G 4
    obtain ⟨w, hw⟩ := cnt_even G 5
    rw [cnt_symm G 3 2, cnt_symm G 4 2, cnt_symm G 4 3, cnt_symm G 5 2, cnt_symm G 5 3,
      cnt_symm G 5 4] at *
    have hm : 0 < #G.edgeFinset := by omega
    have c := core (num G 2) (num G 3) (num G 4) (num G 5) (cnt G 2 5) b p (cnt G 2 3) (cnt G 2 4)
      (cnt G 3 4) (cnt G 3 5) u (cnt G 4 5) w (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by intro h1 h2; have := l (by omega) (by omega); omega)
      (by intro h1 h2; have := l (by omega) (by omega); omega) (by omega)
    have e1 : (zagreb1 G : ℤ) = 4 * num G 2 + 9 * num G 3 + 16 * num G 4 + 25 * num G 5 := by
      omega
    have e2 : (zagreb2 G : ℤ) = 4 * p + 6 * cnt G 2 3 + 8 * cnt G 2 4 + 10 * cnt G 2 5 + 9 * b
      + 12 * cnt G 3 4 + 15 * cnt G 3 5 + 16 * u + 20 * cnt G 4 5 + 25 * w := by omega
    have e3 : (#G.edgeFinset : ℤ) = p + cnt G 2 3 + cnt G 2 4 + cnt G 2 5 + b
      + cnt G 3 4 + cnt G 3 5 + u + cnt G 4 5 + w := by omega
    have e4 : (Fintype.card V : ℤ) = num G 2 + num G 3 + num G 4 + num G 5 := by omega
    rw [← e1, ← e2, ← e3, ← e4] at c
    rw [div_le_div_iff₀ (by exact_mod_cast hV) (by exact_mod_cast hm)]
    have c' : (#G.edgeFinset * zagreb1 G : ℚ) ≤ Fintype.card V * zagreb2 G := by exact_mod_cast c
    linarith
  · intro n hn
    by_contra hlt
    push Not at hlt
    have := hn (Fin 46) ex ex_conn ex_min ex_max (by simp; omega)
    rw [ex_z1, ex_z2, ex_m] at this
    norm_num at this

end Swarm
