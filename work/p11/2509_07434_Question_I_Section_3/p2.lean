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

end Swarm
