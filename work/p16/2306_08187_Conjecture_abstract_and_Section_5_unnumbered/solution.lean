import Mathlib

namespace Swarm

open Matrix

/-- The Laplacian matrix of the graph `G` with edge weights `w`: the diagonal entry at `i` is the
sum of the weights of the edges at `i`, the entry at `(i, j)` is `-w {i,j}` if `i` and `j` are
adjacent, and `0` otherwise. Values of `w` outside the edge set are never used. -/
noncomputable def lap {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) : Matrix V V ℝ := fun i j =>
  if i = j then ∑ k, (if G.Adj i k then w s(i, k) else 0)
  else if G.Adj i j then -w s(i, j) else 0

/-- The weighted Laplacian is symmetric. -/
theorem lap_isHermitian {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) : (lap G w).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [lap]
  · simp [lap, h, Ne.symm h, G.adj_comm j i, Sym2.eq_swap (a := j) (b := i)]

/-- `lam G w k` is the `(k+1)`-st smallest eigenvalue (with multiplicity) of the weighted Laplacian.
Mathlib's `eigenvalues₀` lists the eigenvalues in decreasing order, so the order is reversed.
Thus `lam G w 0 = 0 ≤ lam G w 1 ≤ ...` are the paper's `λ₁ ≤ λ₂ ≤ ...`. -/
noncomputable def lam {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (k : Fin (Fintype.card V)) : ℝ :=
  (lap_isHermitian G w).eigenvalues₀ k.rev

/-- The algebraic connectivity `λ₂(G; w)`, the second smallest Laplacian eigenvalue. -/
noncomputable def algConn {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) : ℝ :=
  lam G w ⟨1, Fintype.one_lt_card⟩

/-- The total effective resistance `R(G; w) = n * ∑_{j=2}^n 1/λ_j(G; w)`
(identity (1) of the paper, due to Klein and Randic). -/
noncomputable def totalResistance {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) : ℝ :=
  (Fintype.card V : ℝ) * ∑ k : Fin (Fintype.card V), if k.val = 0 then 0 else 1 / lam G w k

/-- Edge weights are admissible if they are positive on every edge. -/
def Positive {V : Type} (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeSet, 0 < w e

/-- Edge weights are invariant under all automorphisms of the graph. -/
def Invariant {V : Type} (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ φ : G ≃g G, ∀ e ∈ G.edgeSet, w (e.map φ) = w e

/-- Conjecture of the paper "Maximal Algebraic Connectivity for Paths with Fixed Effective
Resistance" (arXiv:2306.08187, abstract and Section 5, definition (3)): for every finite connected
graph `G` (with at least two vertices, so that `λ₂` exists) the maximum
`max { λ₂(G; w) | w > 0, R(G; w) = R(G) }`, where `R(G)` is the total effective resistance of the
unweighted graph (all weights `1`), is attained at weights that are invariant under all
automorphisms of `G`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.Connected →
    ∃ w : Sym2 V → ℝ, Positive G w ∧ Invariant G w ∧
      totalResistance G w = totalResistance G (fun _ => 1) ∧
      ∀ w' : Sym2 V → ℝ, Positive G w' →
        totalResistance G w' = totalResistance G (fun _ => 1) → algConn G w' ≤ algConn G w

/-- The complete bipartite graph `K_{2,3}` with sides `{0, 1}` and `{2, 3, 4}`. -/
def K23 : SimpleGraph (Fin 5) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

instance : DecidableRel K23.Adj := fun i j => by unfold K23; infer_instance

theorem K23_connected : K23.Connected := by
  have h : ∀ i, K23.Reachable 0 i := by
    have a2 : K23.Adj 0 2 := by decide
    have a3 : K23.Adj 0 3 := by decide
    have a4 : K23.Adj 0 4 := by decide
    have b2 : K23.Adj 2 1 := by decide
    intro i
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact a2.reachable.trans b2.reachable
    · exact a2.reachable
    · exact a3.reachable
    · exact a4.reachable
  exact ⟨fun i j => (h i).symm.trans (h j)⟩

/-- Weights `a` on the three edges at vertex `0` and `b` on the three edges at vertex `1`. -/
noncomputable def wt (a b : ℝ) : Sym2 (Fin 5) → ℝ := fun e => if (0 : Fin 5) ∈ e then a else b

theorem lap_wt (a b : ℝ) : lap K23 (wt a b) =
    !![3*a, 0, -a, -a, -a; 0, 3*b, -b, -b, -b; -a, -b, a+b, 0, 0; -a, -b, 0, a+b, 0;
       -a, -b, 0, 0, a+b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lap, wt, K23, Fin.sum_univ_five] <;> ring

/-- If the characteristic polynomial is known in factored form with the roots in increasing order,
the ordered eigenvalues are these roots. -/
theorem lam_of_charpoly (w : Sym2 (Fin 5) → ℝ) (l1 l2 l3 l4 : ℝ) (h0 : 0 ≤ l1) (h1 : l1 ≤ l2)
    (h2 : l2 ≤ l3) (h3 : l3 ≤ l4)
    (h : (lap K23 w).charpoly = (([l4, l3, l2, l1, 0] : List ℝ).map
      (fun t => Polynomial.X - Polynomial.C t)).prod) :
    algConn K23 w = l1 ∧ totalResistance K23 w = 5 * (1/l1 + 1/l2 + 1/l3 + 1/l4) := by
  have hs := (lap_isHermitian K23 w).sort_roots_charpoly_eq_eigenvalues₀
  have hr : (lap K23 w).charpoly.roots = (([l4, l3, l2, l1, 0] : List ℝ) : Multiset ℝ) := by
    rw [h, ← Multiset.prod_coe, ← Multiset.map_coe, Polynomial.roots_multiset_prod_X_sub_C]
  have hsorted : (([l4, l3, l2, l1, 0] : List ℝ)).Pairwise (· ≥ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x (rfl | rfl | rfl | rfl) <;> linarith
    · rintro x (rfl | rfl | rfl) <;> linarith
    · rintro x (rfl | rfl) <;> linarith
    · rintro x rfl; linarith
    · simp
    · exact List.Pairwise.nil
  have hl : List.ofFn (lap_isHermitian K23 w).eigenvalues₀ = [l4, l3, l2, l1, 0] := by
    rw [← hs, hr]
    simp only [Multiset.map_coe, RCLike.re_to_real, List.map_id', Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hsorted
  have key : ∀ k : Fin (Fintype.card (Fin 5)), (lap_isHermitian K23 w).eigenvalues₀ k =
      ([l4, l3, l2, l1, 0] : List ℝ).getD k.val 0 := by
    intro k
    have hk : k.val < (List.ofFn (lap_isHermitian K23 w).eigenvalues₀).length := by
      rw [List.length_ofFn]; exact k.isLt
    rw [← hl, List.getD_eq_getElem _ _ hk, List.getElem_ofFn]
  constructor
  · unfold algConn lam
    rw [key]
    simp [Fin.val_rev]
  · unfold totalResistance lam
    simp only [key]
    have e : ∀ f : Fin (Fintype.card (Fin 5)) → ℝ, ∑ k, f k = ∑ k : Fin 5, f (Fin.cast (by simp) k) := by
      intro f
      exact (Equiv.sum_comp (finCongr (by simp : 5 = Fintype.card (Fin 5))) f).symm
    rw [e]
    simp [Fin.sum_univ_five, Fin.val_rev]

theorem charpoly_five (a b : ℝ) : (lap K23 (wt a b)).charpoly =
    Polynomial.X * (Polynomial.X - Polynomial.C (a+b))^2 *
      (Polynomial.X^2 - Polynomial.C (4*(a+b)) * Polynomial.X + Polynomial.C (15*a*b)) := by
  rw [lap_wt, Matrix.charpoly, Matrix.charmatrix]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have e3 : (Polynomial.C (3 : ℝ)) = 3 := rfl
  have e4 : (Polynomial.C (4 : ℝ)) = 4 := rfl
  have e15 : (Polynomial.C (15 : ℝ)) = 15 := rfl
  rw [e3, e4, e15]
  ring

/-- For uniform weights `c > 0` the eigenvalues are `0, 2c, 2c, 3c, 5c`. -/
theorem uniform_values (w : Sym2 (Fin 5) → ℝ) (c : ℝ) (hc : 0 < c)
    (hw : lap K23 w = lap K23 (wt c c)) :
    algConn K23 w = 2*c ∧
      totalResistance K23 w = 5 * (1/(2*c) + 1/(2*c) + 1/(3*c) + 1/(5*c)) := by
  apply lam_of_charpoly w (2*c) (2*c) (3*c) (5*c) <;> try linarith
  rw [hw, charpoly_five]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Polynomial.C_mul,
    Polynomial.C_add, Polynomial.C_0, Polynomial.C_ofNat]
  ring

/-- For the weights `5t` (at vertex `0`) and `12t` (at vertex `1`) the eigenvalues are
`0, 17t, 17t, 18t, 50t`. -/
theorem broken_values (t : ℝ) (ht : 0 < t) :
    algConn K23 (wt (5*t) (12*t)) = 17*t ∧
      totalResistance K23 (wt (5*t) (12*t)) =
        5 * (1/(17*t) + 1/(17*t) + 1/(18*t) + 1/(50*t)) := by
  apply lam_of_charpoly _ (17*t) (17*t) (18*t) (50*t) <;> try linarith
  rw [charpoly_five]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Polynomial.C_mul,
    Polynomial.C_add, Polynomial.C_0, Polynomial.C_ofNat]
  ring

/-- `K_{2,3}` is edge-transitive, so invariant weights are constant on the edges. -/
theorem invariant_const (w : Sym2 (Fin 5) → ℝ) (h : Invariant K23 w) :
    lap K23 w = lap K23 (wt (w s(0, 2)) (w s(0, 2))) := by
  let f1 : K23 ≃g K23 := ⟨Equiv.swap 0 1, by unfold K23; decide⟩
  let f3 : K23 ≃g K23 := ⟨Equiv.swap 2 3, by unfold K23; decide⟩
  let f4 : K23 ≃g K23 := ⟨Equiv.swap 2 4, by unfold K23; decide⟩
  have m : ∀ i j, K23.Adj i j → s(i, j) ∈ K23.edgeSet := fun i j h => h
  have h3 : w s(0, 3) = w s(0, 2) := h f3 s(0, 2) (m _ _ (by decide))
  have h4 : w s(0, 4) = w s(0, 2) := h f4 s(0, 2) (m _ _ (by decide))
  have g2 : w s(1, 2) = w s(0, 2) := h f1 s(0, 2) (m _ _ (by decide))
  have g3 : w s(1, 3) = w s(0, 3) := h f1 s(0, 3) (m _ _ (by decide))
  have g4 : w s(1, 4) = w s(0, 4) := h f1 s(0, 4) (m _ _ (by decide))
  have sw : ∀ i j : Fin 5, w s(i, j) = w s(j, i) := fun i j => by rw [Sym2.eq_swap]
  rw [lap_wt]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lap, K23, Fin.sum_univ_five, sw 2 0, sw 3 0, sw 4 0, sw 2 1, sw 3 1, sw 4 1,
      h3, h4, g2, g3, g4] <;> ring

/-- On `K_{2,3}` every admissible invariant weighting is strictly beaten by a non-invariant
weighting with the same total effective resistance. -/
theorem counterexample (w : Sym2 (Fin 5) → ℝ) (hpos : Positive K23 w) (hinv : Invariant K23 w)
    (hR : totalResistance K23 w = totalResistance K23 (fun _ => 1)) :
    ∃ w' : Sym2 (Fin 5) → ℝ, Positive K23 w' ∧
      totalResistance K23 w' = totalResistance K23 (fun _ => 1) ∧
      algConn K23 w < algConn K23 w' := by
  have h1 : (fun _ => 1 : Sym2 (Fin 5) → ℝ) = wt 1 1 := by funext e; simp [wt]
  have hc : 0 < w s(0, 2) := hpos _ (show K23.Adj 0 2 by decide)
  obtain ⟨a1, r1⟩ := uniform_values w _ hc (invariant_const w hinv)
  obtain ⟨-, r2⟩ := uniform_values (fun _ => 1) 1 one_pos (by rw [h1])
  obtain ⟨a3, r3⟩ := broken_values (739/5865) (by norm_num)
  have hc1 : w s(0, 2) = 1 := by
    rw [r1, r2] at hR
    field_simp at hR
    linarith
  refine ⟨wt (5*(739/5865)) (12*(739/5865)), ?_, ?_, ?_⟩
  · intro e _
    unfold wt
    split_ifs <;> norm_num
  · rw [r3, r2]; norm_num
  · rw [a1, a3, hc1]; norm_num

/-- The conjecture is false; `K_{2,3}` is a counterexample. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨w, hpos, hinv, hR, hmax⟩ := h (Fin 5) K23 K23_connected
  obtain ⟨w', hpos', hR', hlt⟩ := counterexample w hpos hinv hR
  exact absurd (hmax w' hpos' hR') (not_le.mpr hlt)

end Swarm
