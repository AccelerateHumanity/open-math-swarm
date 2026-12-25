import Mathlib

namespace Swarm

open Matrix Finset

open Classical in
/-- The algebraic connectivity of a graph on `n ≥ 2` vertices: the second smallest eigenvalue
(with multiplicity) of its Laplacian matrix. Mathlib's `eigenvalues₀` lists the eigenvalues
in decreasing order, so the second smallest is the one with index `n - 2`. -/
noncomputable def algConn {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : ℝ :=
  (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩

open Classical in
/-- `G` is regular of degree `d`. -/
def Reg {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop := G.IsRegularOfDegree d

/-- Conjecture 6.1 of arXiv:2307.07308: for a fixed degree `d` and order `n`, a graph with maximum
possible algebraic connectivity (among the `d`-regular graphs of order `n`) has the maximum
possible girth. -/
def Conjecture61 : Prop :=
  ∀ (d n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)), Reg d G →
    (∀ H : SimpleGraph (Fin n), Reg d H → algConn hn H ≤ algConn hn G) →
    ∀ H : SimpleGraph (Fin n), Reg d H → H.egirth ≤ G.egirth

/-- `IsF hn d g a` says that `a = f(g; d, n)`: `a` is the maximum of the algebraic connectivity
over the `d`-regular graphs of order `n` and girth `g`. -/
def IsF {n : ℕ} (hn : 2 ≤ n) (d g : ℕ) (a : ℝ) : Prop :=
  IsGreatest {x | ∃ G : SimpleGraph (Fin n), Reg d G ∧ G.egirth = g ∧ algConn hn G = x} a

/-- Conjecture 6.2 of arXiv:2307.07308: `f(g; d, n)`, the maximum possible algebraic connectivity
among the graphs of given degree `d`, order `n` and girth `g`, is an increasing function of `g`
(on the `g` for which it is defined). Only the weak inequality is asked for here, so that the
refutation also covers the strict reading. -/
def Conjecture62 : Prop :=
  ∀ (d n : ℕ) (hn : 2 ≤ n) (g g' : ℕ) (a b : ℝ), g < g' → IsF hn d g a → IsF hn d g' b → a ≤ b

/-- Conjectures 6.1 and 6.2 of Exoo, Kolokolnikov, Janssen and Salamon, "Attainable bounds for
algebraic connectivity and maximally-connected regular graphs", arXiv:2307.07308. The statement is
the disjunction "at least one of the two conjectures holds", so that its negation says that
BOTH conjectures are false. -/
def Statement : Prop := Conjecture61 ∨ Conjecture62

/-! ### Spectral decomposition in coordinates -/

open Classical in
lemma spectral {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ (b : Fin n → Fin n → ℝ) (μ : Fin n → ℝ), Antitone μ ∧
      algConn hn G = μ ⟨n - 2, by omega⟩ ∧
      (∀ j, G.lapMatrix ℝ *ᵥ b j = μ j • b j) ∧
      (∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) ∧
      ∀ x y : Fin n → ℝ, x ⬝ᵥ y = ∑ j, (b j ⬝ᵥ x) * (b j ⬝ᵥ y) := by
  have hA := G.isHermitian_lapMatrix (R := ℝ)
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let σ : Fin n ≃ Fin n := c.trans e
  have key : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    intro x y
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  refine ⟨fun j => (hA.eigenvectorBasis (σ j)).ofLp, fun j => hA.eigenvalues₀ (c j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact hA.eigenvalues₀_antitone (by simpa [c] using h)
  · rfl
  · intro j
    have h := hA.mulVec_eigenvectorBasis (σ j)
    have h2 : hA.eigenvalues (σ j) = hA.eigenvalues₀ (c j) := by
      simp [Matrix.IsHermitian.eigenvalues, σ, e]
    rw [h2] at h
    exact h
  · intro i j
    rw [← key]
    have := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal (σ i) (σ j)
    simpa using this
  · intro x y
    have := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    rw [key] at this
    simp only at this
    rw [← this, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [key, key, dotProduct_comm]

open Classical in
/-- A test vector orthogonal to the constants bounds the algebraic connectivity from above. -/
lemma algConn_lt {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) {a : ℝ} (ha : 0 < a)
    (x : Fin n → ℝ) (hx : (1 : Fin n → ℝ) ⬝ᵥ x = 0)
    (hq : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) < a * (x ⬝ᵥ x)) : algConn hn G < a := by
  obtain ⟨b, μ, hanti, hac, heig, horth, hpars⟩ := spectral hn G
  have hsym : ∀ y z : Fin n → ℝ, y ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) = (G.lapMatrix ℝ *ᵥ y) ⬝ᵥ z := by
    intro y z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix (R := ℝ)).eq]
  by_contra hcon
  push Not at hcon
  rw [hac] at hcon
  let l : Fin n := ⟨n - 1, by omega⟩
  have hbig : ∀ j, j ≠ l → a ≤ μ j := by
    intro j hj
    refine hcon.trans (hanti ?_)
    have : j.1 ≠ n - 1 := fun h => hj (Fin.ext h)
    have := j.2
    change j.1 ≤ n - 2
    omega
  have h1 : ∀ j, j ≠ l → b j ⬝ᵥ (1 : Fin n → ℝ) = 0 := by
    intro j hj
    have h := hsym (b j) 1
    have h0 : G.lapMatrix ℝ *ᵥ (1 : Fin n → ℝ) = 0 := SimpleGraph.lapMatrix_mulVec_one_eq_zero (R := ℝ) G
    rw [h0, heig, dotProduct_zero, smul_dotProduct, smul_eq_mul] at h
    have := hbig j hj
    rcases mul_eq_zero.1 h.symm with h | h
    · linarith
    · exact h
  have hl : (b l ⬝ᵥ (1 : Fin n → ℝ)) * (b l ⬝ᵥ x) = 0 := by
    have h := hpars 1 x
    rw [hx, Finset.sum_eq_single l (fun j _ hj => by rw [h1 j hj, zero_mul]) (by simp)] at h
    exact h.symm
  have hl1 : b l ⬝ᵥ (1 : Fin n → ℝ) ≠ 0 := by
    intro h0
    have h := hpars 1 1
    rw [Finset.sum_eq_zero] at h
    · simp at h; omega
    · intro j _
      by_cases hj : j = l
      · rw [hj, h0, zero_mul]
      · rw [h1 j hj, zero_mul]
  have hlx : b l ⬝ᵥ x = 0 := (mul_eq_zero.1 hl).resolve_left hl1
  apply absurd hq
  push Not
  rw [hpars x x, hpars x (G.lapMatrix ℝ *ᵥ x), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hsym, heig, smul_dotProduct, smul_eq_mul]
  by_cases hj : j = l
  · rw [hj, hlx]; simp
  · nlinarith [mul_le_mul_of_nonneg_right (hbig j hj) (mul_self_nonneg (b j ⬝ᵥ x))]

/-! ### The two graphs -/

/-- Adjacency table (as bit masks) of the collinearity graph of the generalized quadrangle
GQ(2,2): the vertices are the 2-subsets of a 6-set in lexicographic order, adjacent when
disjoint. -/
def wTable : Fin 15 → ℕ := ![32256, 29120, 19872, 11104, 5856, 28700, 19482, 10774, 5646, 16793, 8533, 4301, 2355, 1195, 615]

/-- The strongly regular graph srg(15,6,1,3). -/
def W : SimpleGraph (Fin 15) where
  Adj i j := (wTable i).testBit j.1 = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel W.Adj := fun i j => inferInstanceAs (Decidable (_ = true))

/-- The balanced blow-up of the 5-cycle with classes of size 3 (the residues mod 5). -/
def B : SimpleGraph (Fin 15) where
  Adj i j := (i.1 + 1) % 5 = j.1 % 5 ∨ (j.1 + 1) % 5 = i.1 % 5
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel B.Adj := fun i j => inferInstanceAs (Decidable (_ ∨ _))

lemma W_reg : Reg 6 W := by
  intro v
  have h : ∀ v, W.degree v = 6 := by decide
  convert h v

lemma B_reg : Reg 6 B := by
  intro v
  have h : ∀ v, B.degree v = 6 := by decide
  convert h v

open Classical in
lemma five_le_algConn_W : 5 ≤ algConn (by norm_num) W := by
  obtain ⟨b, μ, hanti, hac, heig, horth, -⟩ := spectral (by norm_num) W
  rw [hac]
  by_contra hlt
  push Not at hlt
  have hlt' : μ 14 < 5 := lt_of_le_of_lt (hanti (by decide)) hlt
  -- `A² = 3 I - 2 A + 3 J`
  have hAZ : ∀ i j, ∑ k, (if W.Adj i k then (1 : ℤ) else 0) * (if W.Adj k j then 1 else 0)
      = 3 * (if i = j then 1 else 0) - 2 * (if W.Adj i j then 1 else 0) + 3 := by decide
  have hA : ∀ i j, ∑ k, (if W.Adj i k then (1 : ℝ) else 0) * (if W.Adj k j then 1 else 0)
      = 3 * (if i = j then 1 else 0) - 2 * (if W.Adj i j then 1 else 0) + 3 := by
    intro i j
    have := congrArg (Int.cast : ℤ → ℝ) (hAZ i j)
    push_cast at this
    convert this
  have hconst : ∀ j, μ j < 5 → ∃ c : ℝ, ∀ v, b j v = c := by
    intro j hj
    have hS : ∀ v, ∑ k, (if W.Adj v k then (1 : ℝ) else 0) * b j k = (6 - μ j) * b j v := by
      intro v
      have h := congrFun (heig j) v
      rw [SimpleGraph.lapMatrix_mulVec_apply] at h
      have hd : ∀ inst : Fintype (W.neighborSet v),
          ((@SimpleGraph.degree _ W v inst : ℕ) : ℝ) = 6 := by
        intro inst
        have h' := W_reg v
        have h'' : @SimpleGraph.degree _ W v inst = 6 := by convert h'
        rw [h'']; norm_num
      have e : ∀ inst : Fintype (W.neighborSet v),
          ∑ u ∈ @SimpleGraph.neighborFinset _ W v inst, b j u
            = ∑ k, (if W.Adj v k then (1 : ℝ) else 0) * b j k := by
        intro inst
        simp only [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp
      rw [hd, e] at h
      simp only [Pi.smul_apply, smul_eq_mul] at h
      linarith
    have hSS : ∀ v, (6 - μ j) * ((6 - μ j) * b j v)
        = 3 * b j v - 2 * ((6 - μ j) * b j v) + 3 * ∑ k, b j k := by
      intro v
      calc (6 - μ j) * ((6 - μ j) * b j v)
          = ∑ k, (if W.Adj v k then (1 : ℝ) else 0) * ((6 - μ j) * b j k) := by
            rw [← hS v, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k, ∑ m, (if W.Adj v k then (1 : ℝ) else 0) *
              ((if W.Adj k m then (1 : ℝ) else 0) * b j m) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← hS k, Finset.mul_sum]
        _ = ∑ m, (∑ k, (if W.Adj v k then (1 : ℝ) else 0) *
              (if W.Adj k m then (1 : ℝ) else 0)) * b j m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ m, (3 * ((if v = m then (1 : ℝ) else 0) * b j m)
              - 2 * ((if W.Adj v m then (1 : ℝ) else 0) * b j m) + 3 * b j m) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hA]; ring
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ← Finset.mul_sum, hS v]
            simp
    have hpos : 0 < (5 - μ j) * (9 - μ j) := mul_pos (by linarith) (by linarith)
    refine ⟨3 * (∑ k, b j k) / ((5 - μ j) * (9 - μ j)), fun v => ?_⟩
    rw [eq_div_iff hpos.ne']
    linarith [hSS v]
  obtain ⟨c, hc⟩ := hconst _ hlt
  obtain ⟨c', hc'⟩ := hconst _ hlt'
  have h1 := horth ⟨15 - 2, by norm_num⟩ ⟨15 - 2, by norm_num⟩
  have h2 := horth 14 14
  have h3 := horth ⟨15 - 2, by norm_num⟩ 14
  rw [ite_eq_right (by decide)] at h3
  simp only [dotProduct, hc, hc', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ite_true, nsmul_eq_mul] at h1 h2 h3
  have : c * c' = 0 := by push_cast at h3; linarith
  rcases mul_eq_zero.1 this with h | h
  · rw [h] at h1; simp at h1
  · rw [h] at h2; simp at h2

/-! ### Triangle-free 6-regular graphs on 15 vertices -/

section TriangleFree

variable (G : SimpleGraph (Fin 15))

open Classical in
/-- Such a graph has a closed walk of length five (otherwise it would be bipartite, with two
sides of equal size). -/
lemma exists_five_walk (hG : Reg 6 G) (htri : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z) :
    ∃ c : Fin 5 → Fin 15, ∀ i, G.Adj (c i) (c (i + 1)) := by
  by_contra hno
  have hno' : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a := by
    intro a b c d e h1 h2 h3 h4 h5
    refine hno ⟨![a, b, c, d, e], fun i => ?_⟩
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  have hdeg : ∀ v, #(G.neighborFinset v) = 6 := hG
  obtain ⟨u, hu⟩ : (G.neighborFinset 0).Nonempty := by
    rw [← Finset.card_pos, hdeg]; norm_num
  rw [SimpleGraph.mem_neighborFinset] at hu
  let P : Fin 15 → Prop := fun x => ∃ y, G.Adj x y ∧ G.Adj y 0
  let Q : Fin 15 → Prop := fun x => ∃ y, G.Adj x y ∧ G.Adj y u
  have hPQ : ∀ x, P x → ¬ Q x := by
    rintro x ⟨y, h1, h2⟩ ⟨z, h3, h4⟩
    exact hno' x y 0 u z h1 h2 hu h4.symm h3.symm
  have hcov : ∀ x, ¬ P x → Q x := by
    intro x hP
    by_contra hQ
    have hd1 : Disjoint (G.neighborFinset 0) (G.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      rw [SimpleGraph.mem_neighborFinset] at h1 h2
      exact htri 0 u z hu h2 h1
    have hd2 : Disjoint (G.neighborFinset x) (G.neighborFinset 0 ∪ G.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at h2
      rw [SimpleGraph.mem_neighborFinset] at h1
      rcases h2 with h2 | h2
      · exact hP ⟨z, h1, h2.symm⟩
      · exact hQ ⟨z, h1, h2.symm⟩
    have := Finset.card_le_univ
      (G.neighborFinset x ∪ (G.neighborFinset 0 ∪ G.neighborFinset u))
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hdeg, hdeg, hdeg,
      Fintype.card_fin] at this
    omega
  have hPi : ∀ x y, G.Adj x y → P x → ¬ P y := by
    rintro x y h ⟨a, h1, h2⟩ ⟨b, h3, h4⟩
    exact hno' x a 0 b y h1 h2 h4.symm h3.symm h.symm
  have hQi : ∀ x y, G.Adj x y → Q x → ¬ Q y := by
    rintro x y h ⟨a, h1, h2⟩ ⟨b, h3, h4⟩
    exact hno' x a u b y h1 h2 h4.symm h3.symm h.symm
  have hcount : ∑ x ∈ univ.filter P, #(G.neighborFinset x)
      = ∑ y ∈ univ.filter (fun y => ¬ P y), #(G.neighborFinset y) := by
    have e1 : ∀ x ∈ univ.filter P, #(G.neighborFinset x)
        = ∑ y ∈ univ.filter (fun y => ¬ P y), if G.Adj x y then 1 else 0 := by
      intro x hx
      rw [Finset.card_eq_sum_ones, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y
      · simp [h, hPi x y h (Finset.mem_filter.1 hx).2]
      · simp [h]
    have e2 : ∀ y ∈ univ.filter (fun y => ¬ P y), #(G.neighborFinset y)
        = ∑ x ∈ univ.filter P, if G.Adj x y then 1 else 0 := by
      intro y hy
      rw [Finset.card_eq_sum_ones, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : G.Adj y x
      · have hx : P x := by
          by_contra hx
          exact hQi y x h (hcov y (Finset.mem_filter.1 hy).2) (hcov x hx)
        simp only [h, h.symm, ite_true]
        exact (ite_eq_left hx).symm
      · have h' : ¬ G.Adj x y := fun h' => h h'.symm
        simp [h, h']
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_comm]
  simp only [hdeg, Finset.sum_const, smul_eq_mul] at hcount
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 15))) P
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

open Classical in
/-- Every triangle-free 6-regular graph on 15 vertices has algebraic connectivity below 5
(it is the blow-up of the 5-cycle). -/
lemma algConn_triangleFree (hG : Reg 6 G)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z) : algConn (by norm_num) G < 5 := by
  obtain ⟨c, hc⟩ := exists_five_walk G hG htri
  have hdeg : ∀ v, #(G.neighborFinset v) = 6 := hG
  have comb : ∀ s : Finset (Fin 5), (∀ i ∈ s, i + 1 ∉ s) → #s ≤ 2 ∧
      (#s = 2 → ∃ t : Fin 5, ∀ i, i ∈ s ↔ i = t + 1 ∨ i = t - 1) := by decide
  let N : Fin 15 → Finset (Fin 5) := fun v => univ.filter fun i => G.Adj (c i) v
  have hN : ∀ v, ∀ i ∈ N v, i + 1 ∉ N v := by
    intro v i h1 h2
    have h1 := (Finset.mem_filter.1 h1).2
    have h2 := (Finset.mem_filter.1 h2).2
    exact htri _ _ _ (hc i) h2 h1
  have hsum : ∑ v, #(N v) = 30 := by
    have e : ∀ v, #(N v) = ∑ i : Fin 5, if G.Adj (c i) v then 1 else 0 := by
      intro v; exact Finset.card_filter _ _
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_comm]
    have e' : ∀ i : Fin 5, (∑ v, if G.Adj (c i) v then 1 else 0) = 6 := by
      intro i
      rw [← hdeg (c i), SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
    rw [Finset.sum_congr rfl fun i _ => e' i]
    simp
  have hN2 : ∀ v, #(N v) = 2 := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := fun v => #(N v)) (g := fun _ => 2)
      (fun v _ => (comb _ (hN v)).1)).1 (by rw [hsum]; simp)
    exact fun v => h v (Finset.mem_univ v)
  choose t ht using fun v => (comb _ (hN v)).2 (hN2 v)
  have htt : ∀ v i, G.Adj (c i) v ↔ i = t v + 1 ∨ i = t v - 1 := by
    intro v i
    rw [← ht v i]; simp [N]
  let k : Fin 5 → ℕ := fun i => #(univ.filter fun v => t v = i)
  have hpair : ∀ i, #(univ.filter fun v => t v = i - 1 ∨ t v = i + 1) = k (i - 1) + k (i + 1) := by
    intro i
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro v h1 h2
    have h1 := (Finset.mem_filter.1 h1).2
    have h2 := (Finset.mem_filter.1 h2).2
    have hne : ∀ i : Fin 5, i - 1 ≠ i + 1 := by decide
    exact hne i (h1.symm.trans h2)
  have hk6 : ∀ i, k (i - 1) + k (i + 1) = 6 := by
    intro i
    rw [← hpair, ← hdeg (c i), SimpleGraph.neighborFinset_eq_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htt]
    generalize t v = s
    revert i s; decide
  have hk : ∀ i, k i = 3 := by
    have h0 := hk6 0
    have h1 := hk6 1
    have h2 := hk6 2
    have h3 := hk6 3
    have h4 := hk6 4
    have r : ((0 : Fin 5) - 1 = 4) ∧ ((0 : Fin 5) + 1 = 1) ∧ ((1 : Fin 5) - 1 = 0) ∧
      ((1 : Fin 5) + 1 = 2) ∧ ((2 : Fin 5) - 1 = 1) ∧ ((2 : Fin 5) + 1 = 3) ∧
      ((3 : Fin 5) - 1 = 2) ∧ ((3 : Fin 5) + 1 = 4) ∧ ((4 : Fin 5) - 1 = 3) ∧
      ((4 : Fin 5) + 1 = 0) := by decide
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := r
    rw [r1, r2] at h0
    rw [r3, r4] at h1
    rw [r5, r6] at h2
    rw [r7, r8] at h3
    rw [r9, r10] at h4
    intro i
    fin_cases i
    · change k 0 = 3; omega
    · change k 1 = 3; omega
    · change k 2 = 3; omega
    · change k 3 = 3; omega
    · change k 4 = 3; omega
  have hnb : ∀ v, G.neighborFinset v = univ.filter fun u => t u = t v - 1 ∨ t u = t v + 1 := by
    intro v
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have hdis : ∀ i, ¬ ((i = t v + 1 ∨ i = t v - 1) ∧ (i = t u + 1 ∨ i = t u - 1)) := by
        rintro i ⟨h1, h2⟩
        exact htri _ _ _ ((htt v i).2 h1) hu ((htt u i).2 h2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      revert hdis
      generalize t v = p
      generalize t u = q
      revert p q; decide
    · rw [hpair, hdeg, hk6]
  have hfib : ∀ F : Fin 5 → ℝ, ∑ v, F (t v) = ∑ i, 3 * F i := by
    intro F
    rw [← Finset.sum_fiberwise univ t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F i)
      (fun v hv => by rw [(Finset.mem_filter.1 hv).2])]
    have : #(univ.filter fun v => t v = i) = 3 := hk i
    rw [Finset.sum_const, this]; simp
  let w : Fin 5 → ℝ := ![2, 1, -2, -2, 1]
  have hnbs : ∀ v, ∑ u ∈ G.neighborFinset v, w (t u) = 3 * (w (t v - 1) + w (t v + 1)) := by
    intro v
    rw [hnb, Finset.sum_filter,
      hfib (fun i => if i = t v - 1 ∨ i = t v + 1 then w i else 0)]
    generalize t v = p
    have hne : ∀ i : Fin 5, i - 1 ≠ i + 1 := by decide
    have hs : ∀ i : Fin 5, (3 : ℝ) * (if i = p - 1 ∨ i = p + 1 then w i else 0)
        = (if i = p - 1 then 3 * w i else 0) + (if i = p + 1 then 3 * w i else 0) := by
      intro i
      by_cases h1 : i = p - 1
      · have h2 : ¬ i = p + 1 := fun h2 => hne p (h1.symm.trans h2)
        simp only [h1, true_or, ite_true, hne p, ite_false, add_zero]
      · by_cases h2 : i = p + 1
        · simp only [h2, or_true, ite_true, (hne p).symm, ite_false, zero_add]
        · simp only [h1, h2, or_self, ite_false, mul_zero, add_zero]
    rw [Finset.sum_congr rfl fun i _ => hs i, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    ring
  refine algConn_lt (by norm_num) G (by norm_num) (fun v => w (t v)) ?_ ?_
  · simp only [dotProduct, Pi.one_apply, one_mul]
    rw [hfib w]
    simp [Fin.sum_univ_five, w]; norm_num
  · have e : ∀ v, (G.lapMatrix ℝ *ᵥ fun v => w (t v)) v
        = 6 * w (t v) - 3 * (w (t v - 1) + w (t v + 1)) := by
      intro v
      rw [SimpleGraph.lapMatrix_mulVec_apply, hnbs]
      have hd : (G.degree v : ℝ) = 6 := by exact_mod_cast hG v
      rw [hd]
    simp only [dotProduct, e]
    rw [hfib fun i => w i * (6 * w i - 3 * (w (i - 1) + w (i + 1))), hfib fun i => w i * w i]
    have r : ((0 : Fin 5) - 1 = 4) ∧ ((0 : Fin 5) + 1 = 1) ∧ ((1 : Fin 5) - 1 = 0) ∧
      ((1 : Fin 5) + 1 = 2) ∧ ((2 : Fin 5) - 1 = 1) ∧ ((2 : Fin 5) + 1 = 3) ∧
      ((3 : Fin 5) - 1 = 2) ∧ ((3 : Fin 5) + 1 = 4) ∧ ((4 : Fin 5) - 1 = 3) ∧
      ((4 : Fin 5) + 1 = 0) := by decide
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := r
    rw [Fin.sum_univ_five, Fin.sum_univ_five, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    have w0 : w 0 = 2 := rfl
    have w1 : w 1 = 1 := rfl
    have w2 : w 2 = -2 := rfl
    have w3 : w 3 = -2 := rfl
    have w4 : w 4 = 1 := rfl
    rw [w0, w1, w2, w3, w4]; norm_num

end TriangleFree

/-! ### Girth -/

lemma egirth_le_three {n : ℕ} {G : SimpleGraph (Fin n)} {x y z : Fin n} (h1 : G.Adj x y)
    (h2 : G.Adj y z) (h3 : G.Adj x z) : G.egirth ≤ 3 := by
  have hc : (SimpleGraph.Walk.cons h1 (.cons h2 (.cons h3.symm .nil))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    simp [h1.ne, h2.ne, h3.ne, h1.ne', h2.ne', h3.ne']
  simpa using hc.egirth_le_length

lemma triangleFree_of_four_le {n : ℕ} {G : SimpleGraph (Fin n)} (h : 4 ≤ G.egirth) :
    ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z := by
  intro x y z h1 h2 h3
  have := h.trans (egirth_le_three h1 h2 h3)
  exact absurd this (by decide)

lemma W_egirth : W.egirth = 3 :=
  le_antisymm (egirth_le_three (x := 0) (y := 9) (z := 14) (by decide) (by decide) (by decide))
    SimpleGraph.three_le_egirth

lemma B_egirth : B.egirth = 4 := by
  apply le_antisymm
  · have h1 : B.Adj 0 1 := by decide
    have h2 : B.Adj 1 5 := by decide
    have h3 : B.Adj 5 6 := by decide
    have h4 : B.Adj 6 0 := by decide
    have hc : (SimpleGraph.Walk.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      simp
    simpa using hc.egirth_le_length
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3 := hw.three_le_length
    by_contra hlt
    have hl : w.length = 3 := by
      have : w.length < 4 := by
        by_contra h
        exact hlt (by exact_mod_cast (not_lt.1 h))
      omega
    have htri : ∀ x y z, B.Adj x y → B.Adj y z → ¬ B.Adj z x := by decide
    match w, hl with
    | .cons h1 (.cons h2 (.cons h3 .nil)), _ => exact htri _ _ _ h1 h2 h3

/-! ### Conclusion -/

lemma exists_isF (g : ℕ) (G : SimpleGraph (Fin 15)) (hG : Reg 6 G) (hg : G.egirth = g) :
    ∃ a, IsF (n := 15) (by norm_num) 6 g a := by
  obtain ⟨M, ⟨hM1, hM2⟩, hM⟩ := Set.exists_max_image
    {G : SimpleGraph (Fin 15) | Reg 6 G ∧ G.egirth = g} (algConn (by norm_num)) (Set.toFinite _)
    ⟨G, hG, hg⟩
  refine ⟨_, ⟨M, hM1, hM2, rfl⟩, ?_⟩
  rintro x ⟨H, h1, h2, rfl⟩
  exact hM H ⟨h1, h2⟩

theorem not_conjecture61 : ¬ Conjecture61 := by
  intro h
  obtain ⟨M, hM1, hM⟩ := Set.exists_max_image
    {G : SimpleGraph (Fin 15) | Reg 6 G} (algConn (by norm_num)) (Set.toFinite _) ⟨W, W_reg⟩
  have h4 := h 6 15 (by norm_num) M hM1 (fun H hH => hM H hH) B B_reg
  rw [B_egirth] at h4
  have h5 := algConn_triangleFree M hM1 (triangleFree_of_four_le h4)
  have h6 := hM W W_reg
  have h7 := five_le_algConn_W
  linarith

theorem not_conjecture62 : ¬ Conjecture62 := by
  intro h
  obtain ⟨a, ha⟩ := exists_isF 3 W W_reg (by simpa using W_egirth)
  obtain ⟨b, hb⟩ := exists_isF 4 B B_reg (by simpa using B_egirth)
  have hab := h 6 15 (by norm_num) 3 4 a b (by norm_num) ha hb
  have h1 : algConn (by norm_num) W ≤ a := ha.2 ⟨W, W_reg, by simpa using W_egirth, rfl⟩
  obtain ⟨M, hM1, hM2, rfl⟩ := hb.1
  have h5 := algConn_triangleFree M hM1 (triangleFree_of_four_le (by rw [hM2]; rfl))
  have h7 := five_le_algConn_W
  linarith

/-- Both conjectures are false, with counterexample `d = 6`, `n = 15`. -/
theorem solution : ¬ Statement := by
  rintro (h | h)
  · exact not_conjecture61 h
  · exact not_conjecture62 h

/-! ### Added by the MEANING review: reading-independent form -/

/-- EVERY maximiser of the algebraic connectivity among 6-regular graphs of order 15 has girth 3,
while a graph of girth 4 exists. This refutes 6.1 also when "the graph" is read as "some graph". -/
theorem every_maximiser_has_girth_three (M : SimpleGraph (Fin 15)) (hM : Reg 6 M)
    (hmax : ∀ H : SimpleGraph (Fin 15), Reg 6 H → algConn (by norm_num) H ≤ algConn (by norm_num) M) :
    M.egirth = 3 ∧ Reg 6 B ∧ B.egirth = 4 := by
  refine ⟨le_antisymm ?_ SimpleGraph.three_le_egirth, B_reg, B_egirth⟩
  by_contra h
  have h4 : 4 ≤ M.egirth := by
    have := Order.add_one_le_of_lt (not_le.1 h)
    simpa [show (3 : ℕ∞) + 1 = 4 from rfl] using this
  have h5 := algConn_triangleFree M hM (triangleFree_of_four_le h4)
  linarith [hmax W W_reg, five_le_algConn_W]

/-- Conjecture 6.1 with "some maximiser has maximum girth". -/
def Conjecture61Exists : Prop :=
  ∀ (d n : ℕ) (hn : 2 ≤ n), (∃ G : SimpleGraph (Fin n), Reg d G) →
    ∃ G : SimpleGraph (Fin n), Reg d G ∧ (∀ H, Reg d H → algConn hn H ≤ algConn hn G) ∧
      ∀ H : SimpleGraph (Fin n), Reg d H → H.egirth ≤ G.egirth

theorem not_conjecture61Exists : ¬ Conjecture61Exists := by
  intro h
  obtain ⟨M, h1, h2, h3⟩ := h 6 15 (by norm_num) ⟨W, W_reg⟩
  have h4 := h3 B B_reg
  rw [B_egirth, (every_maximiser_has_girth_three M h1 h2).1] at h4
  exact absurd h4 (by decide)

#print axioms every_maximiser_has_girth_three
#print axioms not_conjecture61Exists

end Swarm
