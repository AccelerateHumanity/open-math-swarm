import Mathlib

/-!
# The maximal phylogenetic density of a graph on `n` vertices tends to one

Conjecture 7.1 of F. Ashworth, O. Clarke, J. Giansiracusa, J. Jones, J. Quijas-Aceves, Y. Ren,
"The phylogenetic rank of a graph", arXiv:2609.19372.

Idea of the proof.  Take a graph `H` without 4-cycles in which every set of `ε n` vertices spans
many edges (an induced subgraph of the affine polarity graph over `ZMod p`), and let `G` be its
complement, which has diameter two.  If `d_G` is a maximum of `k` tree metrics, then for each of
them the pairs at distance two are edges of `H`, and by the four-point condition any two of these
edges share a vertex.  So each tree metric handles only edges at one vertex and at most one more
edge.  Deleting these `k` vertices leaves at most `k ≤ n` edges, hence fewer than `ε n` vertices.
-/

namespace Swarm

open SimpleGraph Finset Filter Topology

/-! ## Definitions -/

/-- A (finite) metric tree: a finite tree in the sense of graph theory, together with a positive
real length for every edge. -/
structure MetricTree where
  /-- the vertex set -/
  Vert : Type
  /-- there are finitely many vertices -/
  fin : Finite Vert
  /-- the underlying graph -/
  graph : SimpleGraph Vert
  /-- the underlying graph is a tree -/
  isTree : graph.IsTree
  /-- the length of an edge -/
  len : Sym2 Vert → ℝ
  /-- edges have positive length -/
  len_pos : ∀ e ∈ graph.edgeSet, 0 < len e

/-- The distance of two vertices of a metric tree: the sum of the lengths of the edges on the
unique path that joins them. -/
noncomputable def MetricTree.dist (Γ : MetricTree) (x y : Γ.Vert) : ℝ :=
  ((Γ.isTree.existsUnique_path x y).choose.edges.map Γ.len).sum

/-- `HasTreeEmbedding G k`: the vertex set of `G` with the shortest-path metric embeds
isometrically into a product `Γ₁ × ⋯ × Γₖ` of `k` metric trees with the supremum metric.

The paper regards a metric tree as a one-dimensional space and allows vertices of `G` to be sent to
interior points of edges.  Such a point becomes a vertex when the edge is subdivided there, which
does not change the metric space, and only finitely many points are needed; so it is no restriction
to send the vertices of `G` to vertices of the trees.  (For `k = 0` the supremum is `0`: the empty
product is a point.) -/
def HasTreeEmbedding {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (Γ : Fin k → MetricTree) (ι : ∀ i, V → (Γ i).Vert),
    ∀ x y : V, (G.dist x y : ℝ) = ⨆ i, (Γ i).dist (ι i x) (ι i y)

/-- The phylogenetic rank `r(G)`: the least `k` such that `G` embeds isometrically into a product
of `k` metric trees with the supremum metric. -/
noncomputable def phylogeneticRank {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | HasTreeEmbedding G k}

/-- The phylogenetic density `ρ(G) = r(G) / |V(G)|`. -/
noncomputable def phylogeneticDensity {V : Type} (G : SimpleGraph V) : ℝ :=
  (phylogeneticRank G : ℝ) / (Nat.card V : ℝ)

/-- Conjecture 7.1 of "The phylogenetic rank of a graph" (arXiv:2609.19372):
`lim_{n → ∞} max_{|V(G)| = n} ρ(G) = 1`, where `G` runs over the connected simple graphs with `n`
vertices.  (For `n ≥ 1` the supremum is over a finite nonempty set, so it is a maximum.) -/
def Statement : Prop :=
  Tendsto (fun n : ℕ => ⨆ G : {G : SimpleGraph (Fin n) // G.Connected}, phylogeneticDensity G.1)
    atTop (𝓝 1)

/-! ## Metric trees satisfy the four-point condition -/

namespace MetricTree

variable (Γ : MetricTree)

lemma dist_eq {x y : Γ.Vert} (p : Γ.graph.Walk x y) (hp : p.IsPath) :
    Γ.dist x y = (p.edges.map Γ.len).sum := by
  have h := Γ.isTree.existsUnique_path x y
  have : h.choose = p := h.unique h.choose_spec.1 hp
  unfold MetricTree.dist
  rw [this]

lemma exists_path (x y : Γ.Vert) : ∃ p : Γ.graph.Walk x y, p.IsPath :=
  (Γ.isTree.existsUnique_path x y).exists

lemma dist_nonneg (x y : Γ.Vert) : 0 ≤ Γ.dist x y := by
  obtain ⟨p, hp⟩ := Γ.exists_path x y
  rw [Γ.dist_eq p hp]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  exact (Γ.len_pos e (p.edges_subset_edgeSet he)).le

lemma dist_self (x : Γ.Vert) : Γ.dist x x = 0 := by
  rw [Γ.dist_eq Walk.nil Walk.IsPath.nil]; simp

lemma dist_comm (x y : Γ.Vert) : Γ.dist x y = Γ.dist y x := by
  obtain ⟨p, hp⟩ := Γ.exists_path x y
  rw [Γ.dist_eq p hp, Γ.dist_eq p.reverse hp.reverse]
  simp [List.map_reverse, List.sum_reverse]

lemma dist_append {x y z : Γ.Vert} (p : Γ.graph.Walk x y) (q : Γ.graph.Walk y z)
    (h : (p.append q).IsPath) : Γ.dist x z = Γ.dist x y + Γ.dist y z := by
  rw [Γ.dist_eq _ h, Γ.dist_eq p h.of_append_left, Γ.dist_eq q h.of_append_right]
  simp [Walk.edges_append]

lemma dist_split {x z y : Γ.Vert} (p : Γ.graph.Walk x z) (hp : p.IsPath) (hy : y ∈ p.support) :
    Γ.dist x z = Γ.dist x y + Γ.dist y z := by
  classical
  apply Γ.dist_append (p.takeUntil y hy) (p.dropUntil y hy)
  rw [Walk.take_spec]; exact hp

/-- The first vertex of a path that lies in a given set. -/
lemma exists_first (S : Set Γ.Vert) {c a : Γ.Vert} (q : Γ.graph.Walk c a) (hq : q.IsPath)
    (ha : a ∈ S) : ∃ m ∈ S, ∃ q' : Γ.graph.Walk c m, q'.IsPath ∧ q'.support ⊆ q.support ∧
      ∀ y ∈ q'.support, y ∈ S → y = m := by
  induction q with
  | nil => exact ⟨_, ha, Walk.nil, Walk.IsPath.nil, by simp, by simp⟩
  | @cons u v w h q ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, hu, Walk.nil, Walk.IsPath.nil, by simp, by simp⟩
    · rw [Walk.cons_isPath_iff] at hq
      obtain ⟨m, hm, q', hq', hsub, hfirst⟩ := ih hq.1 ha
      refine ⟨m, hm, Walk.cons h q', ?_, ?_, ?_⟩
      · rw [Walk.cons_isPath_iff]
        exact ⟨hq', fun hh => hq.2 (hsub hh)⟩
      · intro y hy
        rw [Walk.support_cons] at hy ⊢
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub hy)
      · intro y hy hyS
        rw [Walk.support_cons] at hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hyS hu
        · exact hfirst y hy hyS

lemma append_isPath {c m a : Γ.Vert} (p : Γ.graph.Walk c m) (q : Γ.graph.Walk m a)
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ y ∈ p.support, y ∈ q.support → y = m) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  have hn := hq.support_nodup
  rw [← Walk.cons_tail_support] at hn
  refine ⟨hp.support_nodup, (List.nodup_cons.1 hn).2, ?_⟩
  intro y hy hy'
  have := h y hy (List.mem_of_mem_tail hy')
  subst this
  exact (List.nodup_cons.1 hn).1 hy'

/-- The projection of a point to a path. -/
lemma exists_proj {a b : Γ.Vert} (P : Γ.graph.Walk a b) (hP : P.IsPath) (c : Γ.Vert) :
    ∃ m ∈ P.support, Γ.dist c a = Γ.dist c m + Γ.dist m a ∧
      Γ.dist c b = Γ.dist c m + Γ.dist m b := by
  classical
  obtain ⟨q, hq⟩ := Γ.exists_path c a
  obtain ⟨m, hm, q', hq', -, hfirst⟩ :=
    Γ.exists_first {y | y ∈ P.support} q hq P.start_mem_support
  refine ⟨m, hm, ?_, ?_⟩
  · apply Γ.dist_append q' (P.takeUntil m hm).reverse
    apply Γ.append_isPath _ _ hq' (hP.takeUntil hm).reverse
    intro y hy hy'
    rw [Walk.support_reverse, List.mem_reverse] at hy'
    exact hfirst y hy (P.support_takeUntil_subset_support hm hy')
  · apply Γ.dist_append q' (P.dropUntil m hm)
    apply Γ.append_isPath _ _ hq' (hP.dropUntil hm)
    intro y hy hy'
    exact hfirst y hy (P.support_dropUntil_subset_support hm hy')

lemma dist_triangle (a c b : Γ.Vert) : Γ.dist a b ≤ Γ.dist a c + Γ.dist c b := by
  obtain ⟨P, hP⟩ := Γ.exists_path a b
  obtain ⟨m, hm, h1, h2⟩ := Γ.exists_proj P hP c
  have h3 := Γ.dist_split P hP hm
  have := Γ.dist_nonneg c m
  have := Γ.dist_comm a c
  have := Γ.dist_comm a m
  linarith

/-- The four-point condition (Buneman). -/
lemma four_point (a b c d : Γ.Vert) :
    Γ.dist a b + Γ.dist c d ≤ Γ.dist a c + Γ.dist b d ∨
      Γ.dist a b + Γ.dist c d ≤ Γ.dist a d + Γ.dist b c := by
  classical
  obtain ⟨P, hP⟩ := Γ.exists_path a b
  obtain ⟨m, hm, h1, h2⟩ := Γ.exists_proj P hP c
  obtain ⟨m', hm', h1', h2'⟩ := Γ.exists_proj P hP d
  have s1 := Γ.dist_split P hP hm
  have s2 := Γ.dist_split P hP hm'
  have t1 := Γ.dist_triangle c m d
  have t2 := Γ.dist_triangle m m' d
  have c1 := Γ.dist_comm a c
  have c2 := Γ.dist_comm b c
  have c3 := Γ.dist_comm a d
  have c4 := Γ.dist_comm b d
  have c5 := Γ.dist_comm a m
  have c6 := Γ.dist_comm a m'
  have c7 := Γ.dist_comm m m'
  have c8 := Γ.dist_comm m' d
  have hc : m' ∈ (P.takeUntil m hm).support ∨ m' ∈ (P.dropUntil m hm).support := by
    rw [← Walk.mem_support_append_iff, Walk.take_spec]; exact hm'
  rcases hc with h | h
  · have := Γ.dist_split _ (hP.takeUntil hm) h
    left; linarith
  · have := Γ.dist_split _ (hP.dropUntil hm) h
    right; linarith

end MetricTree

/-! ## Path maps and the upper bound -/

/-- The path with vertices `0, …, N` and all edges of length one. -/
def pathTree (N : ℕ) : MetricTree where
  Vert := Fin (N + 1)
  fin := inferInstance
  graph := pathGraph (N + 1)
  isTree := isTree_pathGraph_add_one N
  len := fun _ => 1
  len_pos := fun _ _ => one_pos

lemma pathGraph_exists_path (N d : ℕ) : ∀ i j : Fin (N + 1), j.val = i.val + d →
    ∃ p : (pathGraph (N + 1)).Walk i j, p.IsPath ∧ p.length = d ∧ ∀ x ∈ p.support, x ≤ j := by
  induction d with
  | zero =>
    intro i j h
    obtain rfl : i = j := Fin.ext (by omega)
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl, by simp⟩
  | succ d ih =>
    intro i j h
    have hj := j.isLt
    obtain ⟨p, hp, hl, hs⟩ := ih i ⟨i.val + d, by omega⟩ rfl
    have hadj : (pathGraph (N + 1)).Adj ⟨i.val + d, by omega⟩ j := by
      rw [pathGraph_adj]; left; simp only; omega
    refine ⟨p.concat hadj, ?_, by simp [hl], ?_⟩
    · apply hp.concat
      intro hh
      have := Fin.le_def.1 (hs _ hh)
      simp only at this
      omega
    · intro x hx
      rw [Walk.support_concat] at hx
      rcases List.mem_append.1 hx with hx | hx
      · have := Fin.le_def.1 (hs _ hx)
        simp only at this
        rw [Fin.le_def]; omega
      · simp at hx; exact hx.le

lemma pathTree_dist_of_le (N : ℕ) (i j : Fin (N + 1)) (h : i ≤ j) :
    (pathTree N).dist i j = (j.val : ℝ) - i.val := by
  rw [Fin.le_def] at h
  obtain ⟨p, hp, hl, -⟩ := pathGraph_exists_path N (j.val - i.val) i j (by omega)
  have h1 : (p.edges.map (fun _ => (1 : ℝ))).sum = (j.val : ℝ) - i.val := by
    simp [hl, Nat.cast_sub h]
  exact ((pathTree N).dist_eq p hp).trans h1

lemma pathTree_dist (N : ℕ) (i j : Fin (N + 1)) :
    (pathTree N).dist i j = |(i.val : ℝ) - j.val| := by
  rcases le_total i j with h | h
  · rw [pathTree_dist_of_le N i j h, abs_sub_comm, abs_of_nonneg]
    have : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
    linarith
  · refine ((pathTree N).dist_comm i j).trans ?_
    rw [pathTree_dist_of_le N j i h, abs_of_nonneg]
    have : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
    linarith

/-- The path maps at all vertices embed a connected graph on `n` vertices into `n` trees. -/
lemma hasTreeEmbedding_card {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    HasTreeEmbedding G n := by
  have hle : ∀ v y : Fin n, G.dist v y < (∑ z, G.dist v z) + 1 := fun v y =>
    Nat.lt_succ_of_le (single_le_sum (f := fun z => G.dist v z) (fun _ _ => Nat.zero_le _)
      (mem_univ y))
  refine ⟨fun v => pathTree (∑ z, G.dist v z), fun v y => (⟨G.dist v y, hle v y⟩ : Fin _), ?_⟩
  intro x y
  have key : ∀ v : Fin n, (pathTree (∑ z, G.dist v z)).dist
      (⟨G.dist v x, hle v x⟩ : Fin _) (⟨G.dist v y, hle v y⟩ : Fin _)
      = |(G.dist v x : ℝ) - G.dist v y| := fun v => pathTree_dist _ _ _
  have : Nonempty (Fin n) := ⟨x⟩
  apply le_antisymm
  · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove x)
    rw [key x]
    simp
  · apply ciSup_le
    intro v
    rw [key v, abs_le]
    have h1 : (G.dist v x : ℝ) ≤ G.dist v y + G.dist y x := by exact_mod_cast hG.dist_triangle
    have h2 : (G.dist v y : ℝ) ≤ G.dist v x + G.dist x y := by exact_mod_cast hG.dist_triangle
    rw [SimpleGraph.dist_comm (u := y)] at h1
    constructor <;> linarith

/-! ## One tree metric covers few edges -/

/-- `NoC4 R`: two different points have at most one common neighbour. -/
def NoC4 {V : Type} (R : V → V → Prop) : Prop :=
  ∀ a b c d, a ≠ b → R a c → R b c → R a d → R b d → c = d

lemma pairs_meet {V : Type} {R : V → V → Prop} (hR : NoC4 R) (Γ : MetricTree) (ι : V → Γ.Vert)
    (hle : ∀ x y, Γ.dist (ι x) (ι y) ≤ 2) (hE : ∀ x y, Γ.dist (ι x) (ι y) = 2 → R x y)
    {a b c d : V} (hab : Γ.dist (ι a) (ι b) = 2) (hcd : Γ.dist (ι c) (ι d) = 2) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  have hs : ∀ x y, Γ.dist (ι x) (ι y) = Γ.dist (ι y) (ι x) := fun x y => Γ.dist_comm _ _
  rcases Γ.four_point (ι a) (ι b) (ι c) (ι d) with h | h
  · have h1 := hle a c
    have h2 := hle b d
    have hac : Γ.dist (ι a) (ι c) = 2 := by linarith
    have hbd : Γ.dist (ι b) (ι d) = 2 := by linarith
    by_cases had : a = d
    · exact Or.inr (Or.inl had)
    · exact Or.inr (Or.inr (Or.inl (hR a d b c had (hE _ _ hab) (hE _ _ (by rw [hs]; exact hbd))
        (hE _ _ hac) (hE _ _ (by rw [hs]; exact hcd)))))
  · have h1 := hle a d
    have h2 := hle b c
    have had : Γ.dist (ι a) (ι d) = 2 := by linarith
    have hbc : Γ.dist (ι b) (ι c) = 2 := by linarith
    by_cases hac : a = c
    · exact Or.inl hac
    · exact Or.inr (Or.inr (Or.inr (hR a c b d hac (hE _ _ hab) (hE _ _ (by rw [hs]; exact hbc))
        (hE _ _ had) (hE _ _ hcd))))

lemma star_plus_edge {V : Type} [Nonempty V] {R : V → V → Prop} (hR : NoC4 R) (Γ : MetricTree)
    (ι : V → Γ.Vert) (hle : ∀ x y, Γ.dist (ι x) (ι y) ≤ 2)
    (hE : ∀ x y, Γ.dist (ι x) (ι y) = 2 → R x y) :
    ∃ s a d : V, ∀ x y, Γ.dist (ι x) (ι y) = 2 →
      x = s ∨ y = s ∨ (x = a ∧ y = d) ∨ (x = d ∧ y = a) := by
  by_cases h0 : ∃ a b, Γ.dist (ι a) (ι b) = 2
  swap
  · push Not at h0
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨v, v, v, fun x y h => absurd h (h0 x y)⟩
  obtain ⟨a, b, hab⟩ := h0
  by_cases h1 : ∀ x y, Γ.dist (ι x) (ι y) = 2 → x = a ∨ y = a
  · exact ⟨a, a, a, fun x y h => (h1 x y h).elim Or.inl fun h => Or.inr (Or.inl h)⟩
  push Not at h1
  have hne : ∀ x y, Γ.dist (ι x) (ι y) = 2 → x ≠ y := by
    rintro x y h rfl
    rw [Γ.dist_self] at h
    norm_num at h
  -- an edge `b d` that avoids `a`
  obtain ⟨d, hbd, hda⟩ : ∃ d, Γ.dist (ι b) (ι d) = 2 ∧ d ≠ a := by
    obtain ⟨x, y, hxy, hx, hy⟩ := h1
    rcases pairs_meet hR Γ ι hle hE hab hxy with h | h | h | h
    · exact absurd h.symm hx
    · exact absurd h.symm hy
    · subst h; exact ⟨y, hxy, hy⟩
    · subst h; exact ⟨x, by rw [Γ.dist_comm]; exact hxy, hx⟩
  refine ⟨b, a, d, fun x y h => ?_⟩
  have m1 := pairs_meet hR Γ ι hle hE hab h
  have m2 := pairs_meet hR Γ ι hle hE hbd h
  have := hne x y h
  grind

/-! ## The affine polarity graph -/

section Polarity

variable {p : ℕ} [Fact p.Prime]

/-- Adjacency (with loops) in the affine polarity graph. -/
def Pol (x y : ZMod p × ZMod p) : Prop := x.2 + y.2 = x.1 * y.1

instance : DecidableRel (Pol (p := p)) := fun x y => by unfold Pol; infer_instance

lemma Pol.symm {x y : ZMod p × ZMod p} (h : Pol x y) : Pol y x := by
  unfold Pol at *; rw [add_comm, h, mul_comm]

lemma noC4_pol : NoC4 (Pol (p := p)) := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ ⟨d, d'⟩ hab h1 h2 h3 h4
  simp only [Pol] at h1 h2 h3 h4
  have h5 : (a - b) * (c - d) = 0 := by linear_combination -h1 + h2 + h3 - h4
  rcases mul_eq_zero.1 h5 with h | h
  · obtain rfl : a = b := sub_eq_zero.1 h
    exact absurd (by rw [show a' = b' by linear_combination h1 - h2]) hab
  · obtain rfl : c = d := sub_eq_zero.1 h
    rw [show c' = d' by linear_combination h1 - h3]

lemma card_nbr (x : ZMod p × ZMod p) : #{y | Pol x y} = p := by
  have : (univ.filter fun y => Pol x y) =
      (univ : Finset (ZMod p)).image (fun c => (c, x.1 * c - x.2)) := by
    ext ⟨c, d⟩
    rw [mem_filter]
    simp only [Pol, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨c, rfl, by linear_combination -h⟩
    · rintro ⟨c', rfl, h⟩; linear_combination -h
  rw [this, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ, ZMod.card]

/-- The number of neighbours of `y` in `U`. -/
def degIn (U : Finset (ZMod p × ZMod p)) (y : ZMod p × ZMod p) : ℕ := #{x ∈ U | Pol x y}

lemma sum_degIn (U : Finset (ZMod p × ZMod p)) : ∑ y, degIn U y = #U * p := by
  unfold degIn
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, card_nbr]
  simp

lemma sum_degIn_sq (U : Finset (ZMod p × ZMod p)) :
    ∑ y, degIn U y ^ 2 ≤ #U * p + #U ^ 2 := by
  have h1 : ∀ y, degIn U y ^ 2 = ∑ x ∈ U, ∑ x' ∈ U, if Pol x y ∧ Pol x' y then 1 else 0 := by
    intro y
    unfold degIn
    rw [card_filter, sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    by_cases h : Pol x y <;> by_cases h' : Pol x' y <;> simp [h, h']
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ x ∈ U, (∑ y, ∑ x' ∈ U, if Pol x y ∧ Pol x' y then 1 else 0) ≤ p + #U := by
    intro x hx
    rw [sum_comm]
    calc (∑ x' ∈ U, ∑ y, if Pol x y ∧ Pol x' y then 1 else 0)
        ≤ ∑ x' ∈ U, ((if x' = x then p else 0) + 1) := by
          refine sum_le_sum fun x' _ => ?_
          rw [← card_filter]
          by_cases h : x' = x
          · subst h
            simp [card_nbr]
          · simp only [h, ite_false, zero_add]
            rw [card_le_one]
            intro c hc d hd
            simp only [mem_filter, mem_univ, true_and] at hc hd
            exact noC4_pol x' x c d h hc.2 hc.1 hd.2 hd.1
      _ = p + #U := by rw [sum_add_distrib]; simp [hx]
  calc _ ≤ ∑ x ∈ U, (p + #U) := sum_le_sum h2
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

/-- The expander mixing inequality for the affine polarity graph. -/
lemma mixing (U : Finset (ZMod p × ZMod p)) :
    ((∑ y ∈ U, degIn U y : ℕ) - (#U : ℝ) ^ 2 / p) ^ 2 ≤ p * (#U : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set u : ℝ := (#U : ℝ) with hu
  have e1 : (∑ y, (degIn U y : ℝ)) = u * p := by
    rw [hu]; exact_mod_cast sum_degIn U
  have e2 : (∑ y, (degIn U y : ℝ) ^ 2) ≤ u * p + u ^ 2 := by
    rw [hu]; exact_mod_cast sum_degIn_sq U
  have e3 : ∑ y : ZMod p × ZMod p, ((degIn U y : ℝ) - u / p) ^ 2 ≤ u * p := by
    have : ∑ y : ZMod p × ZMod p, ((degIn U y : ℝ) - u / p) ^ 2
        = (∑ y, (degIn U y : ℝ) ^ 2) - 2 * (u / p) * (∑ y, (degIn U y : ℝ))
          + (p * p) * (u / p) ^ 2 := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
      rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, mul_sum]
      congr 1
      · congr 1
        exact sum_congr rfl fun _ _ => by ring
      · simp
    rw [this, e1]
    have h3 : 2 * (u / p) * (u * p) = 2 * u ^ 2 := by field_simp
    have h4 : (p * p : ℝ) * (u / p) ^ 2 = u ^ 2 := by field_simp
    rw [h3, h4]; linarith
  have e4 : ((∑ y ∈ U, degIn U y : ℕ) - u ^ 2 / p) = ∑ y ∈ U, ((degIn U y : ℝ) - u / p) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hu]
    push_cast
    ring
  rw [e4]
  calc _ ≤ (#U : ℝ) * ∑ y ∈ U, ((degIn U y : ℝ) - u / p) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ u * ∑ y, ((degIn U y : ℝ) - u / p) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => sq_nonneg _
    _ ≤ u * (u * p) := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = _ := by ring

end Polarity

/-! ## The graphs of large rank -/

section Lower

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The complement of the affine polarity graph, restricted along `f`. -/
def coPol (f : Fin n → ZMod p × ZMod p) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ¬ Pol (f x) (f y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma exists_common (f : Fin n → ZMod p × ZMod p) (hf : Function.Injective f)
    (hn : 2 * p + 2 < n) (x y : Fin n) : ∃ z, (coPol f).Adj x z ∧ (coPol f).Adj z y := by
  classical
  by_contra hcon
  push Not at hcon
  have hc : ∀ v, #{z | Pol (f v) (f z)} ≤ p := by
    intro v
    refine le_trans ?_ (card_nbr (f v)).le
    apply card_le_card_of_injOn f
    · intro z hz; simpa using hz
    · exact hf.injOn
  have hsub : (univ : Finset (Fin n)) ⊆ (({z | Pol (f x) (f z)} : Finset (Fin n)) ∪
      ({z | Pol (f y) (f z)} : Finset (Fin n))) ∪ {x, y} := by
    intro z _
    have := hcon z
    simp only [coPol, mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at *
    by_contra h
    push Not at h
    exact this ⟨Ne.symm h.2.1, h.1.1⟩ ⟨h.2.2, fun h' => h.1.2 h'.symm⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (({z | Pol (f x) (f z)} : Finset (Fin n)) ∪
      ({z | Pol (f y) (f z)} : Finset (Fin n))) {x, y}
  have h3 := card_union_le ({z | Pol (f x) (f z)} : Finset (Fin n))
      ({z | Pol (f y) (f z)} : Finset (Fin n))
  have h4 : #({x, y} : Finset (Fin n)) ≤ 2 := card_le_two
  have h5 := hc x
  have h6 := hc y
  rw [card_univ, Fintype.card_fin] at h1
  omega

lemma coPol_connected (f : Fin n → ZMod p × ZMod p) (hf : Function.Injective f)
    (hn : 2 * p + 2 < n) : (coPol f).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, h1, h2⟩ := exists_common f hf hn x y
  exact h1.reachable.trans h2.reachable

lemma coPol_dist_le (f : Fin n → ZMod p × ZMod p) (hf : Function.Injective f)
    (hn : 2 * p + 2 < n) (x y : Fin n) : (coPol f).dist x y ≤ 2 := by
  obtain ⟨z, h1, h2⟩ := exists_common f hf hn x y
  exact dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))

lemma coPol_dist_eq (f : Fin n → ZMod p × ZMod p) (hf : Function.Injective f)
    (hn : 2 * p + 2 < n) {x y : Fin n} (hxy : x ≠ y) (h : Pol (f x) (f y)) :
    (coPol f).dist x y = 2 := by
  have h1 := coPol_dist_le f hf hn x y
  have h2 : (coPol f).dist x y ≠ 0 := by
    rw [Ne, (coPol_connected f hf hn).dist_eq_zero_iff]; exact hxy
  have h3 : (coPol f).dist x y ≠ 1 := by
    rw [Ne, dist_eq_one_iff_adj]; exact fun h' => h'.2 h
  omega

/-- If the complement of the polarity graph embeds into a product of `k` trees, there is a set `U`
of at least `n - k` vertices that spans few edges of the polarity graph. -/
lemma sparse_set (f : Fin n → ZMod p × ZMod p) (hf : Function.Injective f)
    (hn : 2 * p + 2 < n) {k : ℕ} (hk : HasTreeEmbedding (coPol f) k) :
    ∃ U : Finset (ZMod p × ZMod p), n ≤ #U + k ∧ ∑ y ∈ U, degIn U y ≤ #U + 2 * k := by
  classical
  obtain ⟨Γ, ι, h⟩ := hk
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hR : NoC4 (fun x y : Fin n => Pol (f x) (f y)) := fun a b c d hab h1 h2 h3 h4 =>
    hf (noC4_pol _ _ _ _ (fun h => hab (hf h)) h1 h2 h3 h4)
  have hi : ∀ i x y, (Γ i).dist (ι i x) (ι i y) ≤ (coPol f).dist x y := by
    intro i x y
    rw [h x y]
    exact le_ciSup (f := fun i => (Γ i).dist (ι i x) (ι i y)) (Set.finite_range _).bddAbove i
  have hle : ∀ i x y, (Γ i).dist (ι i x) (ι i y) ≤ 2 := fun i x y =>
    (hi i x y).trans (by exact_mod_cast coPol_dist_le f hf hn x y)
  have hE : ∀ i x y, (Γ i).dist (ι i x) (ι i y) = 2 → Pol (f x) (f y) := by
    intro i x y h2
    by_contra hP
    have hxy : x ≠ y := by
      rintro rfl
      rw [(Γ i).dist_self] at h2
      norm_num at h2
    have h3 : (coPol f).dist x y = 1 := dist_eq_one_iff_adj.2 ⟨hxy, hP⟩
    have := hi i x y
    rw [h2, h3] at this
    norm_num at this
  choose s a d hs using fun i => star_plus_edge hR (Γ i) (ι i) (hle i) (hE i)
  let W : Finset (Fin n) := (univ.image s)ᶜ
  have hW : n ≤ #W + k := by
    have h1 : #(univ.image s) ≤ k := card_image_le.trans (by simp)
    have h2 := card_add_card_compl (univ.image s)
    rw [Fintype.card_fin] at h2
    simp only [W]
    omega
  refine ⟨W.image f, by rwa [card_image_of_injective _ hf], ?_⟩
  -- ordered pairs in `U` that are adjacent
  have e : ∑ y ∈ W.image f, degIn (W.image f) y = #{q ∈ W ×ˢ W | Pol (f q.1) (f q.2)} := by
    rw [sum_image (fun _ _ _ _ h => hf h), card_filter, sum_product_right]
    refine sum_congr rfl fun y _ => ?_
    unfold degIn
    rw [card_filter, sum_image (fun _ _ _ _ h => hf h)]
  rw [e, card_image_of_injective _ hf]
  have hsub : ({q ∈ W ×ˢ W | Pol (f q.1) (f q.2)} : Finset _) ⊆
      W.image (fun x => (x, x)) ∪ (univ.image (fun i => (a i, d i)) ∪
        univ.image (fun i => (d i, a i))) := by
    rintro ⟨x, y⟩ hq
    simp only [mem_filter, mem_product] at hq
    obtain ⟨⟨hx, hy⟩, hP⟩ := hq
    simp only [mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq]
    by_cases hxy : x = y
    · left; exact ⟨x, hx, rfl, hxy⟩
    right
    have h2 := coPol_dist_eq f hf hn hxy hP
    have h3 := h x y
    rw [h2] at h3
    have : Nonempty (Fin k) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      rw [Real.iSup_of_isEmpty] at h3
      norm_num at h3
    obtain ⟨i, hi'⟩ := exists_eq_ciSup_of_finite (f := fun i => (Γ i).dist (ι i x) (ι i y))
    have h4 : (Γ i).dist (ι i x) (ι i y) = 2 := by
      have : (Γ i).dist (ι i x) (ι i y) = ⨆ i, (Γ i).dist (ι i x) (ι i y) := hi'
      rw [this, ← h3]; norm_num
    have hx' : x ≠ s i := by
      rintro rfl; simp [W] at hx
    have hy' : y ≠ s i := by
      rintro rfl; simp [W] at hy
    rcases hs i x y h4 with h5 | h5 | h5 | h5
    · exact absurd h5 hx'
    · exact absurd h5 hy'
    · left; exact ⟨i, h5.1.symm, h5.2.symm⟩
    · right; exact ⟨i, h5.1.symm, h5.2.symm⟩
  refine (card_le_card hsub).trans ?_
  have h1 := card_union_le (W.image (fun x => (x, x))) (univ.image (fun i => (a i, d i)) ∪
        univ.image (fun i => (d i, a i)))
  have h2 := card_union_le (univ.image (fun i => (a i, d i))) (univ.image (fun i => (d i, a i)))
  have h3 : #(W.image (fun x => (x, x))) ≤ #W := card_image_le
  have h4 : #(univ.image (fun i => (a i, d i))) ≤ k := card_image_le.trans (by simp)
  have h5 : #(univ.image (fun i => (d i, a i))) ≤ k := card_image_le.trans (by simp)
  omega

end Lower

/-- The final estimate. -/
lemma estimate {ε P n u k E t : ℝ} (hε : 0 < ε) (ht : 0 < t) (hP : P = t ^ 2) (ht1 : 1 ≤ t)
    (htC : 16 / ε * (2 + 2 / ε) ≤ t) (hnP : P ^ 2 ≤ 16 * n) (hn : 0 < n) (hk : k ≤ n)
    (hu : ε * n < u) (hE : E ≤ u + 2 * k) (hmix : (E - u ^ 2 / P) ^ 2 ≤ P * u ^ 2) : False := by
  have hu0 : 0 < u := lt_trans (by positivity) hu
  have hP0 : 0 < P := by rw [hP]; positivity
  have h1 : u ^ 2 / P - E ≤ t * u := by
    apply le_of_sq_le_sq _ (by positivity : (0 : ℝ) ≤ t * u) |> fun h => h
    calc (u ^ 2 / P - E) ^ 2 = (E - u ^ 2 / P) ^ 2 := by ring
      _ ≤ P * u ^ 2 := hmix
      _ = (t * u) ^ 2 := by rw [hP]; ring
  have h2 : u ^ 2 / P ≤ t * u + u + 2 * n := by linarith
  have h3 : 2 * n ≤ 2 / ε * u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]; nlinarith
  have h4 : u / P * u ≤ (t + 1 + 2 / ε) * u := by
    calc u / P * u = u ^ 2 / P := by ring
      _ ≤ _ := by linarith
  have h5 : u / P ≤ t + 1 + 2 / ε := le_of_mul_le_mul_right h4 hu0
  have h6 : ε * P / 16 < u / P := by
    rw [lt_div_iff₀ hP0]; nlinarith
  have h7 : 2 + 2 / ε ≤ ε / 16 * t := by
    have := mul_le_mul_of_nonneg_left htC (by positivity : 0 ≤ ε / 16)
    calc 2 + 2 / ε = ε / 16 * (16 / ε * (2 + 2 / ε)) := by field_simp
      _ ≤ _ := this
  have h8 : (2 + 2 / ε) * t ≤ ε * P / 16 := by
    calc (2 + 2 / ε) * t ≤ ε / 16 * t * t := mul_le_mul_of_nonneg_right h7 ht.le
      _ = _ := by rw [hP]; ring
  have h9 : 0 < 2 / ε := by positivity
  nlinarith

/-- For large `n` some connected graph on `n` vertices has rank at least `(1 - ε) n`. -/
lemma exists_large (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
    ∃ G : SimpleGraph (Fin n), G.Connected ∧
      ∀ k, HasTreeEmbedding G k → k ≤ n → (1 - ε) * n ≤ k := by
  obtain ⟨M, hM⟩ := exists_nat_ge (16 / ε * (2 + 2 / ε))
  let L := M + 6
  refine ⟨L ^ 4, fun n hn => ?_⟩
  have hL : 6 ≤ L := by simp [L]
  have hs : L ^ 2 ≤ Nat.sqrt n := by rw [Nat.le_sqrt']; calc (L ^ 2) ^ 2 = L ^ 4 := by ring
                                       _ ≤ n := hn
  have hs36 : 36 ≤ Nat.sqrt n := le_trans (by nlinarith) hs
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt n) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hsq' : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hpn : p * p ≤ 16 * n := by nlinarith
  have hnp : n ≤ p * p := by nlinarith
  have hbig : 2 * p + 2 < n := by nlinarith
  refine ⟨by omega, ?_⟩
  obtain ⟨f⟩ : Nonempty (Fin n ↪ ZMod p × ZMod p) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Fintype.card_prod, ZMod.card] using hnp
  refine ⟨coPol f, coPol_connected f f.injective hbig, fun k hk hkn => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU, hEU⟩ := sparse_set f f.injective hbig hk
  have hU' : (n : ℝ) ≤ #U + k := by exact_mod_cast hU
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpL : (L : ℝ) ^ 2 ≤ p := by exact_mod_cast hs.trans hlt.le
  have htL : (L : ℝ) ≤ √(p : ℝ) := Real.le_sqrt_of_sq_le hpL
  have hL6 : (6 : ℝ) ≤ L := by exact_mod_cast hL
  have hLM : (M : ℝ) ≤ L := by exact_mod_cast (by simp [L] : M ≤ L)
  exact estimate (P := p) (n := n) (u := #U) (k := k) (t := √(p : ℝ))
    (E := (∑ y ∈ U, degIn U y : ℕ)) hε (Real.sqrt_pos.2 hp0) (Real.sq_sqrt hp0.le).symm
    (by linarith) (by linarith) (by rw [sq]; exact_mod_cast hpn)
    (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hkn) (by linarith)
    (by exact_mod_cast hEU) (mixing U)

lemma density_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    phylogeneticDensity G ≤ 1 := by
  unfold phylogeneticDensity phylogeneticRank
  have h : sInf {k | HasTreeEmbedding G k} ≤ n := Nat.sInf_le (hasTreeEmbedding_card G hG)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

/-- Conjecture 7.1 holds. -/
theorem solution : Statement := by
  unfold Statement
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_large (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, G, hG, hk⟩ := hN n hn
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have : Nonempty {G : SimpleGraph (Fin n) // G.Connected} := ⟨⟨G, hG⟩⟩
  have hmem : HasTreeEmbedding G (phylogeneticRank G) :=
    Nat.sInf_mem (s := {k | HasTreeEmbedding G k}) ⟨n, hasTreeEmbedding_card G hG⟩
  have h1 := hk _ hmem (Nat.sInf_le (hasTreeEmbedding_card G hG))
  have h2 : 1 - ε / 2 ≤ phylogeneticDensity G := by
    unfold phylogeneticDensity
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, le_div_iff₀ hn0']
    exact h1
  have h3 : phylogeneticDensity G ≤
      ⨆ G : {G : SimpleGraph (Fin n) // G.Connected}, phylogeneticDensity G.1 :=
    le_ciSup (f := fun G : {G : SimpleGraph (Fin n) // G.Connected} => phylogeneticDensity G.1)
      ⟨1, by rintro _ ⟨G, rfl⟩; exact density_le_one G.1 G.2⟩ ⟨G, hG⟩
  have h4 : (⨆ G : {G : SimpleGraph (Fin n) // G.Connected}, phylogeneticDensity G.1) ≤ 1 :=
    ciSup_le fun G => density_le_one G.1 G.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Swarm
