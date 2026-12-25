import Mathlib

namespace Swarm

open SimpleGraph

/-- An edge colouring `c` of `G` with `k` colours is *woody* if no cycle of `G` is
monochromatic. -/
def IsWoody {V : Type} (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle →
    ¬ ∃ a : Fin k, ∀ e : G.edgeSet, e.1 ∈ p.edges → c e = a

/-- An edge colouring `c` of `G` with `k` colours is *strongly woody* if no broken cycle of `G`
is monochromatic. A broken cycle is `C - e`, where `C` is a cycle of `G` and `e` is an edge
of `C`. -/
def IsStronglyWoody {V : Type} (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → ∀ e ∈ p.edges,
    ¬ ∃ a : Fin k, ∀ f : G.edgeSet, f.1 ∈ p.edges → f.1 ≠ e → c f = a

/-- The arboricity `arb(G)`: the least number of colours in a woody edge colouring. -/
noncomputable def arb {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : G.edgeSet → Fin k, IsWoody G c}

/-- The strong arboricity `ζ(G)`: the least number of colours in a strongly woody edge
colouring. -/
noncomputable def zeta {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : G.edgeSet → Fin k, IsStronglyWoody G c}

/-- Conjecture 4 of T. Bartnicki, S. Czerwiński, J. Grytczuk, Z. Miechowicz, "Strong arboricity
of graphs" (arXiv:2303.08771): for every integer `k` there is an integer `g(k)` such that every
(finite simple) graph `G` with `arb(G) ≤ k` and girth at least `g(k)` satisfies
`ζ(G) = arb(G)`. The girth is `SimpleGraph.egirth`, which is infinite for forests. -/
def Statement : Prop :=
  ∀ k : ℕ, ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    arb G ≤ k → (g : ℕ∞) ≤ G.egirth → zeta G = arb G

/-- A colouring with pairwise distinct colours is strongly woody. -/
lemma stronglyWoody_of_injective {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : G.edgeSet → Fin k) (hc : Function.Injective c) : IsStronglyWoody G c := by
  classical
  rintro v p hp e he ⟨a, ha⟩
  have h3 : 3 ≤ p.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]
    exact hp.three_le_length
  have h2 : 1 < (p.edges.toFinset.erase e).card := by
    rw [Finset.card_erase_of_mem (by simpa using he)]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
  simp only [Finset.mem_erase, List.mem_toFinset] at hx hy
  have h1 := ha ⟨x, p.edges_subset_edgeSet hx.2⟩ hx.2 hx.1
  have h1' := ha ⟨y, p.edges_subset_edgeSet hy.2⟩ hy.2 hy.1
  exact hxy (congrArg Subtype.val (hc (h1.trans h1'.symm)))

/-- The minimum defining `ζ` is attained, and extra colours do no harm. -/
lemma exists_stronglyWoody {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (h : zeta G ≤ k) : ∃ c : G.edgeSet → Fin k, IsStronglyWoody G c := by
  classical
  have hne : {k : ℕ | ∃ c : G.edgeSet → Fin k, IsStronglyWoody G c}.Nonempty :=
    ⟨_, Fintype.equivFin G.edgeSet, stronglyWoody_of_injective G _ (Equiv.injective _)⟩
  obtain ⟨c, hc⟩ := Nat.sInf_mem hne
  refine ⟨fun e => Fin.castLE h (c e), ?_⟩
  rintro v p hp e he ⟨a, ha⟩
  have h3 : 3 ≤ p.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]
    exact hp.three_le_length
  have h2 : 0 < (p.edges.toFinset.erase e).card := by
    rw [Finset.card_erase_of_mem (by simpa using he)]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
  simp only [Finset.mem_erase, List.mem_toFinset] at hx
  refine hc v p hp e he ⟨c ⟨x, p.edges_subset_edgeSet hx.2⟩, fun f hf hfe => ?_⟩
  exact Fin.castLE_injective h
    ((ha f hf hfe).trans (ha ⟨x, p.edges_subset_edgeSet hx.2⟩ hx.2 hx.1).symm)

/-- The union of two forests has arboricity at most two. -/
lemma arb_le_two {V : Type} (P T : SimpleGraph V) (hP : P.IsAcyclic) (hT : T.IsAcyclic) :
    arb (P ⊔ T) ≤ 2 := by
  classical
  apply Nat.sInf_le
  refine ⟨fun e => if e.1 ∈ P.edgeSet then 0 else 1, ?_⟩
  rintro v p hp ⟨a, ha⟩
  by_cases h0 : a = 0
  · have hall : ∀ e ∈ p.edges, e ∈ P.edgeSet := by
      intro e he
      have := ha ⟨e, p.edges_subset_edgeSet he⟩ he
      by_contra hn
      simp [hn, h0] at this
    exact hP _ (hp.transfer hall)
  · have hall : ∀ e ∈ p.edges, e ∈ T.edgeSet := by
      intro e he
      have h1 := ha ⟨e, p.edges_subset_edgeSet he⟩ he
      have h2 := p.edges_subset_edgeSet he
      rw [edgeSet_sup] at h2
      rcases h2 with h2 | h2
      · simp [h2] at h1; exact absurd h1.symm h0
      · exact h2
    exact hT _ (hp.transfer hall)

/-- The colour class of colour `i`. -/
def colourClass {V : Type} (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) (i : Fin k) :
    SimpleGraph V :=
  fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = i}

lemma mem_colourClass {V : Type} (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k)
    (i : Fin k) (e : Sym2 V) :
    e ∈ (colourClass G c i).edgeSet ↔ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = i := by
  unfold colourClass
  rw [edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro ⟨h, h'⟩; exact ⟨⟨h, h'⟩, fun hd => G.not_isDiag_of_mem_edgeSet h (by simpa using hd)⟩

/-- Key counting argument: the union of two edge-disjoint spanning trees on at least two
vertices has no strongly woody colouring with two colours. -/
lemma no_two_colouring {V : Type} [Fintype V] [Nontrivial V] (P T G : SimpleGraph V)
    (hG : G = P ⊔ T) (hP : P.IsTree) (hT : T.IsTree) (hd : Disjoint P.edgeSet T.edgeSet)
    (c : G.edgeSet → Fin 2) (hc : IsStronglyWoody G c) : False := by
  classical
  have hac : ∀ i, (colourClass G c i).IsAcyclic := by
    intro i v p hp
    have hall : ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e he =>
      ((mem_colourClass G c i e).1 (p.edges_subset_edgeSet he)).1
    have hp' := hp.transfer hall
    have hlen := hp.three_le_length
    obtain ⟨e, he⟩ : ∃ e, e ∈ p.edges := by
      apply List.exists_mem_of_length_pos
      rw [Walk.length_edges]; omega
    refine hc v _ hp' e (by rw [Walk.edges_transfer]; exact he) ⟨i, fun f hf _ => ?_⟩
    rw [Walk.edges_transfer] at hf
    exact ((mem_colourClass G c i f.1).1 (p.edges_subset_edgeSet hf)).2
  have hun : G.edgeSet = (colourClass G c 0).edgeSet ∪ (colourClass G c 1).edgeSet := by
    ext e
    rw [Set.mem_union, mem_colourClass, mem_colourClass]
    constructor
    · intro h
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (c ⟨e, h⟩) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have h1 : G.edgeSet.ncard = P.edgeSet.ncard + T.edgeSet.ncard := by
    rw [hG, edgeSet_sup, Set.ncard_union_eq hd]
  have h2 : G.edgeSet.ncard ≤
      (colourClass G c 0).edgeSet.ncard + (colourClass G c 1).edgeSet.ncard := by
    rw [hun]; exact Set.ncard_union_le _ _
  have h3 := hP.ncard_edgeSet_add_one
  have h4 := hT.ncard_edgeSet_add_one
  have h5 := (hac 0).ncard_edgeSet_add_one_le_card
  have h6 := (hac 1).ncard_edgeSet_add_one_le_card
  have h7 : 1 < Nat.card V := Finite.one_lt_card
  have ht : (colourClass G c 0).IsTree :=
    isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.2 ⟨hac 0, by omega⟩
  obtain ⟨e, he⟩ : (colourClass G c 1).edgeSet.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; omega
  induction e using Sym2.ind with
  | _ u v =>
  obtain ⟨hadj, hcol⟩ := (mem_colourClass G c 1 _).1 he
  obtain ⟨q, hq, -⟩ := ht.existsUnique_path v u
  have hall : ∀ e ∈ q.edges, e ∈ G.edgeSet := fun e he =>
    ((mem_colourClass G c 0 e).1 (q.edges_subset_edgeSet he)).1
  have hnot : s(u, v) ∉ q.edges := by
    intro h
    obtain ⟨_, h0⟩ := (mem_colourClass G c 0 _).1 (q.edges_subset_edgeSet h)
    rw [hcol] at h0
    exact absurd h0 (by decide)
  have hadj' : G.Adj u v := hadj
  have hcyc : (Walk.cons hadj' (q.transfer G hall)).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨hq.transfer hall, by simpa using hnot⟩
  refine hc u _ hcyc s(u, v) (by simp) ⟨0, fun f hf hfe => ?_⟩
  rw [Walk.edges_cons, List.mem_cons, Walk.edges_transfer] at hf
  rcases hf with hf | hf
  · exact absurd hf hfe
  · exact ((mem_colourClass G c 0 f.1).1 (q.edges_subset_edgeSet hf)).2

/-- Adding an edge between two far apart vertices creates no short cycle. -/
lemma cycle_sup_edge {V : Type} (G : SimpleGraph V) (a b : V) (L : ℕ)
    (hG : ∀ v (p : G.Walk v v), p.IsCycle → L ≤ p.length)
    (hab : ∀ p : G.Walk a b, L ≤ p.length) :
    ∀ v (p : (G ⊔ edge a b).Walk v v), p.IsCycle → L ≤ p.length := by
  classical
  intro v p hp
  have key : ∀ {x y : V} (q : (G ⊔ edge a b).Walk x y), s(a, b) ∉ q.edges →
      ∀ e ∈ q.edges, e ∈ G.edgeSet := by
    intro x y q hq e he
    have h := q.edges_subset_edgeSet he
    rw [edgeSet_sup] at h
    rcases h with h | h
    · exact h
    · have := edgeSet_edge_subset h
      rw [Set.mem_singleton_iff] at this
      exact absurd (this ▸ he) hq
  by_cases hmem : s(a, b) ∈ p.edges
  · have ha : a ∈ p.support := p.fst_mem_support_of_mem_edges hmem
    have hc := hp.rotate ha
    have hlen : (p.rotate a ha).length = p.length := by
      rw [← Walk.length_edges, ← Walk.length_edges]
      exact (p.rotate_edges a ha).perm.length_eq
    have hmem' : s(a, b) ∈ (p.rotate a ha).edges := (p.rotate_edges a ha).perm.mem_iff.2 hmem
    generalize p.rotate a ha = c at hc hlen hmem'
    have hb : b ∈ c.support := c.snd_mem_support_of_mem_edges hmem'
    have hspec := c.take_spec hb
    have hl : (c.takeUntil b hb).length + (c.dropUntil b hb).length = c.length := by
      rw [← Walk.length_append, hspec]
    have hnd := hc.edges_nodup
    rw [← hspec, Walk.edges_append, List.nodup_append] at hnd
    by_cases h1 : s(a, b) ∈ (c.takeUntil b hb).edges
    · have h2 : s(a, b) ∉ (c.dropUntil b hb).edges := fun h => hnd.2.2 _ h1 _ h rfl
      have := hab ((c.dropUntil b hb).transfer G (key _ h2)).reverse
      rw [Walk.length_reverse, Walk.length_transfer] at this
      omega
    · have := hab ((c.takeUntil b hb).transfer G (key _ h1))
      rw [Walk.length_transfer] at this
      omega
  · have := hG v _ (hp.transfer (key p hmem))
    rwa [Walk.length_transfer] at this

/-- Balls are small in graphs of maximum degree at most five. -/
lemma ball_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 5) (r : ℕ) (v : V) :
    ∃ B : Finset V, B.card ≤ 6 ^ r ∧ ∀ w (p : G.Walk v w), p.length ≤ r → w ∈ B := by
  induction r generalizing v with
  | zero =>
    refine ⟨{v}, by simp, fun w p hp => ?_⟩
    have := Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)
    simp [this]
  | succ r ih =>
    choose B hB hB' using ih
    refine ⟨(insert v (G.neighborFinset v)).biUnion B, ?_, ?_⟩
    · calc _ ≤ (insert v (G.neighborFinset v)).card * 6 ^ r :=
            Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => hB x)
        _ ≤ 6 * 6 ^ r := by
            apply Nat.mul_le_mul_right
            have := Finset.card_insert_le v (G.neighborFinset v)
            have h := hdeg v
            rw [← card_neighborFinset_eq_degree] at h
            omega
        _ = 6 ^ (r + 1) := by ring
    · intro w p hp
      rw [Finset.mem_biUnion]
      cases p with
      | nil => exact ⟨v, by simp, hB' v v Walk.nil (by simp)⟩
      | cons h q =>
        rename_i x
        refine ⟨x, by simp [h], hB' x w q ?_⟩
        rw [Walk.length_cons] at hp
        omega

/-- A walk in `P ⊔ T` is a walk in `P`, or its part before the first edge of `T` is. -/
lemma walk_split {V : Type} (P T : SimpleGraph V) {u w : V} (p : (P ⊔ T).Walk u w) :
    (∃ q : P.Walk u w, q.length ≤ p.length) ∨
      ∃ x y, T.Adj x y ∧ ∃ q : P.Walk u x, q.length ≤ p.length := by
  induction p with
  | nil => exact Or.inl ⟨Walk.nil, le_rfl⟩
  | cons h p ih =>
    rename_i a b d
    by_cases hT : T.Adj a b
    · exact Or.inr ⟨a, b, hT, Walk.nil, by simp⟩
    · have hP : P.Adj a b := by
        rcases h with h | h
        · exact h
        · exact absurd h hT
      rcases ih with ⟨q, hq⟩ | ⟨x, y, hxy, q, hq⟩
      · exact Or.inl ⟨Walk.cons hP q, by simpa using hq⟩
      · exact Or.inr ⟨x, y, hxy, Walk.cons hP q, by simpa using hq⟩

/-- Greedy construction of the second tree, one vertex at a time in the order `o`. -/
lemma greedy {n L M : ℕ} (hL : 2 ≤ L) (hM : 3 * 6 ^ L ≤ M) {V : Type} [Fintype V]
    [DecidableEq V] (P : SimpleGraph V) [DecidableRel P.Adj] (hP : P.IsAcyclic)
    (hPd : ∀ v, P.degree v ≤ 2) (o : V ≃ Fin n)
    (hsep : ∀ u w, (o u).1 < M → (o w).1 < M → u ≠ w → ∀ p : P.Walk u w, L ≤ p.length)
    (m : ℕ) (hm : m + 1 ≤ n) :
    ∃ T : SimpleGraph V, T.IsAcyclic ∧ T.edgeSet.ncard = m ∧
      (∀ x y, T.Adj x y → (o x).1 < m + 1) ∧ (∀ x, (T.neighborSet x).ncard ≤ 3) ∧
      Disjoint P.edgeSet T.edgeSet ∧
      ∀ v (p : (P ⊔ T).Walk v v), p.IsCycle → L ≤ p.length := by
  classical
  induction m with
  | zero =>
    refine ⟨⊥, isAcyclic_bot, by simp, by simp, by simp, by simp, ?_⟩
    rw [sup_bot_eq]
    exact fun v p hp => absurd hp (hP p)
  | succ m ih =>
    obtain ⟨T, hTa, hTc, hTs, hTd, hTP, hTg⟩ := ih (by omega)
    have hTd' : ∀ x, T.degree x ≤ 3 := by
      intro x
      have := hTd x
      rwa [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    -- the new vertex
    set v : V := o.symm ⟨m + 1, by omega⟩ with hv
    have hov : (o v).1 = m + 1 := by simp [hv]
    have hiso : ∀ y, ¬ T.Adj v y := fun y h => by have := hTs _ _ h; omega
    -- the vertex it is attached to
    obtain ⟨w, hwm, hwd, hwL⟩ : ∃ w, (o w).1 < m + 1 ∧ T.degree w ≤ 2 ∧
        ∀ p : (P ⊔ T).Walk v w, L ≤ p.length := by
      let S : Finset V := Finset.univ.filter (fun x => (o x).1 < m + 1)
      have hS : S.card = m + 1 := by
        have : S.image (fun x => (o x).1) = Finset.range (m + 1) := by
          ext i
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hi
            exact ⟨o.symm ⟨i, by omega⟩, by simpa using hi, by simp⟩
        rw [← Finset.card_range (m + 1), ← this, Finset.card_image_of_injective]
        exact fun x y h => o.injective (Fin.ext h)
      have hsum : ∑ x, T.degree x = 2 * m := by
        rw [sum_degrees_eq_twice_card_edges, ← hTc, ← coe_edgeFinset, Set.ncard_coe_finset]
      have hbig : (S.filter (fun x => ¬ T.degree x ≤ 2)).card * 3 ≤ 2 * m := by
        rw [← hsum]
        calc _ ≤ ∑ x ∈ S.filter (fun x => ¬ T.degree x ≤ 2), T.degree x := by
              rw [← smul_eq_mul]
              apply Finset.card_nsmul_le_sum
              intro x hx
              have := (Finset.mem_filter.1 hx).2
              omega
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => T.degree x ≤ 2)
      by_cases hmM : m + 1 < M
      · have : 0 < (S.filter (fun x => T.degree x ≤ 2)).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.1 this
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨w, hw.1, hw.2, fun p => ?_⟩
        rcases walk_split P T p with ⟨q, hq⟩ | ⟨x, y, hxy, q, hq⟩
        · exact (hsep v w (by omega) (by omega)
            (by rintro h; rw [← h] at hw; omega) q).trans hq
        · have hx := hTs _ _ hxy
          exact (hsep v x (by omega) (by omega)
            (by rintro h; rw [← h] at hx; omega) q).trans hq
      · have hdeg : ∀ x, (P ⊔ T).degree x ≤ 5 := by
          intro x
          have h1 := hPd x
          have h2 := hTd' x
          rw [← card_neighborFinset_eq_degree] at h1 h2 ⊢
          have : (P ⊔ T).neighborFinset x ⊆ P.neighborFinset x ∪ T.neighborFinset x := by
            intro y hy
            simpa using hy
          have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
          omega
        obtain ⟨B, hB, hB'⟩ := ball_card (P ⊔ T) hdeg L v
        have : B.card < (S.filter (fun x => T.degree x ≤ 2)).card := by omega
        obtain ⟨w, hw, hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card this
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨w, hw.1, hw.2, fun p => ?_⟩
        by_contra hlt
        exact hwB (hB' w p (by omega))
    have hvw : v ≠ w := by rintro h; rw [← h] at hwm; omega
    have hnP : ¬ P.Adj v w := by
      intro h
      have := hwL (Walk.cons (Or.inl h : (P ⊔ T).Adj v w) Walk.nil)
      simp at this
      omega
    have hnr : ¬ T.Reachable v w := by
      rintro ⟨p⟩
      cases p with
      | nil => exact hvw rfl
      | cons h _ => exact hiso _ h
    have hes : (T ⊔ edge v w).edgeSet = insert s(v, w) T.edgeSet := by
      rw [edgeSet_sup, edgeSet_edge_of_ne hvw, Set.union_singleton]
    refine ⟨T ⊔ edge v w, hTa.sup_edge_of_not_reachable hnr, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hes, Set.ncard_insert_of_notMem (by exact hiso w), hTc]
    · intro x y h
      rcases h with h | h
      · have := hTs _ _ h; omega
      · rw [edge_adj] at h
        rcases h.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · intro x
      by_cases hxv : x = v
      · have : (T ⊔ edge v w).neighborSet x ⊆ {w} := by
          intro y hy
          rcases hy with h | h
          · exact absurd (hxv ▸ h) (hiso y)
          · rw [edge_adj] at h
            rcases h.1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd (hxv.symm.trans h) hvw
        have := Set.ncard_le_ncard this
        rw [Set.ncard_singleton] at this
        omega
      · by_cases hxw : x = w
        · have : (T ⊔ edge v w).neighborSet x ⊆ insert v (T.neighborSet x) := by
            intro y hy
            rcases hy with h | h
            · exact Or.inr h
            · rw [edge_adj] at h
              rcases h.1 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h hxv
              · exact Or.inl h
          have h1 := Set.ncard_le_ncard this
          have h2 := Set.ncard_insert_le v (T.neighborSet x)
          have h3 : (T.neighborSet x).ncard ≤ 2 := by
            rw [hxw, ← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
            exact hwd
          omega
        · have : (T ⊔ edge v w).neighborSet x ⊆ T.neighborSet x := by
            intro y hy
            rcases hy with h | h
            · exact h
            · rw [edge_adj] at h
              rcases h.1 with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hxv
              · exact absurd h hxw
          exact (Set.ncard_le_ncard this).trans (hTd x)
    · rw [hes, Set.disjoint_insert_right]
      exact ⟨hnP, hTP⟩
    · rw [← sup_assoc]
      exact cycle_sup_edge (P ⊔ T) v w L hTg hwL

/-- Along a walk in a path graph the position changes by at most one per step. -/
lemma path_walk {n : ℕ} {u w : Fin n} (p : (pathGraph n).Walk u w) :
    u.1 ≤ w.1 + p.length ∧ w.1 ≤ u.1 + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [pathGraph_adj] at h
    rw [Walk.length_cons]
    omega

lemma path_degree {n : ℕ} [DecidableRel (pathGraph n).Adj] (v : Fin n) :
    (pathGraph n).degree v ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have h : ((pathGraph n).neighborFinset v).image (fun x : Fin n => x.1) ⊆
      {v.1 + 1, v.1 - 1} := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    rw [mem_neighborFinset, pathGraph_adj] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card h).trans Finset.card_le_two

/-- For every `L` there are two edge-disjoint spanning trees on a common finite vertex set whose
union has no cycle of length less than `L`. -/
lemma exists_trees (L : ℕ) (hL : 2 ≤ L) :
    ∃ (n : ℕ) (P T : SimpleGraph (Fin (n + 2))), P.IsTree ∧ T.IsTree ∧
      Disjoint P.edgeSet T.edgeSet ∧
      ∀ v (p : (P ⊔ T).Walk v v), p.IsCycle → L ≤ p.length := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * 6 ^ L := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by have : 0 < 6 ^ L := by positivity
                         omega
  have h2 : 2 ≤ M * L := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, M * L = n + 2 := ⟨M * L - 2, by omega⟩
  let o : Fin (n + 2) ≃ Fin (L * M) :=
    (finCongr hn.symm).trans (finProdFinEquiv.symm.trans
      ((Equiv.prodComm _ _).trans finProdFinEquiv))
  have ho : ∀ x : Fin (n + 2), (o x).1 = x.1 / L + M * (x.1 % L) := by
    intro x
    simp [o, finProdFinEquiv, Fin.divNat, Fin.modNat]
  have hsep : ∀ u w, (o u).1 < M → (o w).1 < M → u ≠ w →
      ∀ p : (pathGraph (n + 2)).Walk u w, L ≤ p.length := by
    intro u w hu hw huw p
    have hmod : ∀ x : Fin (n + 2), (o x).1 < M → x.1 % L = 0 := by
      intro x hx
      rw [ho] at hx
      by_contra h
      have h0 := Nat.zero_le (x.1 / L)
      have : M * 1 ≤ M * (x.1 % L) := Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero (hmod u hu)
    obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero (hmod w hw)
    have hw' := path_walk p
    rw [ha, hb] at hw'
    rcases lt_trichotomy a b with h | h | h
    · have : L * (a + 1) ≤ L * b := Nat.mul_le_mul_left _ h
      rw [mul_add] at this
      omega
    · exact absurd (Fin.ext (by rw [ha, hb, h])) huw
    · have : L * (b + 1) ≤ L * a := Nat.mul_le_mul_left _ h
      rw [mul_add] at this
      omega
  have hPt : (pathGraph (n + 2)).IsTree := isTree_pathGraph_add_one (n + 1)
  obtain ⟨T, hTa, hTc, -, -, hTP, hTg⟩ := greedy (M := M) hL hM.ge (pathGraph (n + 2))
    (isAcyclic_pathGraph _) path_degree o hsep (n + 1) (by rw [mul_comm, hn])
  refine ⟨n, pathGraph (n + 2), T, hPt, ?_, hTP, hTg⟩
  exact isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.2 ⟨hTa, by simp [hTc]⟩

/-- Conjecture 4 is false (already for `k = 2`). -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨g, hg⟩ := h 2
  obtain ⟨n, P, T, hP, hT, hd, hcyc⟩ := exists_trees (g + 2) (by omega)
  have harb := arb_le_two P T hP.isAcyclic hT.isAcyclic
  have hgirth : (g : ℕ∞) ≤ (P ⊔ T).egirth := by
    rw [le_egirth]
    intro a w hw
    have := hcyc a w hw
    exact_mod_cast (by omega : g ≤ w.length)
  have hz := hg _ (P ⊔ T) harb hgirth
  obtain ⟨c, hc⟩ := exists_stronglyWoody (P ⊔ T) (hz.le.trans harb)
  exact no_two_colouring P T _ rfl hP hT hd c hc

end Swarm
