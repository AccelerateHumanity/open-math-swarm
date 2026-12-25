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

/-- Conjecture 2 of T. Bartnicki, S. Czerwiński, J. Grytczuk, Z. Miechowicz, "Strong arboricity
of graphs" (arXiv:2303.08771): every (finite simple) graph `G` satisfies `ζ(G) ≤ 2 arb(G)`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), zeta G ≤ 2 * arb G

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

/-- A criterion for woody colourings: for each colour there is a rank function such that every
vertex has at most one edge of that colour to a vertex of no larger rank. -/
lemma woody_of_rank {V : Type} (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k)
    (r : Fin k → V → ℕ)
    (h : ∀ (i : Fin k) (x y y' : V) (h1 : G.Adj x y) (h2 : G.Adj x y'),
      c ⟨s(x, y), h1⟩ = i → c ⟨s(x, y'), h2⟩ = i → r i y ≤ r i x → r i y' ≤ r i x → y = y') :
    IsWoody G c := by
  classical
  rintro v p hp ⟨i, hi⟩
  obtain ⟨x, hx, hmax⟩ := p.support.toFinset.exists_max_image (r i) ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  have hq := hp.rotate hx
  have hmem : ∀ e, e ∈ (p.rotate x hx).edges → e ∈ p.edges := fun e he =>
    (p.rotate_edges x hx).mem_iff.1 he
  have hnn := hq.not_nil
  have e1 : s(x, (p.rotate x hx).snd) ∈ p.edges :=
    hmem _ (Walk.mk_start_snd_mem_edges hnn)
  have e2 : s(x, (p.rotate x hx).penultimate) ∈ p.edges := by
    rw [Sym2.eq_swap]
    exact hmem _ (Walk.mk_penultimate_end_mem_edges hnn)
  refine hq.snd_ne_penultimate (h i x _ _ (p.edges_subset_edgeSet e1) (p.edges_subset_edgeSet e2)
    (hi _ e1) (hi _ e2) ?_ ?_)
  · exact hmax _ (by simpa using p.snd_mem_support_of_mem_edges e1)
  · exact hmax _ (by simpa using p.snd_mem_support_of_mem_edges e2)

/-- In a strongly woody colouring two edges of a triangle have different colours. -/
lemma tri {V : Type} (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k)
    (hc : IsStronglyWoody G c) {x y z : V} (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z x) :
    c ⟨s(x, y), h1⟩ ≠ c ⟨s(y, z), h2⟩ := by
  intro h
  have hcyc : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsCycle := by
    simp [Walk.isCycle_def, Walk.isTrail_def, h1.ne, h1.ne', h2.ne, h3.ne, h3.ne']
  refine hc x _ hcyc s(z, x) (by simp) ⟨c ⟨s(x, y), h1⟩, ?_⟩
  rintro ⟨f, hf⟩ hm hne
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · rfl
  · exact h.symm
  · exact absurd rfl hne

/-- In a strongly woody colouring no path of three edges on a 4-cycle is monochromatic. -/
lemma quad {V : Type} (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k)
    (hc : IsStronglyWoody G c) {x y z w : V} (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj z w)
    (h4 : G.Adj w x) (hxz : x ≠ z) (hyw : y ≠ w)
    (e1 : c ⟨s(x, y), h1⟩ = c ⟨s(y, z), h2⟩) (e2 : c ⟨s(z, w), h3⟩ = c ⟨s(y, z), h2⟩) :
    False := by
  have hcyc : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).IsCycle := by
    simp [Walk.isCycle_def, Walk.isTrail_def, h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne',
      h4.ne, h4.ne', hxz, hxz.symm, hyw, hyw.symm]
  refine hc x _ hcyc s(w, x) (by simp) ⟨c ⟨s(y, z), h2⟩, ?_⟩
  rintro ⟨f, hf⟩ hm hne
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact e1
  · rfl
  · exact e2
  · exact absurd rfl hne

/-- Vertices of the counterexample: four roots, `N` middle vertices, and for every pair `(a, b)` of
middle vertices a block of five vertices. -/
abbrev W (N : ℕ) : Type := Fin 4 ⊕ (Fin N ⊕ (Fin N × Fin N × Fin 5))

/-- Adjacency: roots and middle vertices form a complete bipartite graph, each block is a `K₅`, and
the block of `(a, b)` is joined completely to `a` and `b`. -/
def adj {N : ℕ} : W N → W N → Prop
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inl c), .inr (.inr (a, b, _)) => c = a ∨ c = b
  | .inr (.inr (a, b, _)), .inr (.inl c) => c = a ∨ c = b
  | .inr (.inr (a, b, j)), .inr (.inr (a', b', j')) => a = a' ∧ b = b' ∧ j ≠ j'
  | _, _ => False

/-- The counterexample. -/
def H (N : ℕ) : SimpleGraph (W N) where
  Adj := adj
  symm := ⟨by
    rintro (x | x | ⟨a, b, j⟩) (y | y | ⟨a', b', j'⟩) h <;> simp_all [adj]
    exact fun h' => h.2.2 h'.symm⟩
  loopless := ⟨by rintro (x | x | ⟨a, b, j⟩) h <;> simp_all [adj]⟩

/-- Colours of the edges from a block to its first middle vertex. -/
def tA : Fin 5 → Fin 4 := ![0, 0, 2, 3, 3]
/-- Colours of the edges from a block to its second middle vertex. -/
def tB : Fin 5 → Fin 4 := ![2, 2, 1, 1, 2]
/-- Colours of the edges inside a block. -/
def tT : Fin 5 → Fin 5 → Fin 4 :=
  ![![0, 1, 3, 2, 0], ![1, 0, 3, 1, 1], ![3, 3, 0, 0, 3], ![2, 1, 0, 0, 0], ![0, 1, 3, 0, 0]]
/-- Ranks inside a block, for each colour. -/
def tR : Fin 4 → Fin 5 → ℕ :=
  ![![1, 1, 4, 3, 2], ![3, 2, 1, 1, 3], ![1, 1, 1, 2, 1], ![3, 3, 2, 1, 1]]

/-- The woody 4-colouring of `H N`. -/
def col {N : ℕ} : W N → W N → Fin 4
  | .inl s, .inr (.inl _) => s
  | .inr (.inl _), .inl s => s
  | .inr (.inl c), .inr (.inr (a, _, j)) => if c = a then tA j else tB j
  | .inr (.inr (a, _, j)), .inr (.inl c) => if c = a then tA j else tB j
  | .inr (.inr (_, _, j)), .inr (.inr (_, _, j')) => tT j j'
  | _, _ => 0

lemma tT_symm : ∀ i j, tT i j = tT j i := by decide

lemma col_symm {N : ℕ} (x y : W N) : col x y = col y x := by
  rcases x with x | x | ⟨a, b, j⟩ <;> rcases y with y | y | ⟨a', b', j'⟩ <;> simp [col]
  exact tT_symm _ _

/-- The ranks. -/
def rk {N : ℕ} (i : Fin 4) : W N → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (_, _, j)) => 1 + tR i j

lemma tR_pos : ∀ i j, 1 ≤ tR i j := by decide
lemma tAB : ∀ j, tA j ≠ tB j := by decide
lemma tAT : ∀ j l, j ≠ l → tT j l = tA j → ¬ tR (tA j) l ≤ tR (tA j) j := by decide
lemma tBT : ∀ j l, j ≠ l → tT j l = tB j → ¬ tR (tB j) l ≤ tR (tB j) j := by decide
lemma tTT : ∀ i j l l', j ≠ l → j ≠ l' → tT j l = i → tT j l' = i → tR i l ≤ tR i j →
    tR i l' ≤ tR i j → l = l' := by decide

lemma arb_H (N : ℕ) : arb (H N) ≤ 4 := by
  apply Nat.sInf_le
  refine ⟨fun e => Sym2.lift ⟨col, col_symm⟩ e.1, woody_of_rank _ _ rk ?_⟩
  intro i x y y' h1 h2 c1 c2 r1 r2
  simp only [Sym2.lift_mk] at c1 c2
  change adj x y at h1
  change adj x y' at h2
  rcases x with x | x | ⟨a, b, j⟩
  · rcases y with y | y | ⟨a', b', l⟩ <;> simp [adj, rk] at h1 r1
  · have key : ∀ z : W N, adj (.inr (.inl x)) z → col (.inr (.inl x)) z = i →
        rk i z ≤ rk i (.inr (.inl x) : W N) → z = .inl i := by
      rintro (z | z | ⟨a', b', l⟩) h c r
      · simp only [col] at c; rw [c]
      · simp [adj] at h
      · have := tR_pos i l
        simp only [rk] at r; omega
    rw [key y h1 c1 r1, key y' h2 c2 r2]
  · rcases y with y | y | ⟨a', b', l⟩ <;> rcases y' with y' | y' | ⟨a'', b'', l'⟩ <;>
      simp only [adj, col, rk] at h1 h2 c1 c2 r1 r2
    · have hAB := tAB j
      split_ifs at c1 c2 with e1 e2 e2
      · rw [e1, e2]
      · exact absurd (c1.trans c2.symm) hAB
      · exact absurd (c2.trans c1.symm) hAB
      · rw [h1.resolve_left e1, h2.resolve_left e2]
    · exfalso
      split_ifs at c1
      · subst c1; exact tAT j l' h2.2.2 c2 (by omega)
      · subst c1; exact tBT j l' h2.2.2 c2 (by omega)
    · exfalso
      split_ifs at c2
      · subst c2; exact tAT j l h1.2.2 c1 (by omega)
      · subst c2; exact tBT j l h1.2.2 c1 (by omega)
    · obtain ⟨rfl, rfl, h1⟩ := h1
      obtain ⟨rfl, rfl, h2⟩ := h2
      rw [tTT i j l l' h1 h2 c1 c2 (by omega) (by omega)]

/-- The edge given by an adjacency. -/
abbrev ed {V : Type} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : G.edgeSet := ⟨s(x, y), h⟩

/-- `H 4097` has no strongly woody colouring with eight colours. -/
lemma no_eight (c : (H 4097).edgeSet → Fin 8) (hc : IsStronglyWoody (H 4097) c) : False := by
  have hs : ∀ (s : Fin 4) (a : Fin 4097), (H 4097).Adj (.inl s) (.inr (.inl a)) :=
    fun _ _ => trivial
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (a : Fin 4097) (s : Fin 4) => c (ed (hs s a))) (by simp)
  have hf' : ∀ s, c (ed (hs s a)) = c (ed (hs s b)) := fun s => congrFun hf s
  have hza : ∀ j : Fin 5, (H 4097).Adj (.inr (.inl a)) (.inr (.inr (a, b, j))) :=
    fun _ => Or.inl rfl
  have hzb : ∀ j : Fin 5, (H 4097).Adj (.inr (.inr (a, b, j))) (.inr (.inl b)) :=
    fun _ => Or.inr rfl
  have hzz : ∀ j l : Fin 5, j ≠ l →
      (H 4097).Adj (.inr (.inr (a, b, j))) (.inr (.inr (a, b, l))) :=
    fun _ _ h => ⟨rfl, rfl, h⟩
  have hsw : ∀ (x y : W 4097) (h : (H 4097).Adj x y),
      c (ed h.symm) = c (ed h) := by
    intro x y h
    congr 1
    exact Subtype.ext Sym2.eq_swap
  let g : Fin 4 ⊕ Fin 5 → Fin 8 :=
    Sum.elim (fun s => c (ed (hs s a))) (fun j => c (ed (hza j)))
  have hmix : ∀ s j, c (ed (hs s a)) ≠ c (ed (hza j)) := by
    intro s j h
    refine quad _ c hc (hs s b).symm (hs s a) (hza j) (hzb j) (by simpa using hab.symm) (by simp)
      ?_ h.symm
    rw [hsw _ _ (hs s b), hf' s]
  have hg : Function.Injective g := by
    rintro (s | j) (t | l) h
    · by_contra hne
      have hst : s ≠ t := fun h' => hne (by rw [h'])
      refine quad _ c hc (hs s a) (hs t a).symm (hs t b) (hs s b).symm (by simpa using hst)
        (by simpa using hab) ?_ ?_
      · rw [hsw _ _ (hs t a)]; exact h
      · rw [hsw _ _ (hs t a)]; exact (hf' t).symm
    · exact absurd h (hmix s l)
    · exact absurd h.symm (hmix t j)
    · by_contra hne
      have hjl : j ≠ l := fun h' => hne (by rw [h'])
      refine tri _ c hc (hza j).symm (hza l) (hzz l j hjl.symm) ?_
      rw [hsw _ _ (hza j)]; exact h
  have := Fintype.card_le_of_injective g hg
  simp at this

/-- Conjecture 2 is false: `arb (H 4097) ≤ 4` and `ζ(H 4097) ≥ 9`. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := h _ (H 4097)
  have h2 := arb_H 4097
  obtain ⟨c, hc⟩ := exists_stronglyWoody (H 4097) (k := 8) (by omega)
  exact no_eight c hc

end Swarm
