import Mathlib

namespace Swarm

open Finset
open scoped Classical

/-- `S` is a dominating set of the graph `G`: every vertex is in `S` or adjacent to a vertex
of `S`. -/
def IsDominatingSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ w ∈ S, G.Adj v w

/-- The number of dominating sets of a finite graph `G`. -/
noncomputable def numDominatingSets {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun S : Finset V => IsDominatingSet G S)).card

/-- **Conjecture 1.2 of Keough and Shane** (Toward a Nordhaus-Gaddum inequality for the number of
dominating sets, arXiv:1808.05576; restated as Conjecture 1.2 in arXiv:2607.25188).
For every graph `G` on `n` vertices, the number of dominating sets of `G` plus the number of
dominating sets of its complement is at most `2 (2^⌊n/2⌋ - 1) (2^⌈n/2⌉ - 1) + 2`.
(The inequality is stated in the integers; `n / 2` and `(n + 1) / 2` are natural number divisions,
that is, the floor and the ceiling of `n / 2`.) -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n : ℕ), Fintype.card V = n →
    (numDominatingSets G : ℤ) + (numDominatingSets Gᶜ : ℤ)
      ≤ 2 * (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) + 2

variable {V : Type}

/-- Neighbours of `v` inside `U`. -/
noncomputable def nb (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  U.filter (fun w => G.Adj v w)

/-- Subsets of `U` with a common neighbour in `U`. -/
noncomputable def F (G : SimpleGraph V) (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter (fun S => ∃ v ∈ U, ∀ w ∈ S, G.Adj v w)

/-- Subsets of `U \ {v}` which together with `v` have a common neighbour. -/
noncomputable def L (G : SimpleGraph V) (U : Finset V) (v : V) : Finset (Finset V) :=
  (nb G U v).biUnion (fun x => ((nb G U x).erase v).powerset)

lemma mem_nb {G : SimpleGraph V} {U : Finset V} {v w : V} :
    w ∈ nb G U v ↔ w ∈ U ∧ G.Adj v w := by simp [nb]

lemma mem_nbc {G : SimpleGraph V} {U : Finset V} {v w : V} :
    w ∈ nb Gᶜ U v ↔ w ∈ U ∧ v ≠ w ∧ ¬ G.Adj v w := by simp [nb]

lemma F_step (G : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U) :
    #(F G (U.erase v)) + #(L G U v) ≤ #(F G U) := by
  have hLv : ∀ S ∈ L G U v, v ∉ S := by
    intro S hS
    simp only [L, mem_biUnion, mem_powerset] at hS
    obtain ⟨x, -, hx⟩ := hS
    intro h; exact absurd (hx h) (by simp)
  have h1 : #((L G U v).image (insert v)) = #(L G U v) := by
    apply card_image_of_injOn
    intro S hS T hT h
    have := congrArg (fun R => R.erase v) h
    simpa [erase_insert (hLv S hS), erase_insert (hLv T hT)] using this
  rw [← h1, ← card_union_of_disjoint]
  · apply card_le_card
    intro S hS
    rcases mem_union.1 hS with h | h
    · simp only [F, mem_filter, mem_powerset] at h ⊢
      obtain ⟨h, x, hx, hh⟩ := h
      exact ⟨h.trans (erase_subset _ _), x, (mem_erase.1 hx).2, hh⟩
    · obtain ⟨T, hT, rfl⟩ := mem_image.1 h
      simp only [L, mem_biUnion, mem_powerset] at hT
      obtain ⟨x, hx, hT⟩ := hT
      have hx' := mem_nb.1 hx
      simp only [F, mem_filter, mem_powerset]
      refine ⟨?_, x, hx'.1, ?_⟩
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact hv
        · exact (mem_nb.1 (mem_erase.1 (hT hw)).2).1
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact hx'.2.symm
        · exact (mem_nb.1 (mem_erase.1 (hT hw)).2).2
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hS'
    simp only [F, mem_filter, mem_powerset] at hS
    exact absurd (hS.1 (mem_insert_self v T)) (by simp)

lemma deg_add (G : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U) :
    #(nb G U v) + #(nb Gᶜ U v) + 1 = #U := by
  have h : U = insert v (nb G U v ∪ nb Gᶜ U v) := by
    ext w
    simp only [mem_insert, mem_union, mem_nb, mem_nbc]
    constructor
    · intro hw
      by_cases h1 : w = v
      · exact Or.inl h1
      · by_cases h2 : G.Adj v w
        · exact Or.inr (Or.inl ⟨hw, h2⟩)
        · exact Or.inr (Or.inr ⟨hw, fun h => h1 h.symm, h2⟩)
    · rintro (rfl | h | h)
      · exact hv
      · exact h.1
      · exact h.1
  have hd : Disjoint (nb G U v) (nb Gᶜ U v) := by
    rw [disjoint_left]; intro w h1 h2
    exact (mem_nbc.1 h2).2.2 (mem_nb.1 h1).2
  have hn : v ∉ nb G U v ∪ nb Gᶜ U v := by
    simp [mem_nb, mem_nbc]
  conv_rhs => rw [h]
  rw [card_insert_of_notMem hn, card_union_of_disjoint hd]

/-! ### Counting -/

/-- subsets of `Z` not inside `X` -/
noncomputable def out (Z X : Finset V) : Finset (Finset V) :=
  Z.powerset.filter (fun S => ¬ S ⊆ X)

lemma out_card (Z X : Finset V) : #(out Z X) + 2 ^ #(Z ∩ X) = 2 ^ #Z := by
  have h := card_filter_add_card_filter_not (s := Z.powerset) (fun S => S ⊆ X)
  have h2 : Z.powerset.filter (fun S => S ⊆ X) = (Z ∩ X).powerset := by
    ext S; simp [subset_inter_iff]
  rw [h2, card_powerset, card_powerset] at h
  unfold out; omega

lemma out_half {Z X : Finset V} (h : ¬ Z ⊆ X) : 2 ^ #Z ≤ 2 * #(out Z X) := by
  have h1 := out_card Z X
  have h2 : #(Z ∩ X) < #Z := by
    apply card_lt_card
    refine ⟨inter_subset_left, fun h' => h (h'.trans inter_subset_right)⟩
  have h3 : 2 ^ (#(Z ∩ X) + 1) ≤ 2 ^ #Z := Nat.pow_le_pow_right (by norm_num) h2
  rw [pow_succ] at h3; omega

lemma out_threeq {Z X : Finset V} (h : 2 ≤ #(Z \ X)) : 3 * 2 ^ #Z ≤ 4 * #(out Z X) := by
  have h1 := out_card Z X
  have h2 := card_sdiff_add_card_inter Z X
  have h3 : 2 ^ (#(Z ∩ X) + 2) ≤ 2 ^ #Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h3; omega

/-- subsets of `Z` neither inside `X` nor inside `Y` -/
noncomputable def out2 (Z X Y : Finset V) : Finset (Finset V) :=
  Z.powerset.filter (fun S => ¬ S ⊆ X ∧ ¬ S ⊆ Y)

lemma out2_quarter {Z X Y : Finset V} (h : ¬ Z ⊆ X) (h' : ¬ Z ⊆ Y) :
    2 ^ #Z ≤ 4 * #(out2 Z X Y) := by
  obtain ⟨a, ha, haX⟩ := not_subset.1 h
  obtain ⟨b, hb, hbY⟩ := not_subset.1 h'
  have hc : #((Z \ {a, b}).powerset) ≤ #(out2 Z X Y) := by
    apply card_le_card_of_injOn (fun S => S ∪ {a, b})
    · intro S hS
      have hS := mem_powerset.1 (mem_coe.1 hS)
      simp only [out2, coe_filter, Set.mem_ofPred_eq, mem_powerset]
      refine ⟨?_, fun h => haX (h (by simp)), fun h => hbY (h (by simp))⟩
      apply union_subset (hS.trans sdiff_subset)
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · intro S hS T hT hST
      have hS := mem_powerset.1 (mem_coe.1 hS)
      have hT := mem_powerset.1 (mem_coe.1 hT)
      have hST : S ∪ {a, b} = T ∪ {a, b} := hST
      ext w
      have hw := Finset.ext_iff.1 hST w
      simp only [mem_union] at hw
      by_cases hm : w ∈ ({a, b} : Finset V)
      · constructor
        · intro h; exact absurd hm (mem_sdiff.1 (hS h)).2
        · intro h; exact absurd hm (mem_sdiff.1 (hT h)).2
      · tauto
  rw [card_powerset] at hc
  have h2 : #({a, b} : Finset V) ≤ 2 := card_le_two
  have h3 := le_card_sdiff ({a, b} : Finset V) Z
  have h4 : 2 ^ #Z ≤ 2 ^ (#(Z \ {a, b}) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h4; omega

lemma out2_half {Z X Y : Finset V} (h : ¬ Z ⊆ X ∪ Y) :
    2 ^ #Z ≤ 2 * #(out2 Z X Y) := by
  refine (out_half h).trans (Nat.mul_le_mul_left 2 (card_le_card ?_))
  intro S hS
  simp only [out, out2, mem_filter] at hS ⊢
  exact ⟨hS.1, fun h => hS.2 (h.trans subset_union_left),
    fun h => hS.2 (h.trans subset_union_right)⟩

lemma fam2 {K : Finset (Finset V)} {X Y : Finset V} (hX : X.powerset ⊆ K) (hY : Y.powerset ⊆ K) :
    2 ^ #X + #(out Y X) ≤ #K := by
  rw [← card_powerset, ← card_union_of_disjoint]
  · exact card_le_card (union_subset hX ((filter_subset _ _).trans hY))
  · rw [disjoint_left]; intro S h1 h2
    exact (mem_filter.1 h2).2 (mem_powerset.1 h1)

lemma fam3 {K : Finset (Finset V)} {X Y Z : Finset V} (hX : X.powerset ⊆ K)
    (hY : Y.powerset ⊆ K) (hZ : Z.powerset ⊆ K) :
    2 ^ #X + #(out Y X) + #(out2 Z X Y) ≤ #K := by
  rw [← card_powerset, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · exact card_le_card (union_subset (union_subset hX ((filter_subset _ _).trans hY))
      ((filter_subset _ _).trans hZ))
  · rw [disjoint_left]; intro S h1 h2
    have h2 := (mem_filter.1 h2).2
    rcases mem_union.1 h1 with h1 | h1
    · exact h2.1 (mem_powerset.1 h1)
    · exact h2.2 (mem_powerset.1 (mem_filter.1 h1).1)
  · rw [disjoint_left]; intro S h1 h2
    exact (mem_filter.1 h2).2 (mem_powerset.1 h1)

lemma fam4 {K : Finset (Finset V)} {X Y Z T : Finset V} (hX : X.powerset ⊆ K)
    (hY : Y.powerset ⊆ K) (hZ : Z.powerset ⊆ K) (hT : T.powerset ⊆ K) :
    2 ^ #X + #(out Y X) + #(out Z (X ∪ Y)) + #(out T (X ∪ Y ∪ Z)) ≤ #K := by
  rw [← card_powerset, ← card_union_of_disjoint, ← card_union_of_disjoint,
    ← card_union_of_disjoint]
  · exact card_le_card (union_subset (union_subset (union_subset hX ((filter_subset _ _).trans hY))
      ((filter_subset _ _).trans hZ)) ((filter_subset _ _).trans hT))
  · rw [disjoint_left]; intro S h1 h2
    apply (mem_filter.1 h2).2
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h1 with h1 | h1
      · exact (mem_powerset.1 h1).trans (subset_union_left.trans subset_union_left)
      · exact (mem_powerset.1 (mem_filter.1 h1).1).trans
          (subset_union_right.trans subset_union_left)
    · exact (mem_powerset.1 (mem_filter.1 h1).1).trans subset_union_right
  · rw [disjoint_left]; intro S h1 h2
    apply (mem_filter.1 h2).2
    rcases mem_union.1 h1 with h1 | h1
    · exact (mem_powerset.1 h1).trans subset_union_left
    · exact (mem_powerset.1 (mem_filter.1 h1).1).trans subset_union_right
  · rw [disjoint_left]; intro S h1 h2
    exact (mem_filter.1 h2).2 (mem_powerset.1 h1)

/-- `N(x) \ {v}` -/
noncomputable def ne (G : SimpleGraph V) (U : Finset V) (v x : V) : Finset V := (nb G U x).erase v

lemma mem_ne {G : SimpleGraph V} {U : Finset V} {v x w : V} :
    w ∈ ne G U v x ↔ w ≠ v ∧ w ∈ U ∧ G.Adj x w := by simp [ne, mem_nb]

lemma ne_sub {G : SimpleGraph V} {U : Finset V} {v x : V} (hx : x ∈ nb G U v) :
    (ne G U v x).powerset ⊆ L G U v := by
  intro S hS
  exact mem_biUnion.2 ⟨x, hx, hS⟩

lemma ne_card {G : SimpleGraph V} {U : Finset V} {v x : V} (hv : v ∈ U) (hx : x ∈ nb G U v) :
    #(ne G U v x) + 1 = #(nb G U x) := by
  have : v ∈ nb G U x := mem_nb.2 ⟨hv, (mem_nb.1 hx).2.symm⟩
  exact card_erase_add_one this

lemma A1 {G : SimpleGraph V} {U : Finset V} {v x : V} (hx : x ∈ nb G U v) :
    2 ^ #(ne G U v x) ≤ #(L G U v) := by
  rw [← card_powerset]; exact card_le_card (ne_sub hx)

lemma exists_mixed {G : SimpleGraph V} {U : Finset V} {x y : V} (hx : x ∈ U) 
    (h : #(nb G U y) < #(nb G U x)) : ∃ v ∈ U, x ∈ nb G U v ∧ (y ∈ U → y ∈ nb Gᶜ U v) := by
  by_contra hc
  push Not at hc
  have h1 : ∀ v ∈ nb G U x, v ≠ y → v ∈ nb G U y := by
    intro v hv hvy
    have hv := mem_nb.1 hv
    obtain ⟨hy, h2⟩ := hc v hv.1 (mem_nb.2 ⟨hx, hv.2.symm⟩)
    rw [mem_nbc] at h2
    refine mem_nb.2 ⟨hv.1, ?_⟩
    by_contra h3
    exact h2 ⟨hy, hvy, fun h => h3 h.symm⟩
  by_cases hy : y ∈ nb G U x
  · have h2 : x ∈ nb G U y := mem_nb.2 ⟨hx, (mem_nb.1 hy).2.symm⟩
    have h3 : insert x ((nb G U x).erase y) ⊆ nb G U y := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact h2
      · exact h1 w (mem_erase.1 hw).2 (mem_erase.1 hw).1
    have h4 := card_le_card h3
    rw [card_insert_of_notMem (by simp [mem_nb]), card_erase_add_one hy] at h4
    omega
  · have : nb G U x ⊆ nb G U y := fun w hw => h1 w hw (fun h => hy (h ▸ hw))
    exact absurd (card_le_card this) (by omega)

/-- The bound for a complete bipartite graph. -/
lemma bip {G : SimpleGraph V} {U P Q : Finset V} (hU : U = P ∪ Q) (hP : P.Nonempty)
    (hQ : Q.Nonempty) (hPQ : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q)
    (hPP : ∀ p ∈ P, ∀ q ∈ P, ¬ G.Adj p q) (hQQ : ∀ p ∈ Q, ∀ q ∈ Q, ¬ G.Adj p q) :
    2 * 2 ^ #P + 2 * 2 ^ #Q ≤ #(F G U) + #(F Gᶜ U) + 4 := by
  have hdis : P ∩ Q = ∅ := by
    ext w; simp only [mem_inter, notMem_empty, iff_false]; rintro ⟨h1, h2⟩
    exact G.loopless.irrefl w (hPQ w h1 w h2)
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have h1 : P.powerset ∪ Q.powerset ⊆ F G U := by
    intro S hS
    simp only [F, mem_filter, mem_powerset, hU]
    rcases mem_union.1 hS with h | h
    · have h := mem_powerset.1 h
      exact ⟨h.trans subset_union_left, q, mem_union_right _ hq, fun w hw => (hPQ w (h hw) q hq).symm⟩
    · have h := mem_powerset.1 h
      exact ⟨h.trans subset_union_right, p, mem_union_left _ hp, fun w hw => hPQ p hp w (h hw)⟩
  have h2 : P.ssubsets ∪ Q.ssubsets ⊆ F Gᶜ U := by
    intro S hS
    simp only [F, mem_filter, mem_powerset, hU]
    rcases mem_union.1 hS with h | h
    · have h := mem_ssubsets.1 h
      obtain ⟨a, ha, haS⟩ := exists_of_ssubset h
      refine ⟨h.1.trans subset_union_left, a, mem_union_left _ ha, fun w hw => ?_⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => haS (h ▸ hw), hPP a ha w (h.1 hw)⟩
    · have h := mem_ssubsets.1 h
      obtain ⟨a, ha, haS⟩ := exists_of_ssubset h
      refine ⟨h.1.trans subset_union_right, a, mem_union_right _ ha, fun w hw => ?_⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => haS (h ▸ hw), hQQ a ha w (h.1 hw)⟩
  have h3 := card_union_add_card_inter P.powerset Q.powerset
  have h4 := card_union_add_card_inter P.ssubsets Q.ssubsets
  have h5 : #(P.powerset ∩ Q.powerset) ≤ 1 := by
    rw [show P.powerset ∩ Q.powerset = (P ∩ Q).powerset by ext S; simp [subset_inter_iff], hdis]; simp
  have h6 : #(P.ssubsets ∩ Q.ssubsets) ≤ 1 := by
    refine (card_le_card ?_).trans h5
    apply inter_subset_inter <;> exact erase_subset _ _
  have h7 := card_le_card h1
  have h8 := card_le_card h2
  have h9 : #P.ssubsets = 2 ^ #P - 1 := by
    rw [ssubsets, card_erase_of_mem (by simp), card_powerset]
  have h10 : #Q.ssubsets = 2 ^ #Q - 1 := by
    rw [ssubsets, card_erase_of_mem (by simp), card_powerset]
  rw [card_powerset, card_powerset] at h3
  have := Nat.one_le_two_pow (n := #P)
  have := Nat.one_le_two_pow (n := #Q)
  omega

/-- The conclusion for the vertex set `U`, up to the choice of the exponents. -/
def Good (G : SimpleGraph V) (U : Finset V) (N : ℕ) : Prop :=
  ∃ v ∈ U, N ≤ #(L G U v) + #(L Gᶜ U v)

lemma Good.compl {G : SimpleGraph V} {U : Finset V} {N : ℕ} (h : Good Gᶜ U N) : Good G U N := by
  obtain ⟨v, hv, h⟩ := h
  rw [compl_compl] at h
  exact ⟨v, hv, by omega⟩

lemma good_high {G : SimpleGraph V} {U : Finset V} {x : V} {k : ℕ} (hx : x ∈ U)
    (h : k + 1 ≤ #(nb G U x)) : Good G U (2 ^ k) := by
  obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #(nb G U x))
  have hv := mem_nb.1 hv
  have hx' : x ∈ nb G U v := mem_nb.2 ⟨hx, hv.2.symm⟩
  refine ⟨v, hv.1, ?_⟩
  have h1 := A1 hx'
  have h2 := ne_card hv.1 hx'
  have h3 : 2 ^ k ≤ 2 ^ #(ne G U v x) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma good_mixed {G : SimpleGraph V} {U : Finset V} {x y : V} {k : ℕ} (hx : x ∈ U) (hy : y ∈ U)
    (h : k + 1 ≤ #(nb G U x)) (h' : k + 1 ≤ #(nb Gᶜ U y)) (hlt : #(nb G U y) < #(nb G U x)) :
    Good G U (2 * 2 ^ k) := by
  obtain ⟨v, hv, hxv, hyv⟩ := exists_mixed hx hlt
  have hyv := hyv hy
  refine ⟨v, hv, ?_⟩
  have h1 := A1 hxv
  have h2 := ne_card hv hxv
  have h3 : 2 ^ k ≤ 2 ^ #(ne G U v x) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1' := A1 hyv
  have h2' := ne_card hv hyv
  have h3' : 2 ^ k ≤ 2 ^ #(ne Gᶜ U v y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma even_reg {G : SimpleGraph V} {U : Finset V} {m : ℕ} (hU : #U = 2 * (m + 1))
    (hd : ∀ x ∈ U, #(nb G U x) = m + 1) :
    Good G U (2 ^ (m + 1)) ∨ 4 * 2 ^ (m + 1) ≤ #(F G U) + #(F Gᶜ U) + 4 := by
  obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #U)
  obtain ⟨x, hx⟩ := card_pos.1 (by rw [hd v hv]; omega : 0 < #(nb G U v))
  by_cases hs : ∀ x' ∈ nb G U v, ne G U v x' = ne G U v x
  · right
    have hxU := (mem_nb.1 hx).1
    have hadj : ∀ p ∈ nb G U v, ∀ q ∈ nb G U x, G.Adj p q := by
      intro p hp q hq
      by_cases hqv : q = v
      · subst hqv; exact (mem_nb.1 hp).2.symm
      · have : q ∈ ne G U v x := mem_erase.2 ⟨hqv, hq⟩
        rw [← hs p hp] at this
        exact (mem_ne.1 this).2.2
    have hdis : Disjoint (nb G U v) (nb G U x) := by
      rw [disjoint_left]; intro w h1 h2
      exact G.loopless.irrefl w (hadj w h1 w h2)
    have hUU : nb G U v ∪ nb G U x = U := by
      apply eq_of_subset_of_card_le
      · exact union_subset (filter_subset _ _) (filter_subset _ _)
      · rw [card_union_of_disjoint hdis, hd v hv, hd x hxU]; omega
    have key : ∀ (P Q : Finset V), P ⊆ U → Q ⊆ U → #Q = m + 1 → Disjoint P Q →
        (∀ p ∈ P, ∀ q ∈ Q, G.Adj p q) → ∀ p ∈ P, ∀ q ∈ P, ¬ G.Adj p q := by
      intro P Q hP hQ hc hdd ha p hp q hq h
      have h1 : Q = nb G U p := by
        apply eq_of_subset_of_card_le
        · intro w hw; exact mem_nb.2 ⟨hQ hw, ha p hp w hw⟩
        · rw [hd p (hP hp), hc]
      have : q ∈ Q := by rw [h1]; exact mem_nb.2 ⟨hP hq, h⟩
      exact disjoint_left.1 hdd hq this
    have := bip (G := G) hUU.symm ⟨x, hx⟩ ⟨v, mem_nb.2 ⟨hv, (mem_nb.1 hx).2.symm⟩⟩ hadj
      (key _ _ (filter_subset _ _) (filter_subset _ _) (hd x hxU) hdis hadj)
      (key _ _ (filter_subset _ _) (filter_subset _ _) (hd v hv) hdis.symm
        (fun p hp q hq => (hadj q hq p hp).symm))
    rw [hd v hv, hd x hxU] at this
    omega
  · left
    push Not at hs
    obtain ⟨x', hx', hne⟩ := hs
    refine ⟨v, hv, ?_⟩
    have c1 := ne_card hv hx
    have c2 := ne_card hv hx'
    rw [hd _ (mem_nb.1 hx).1] at c1
    rw [hd _ (mem_nb.1 hx').1] at c2
    have hns : ¬ ne G U v x' ⊆ ne G U v x := fun h =>
      hne (eq_of_subset_of_card_le h (by omega))
    have h1 := fam2 (ne_sub hx) (ne_sub hx')
    have h2 := out_half hns
    have h3 := deg_add G U v hv
    rw [hd v hv] at h3
    have hm : m ≠ 0 := by
      rintro rfl
      exact hns (by rw [card_eq_zero.1 (by omega : #(ne G U v x') = 0)]; simp)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #(nb Gᶜ U v))
    have h4 := A1 hy
    have h5 := ne_card hv hy
    have h6 := deg_add G U y (mem_nb.1 hy).1
    rw [hd _ (mem_nb.1 hy).1] at h6
    rw [show #(ne Gᶜ U v y) = k by omega] at h4
    rw [show #(ne G U v x) = k + 1 by omega] at h1
    rw [show #(ne G U v x') = k + 1 by omega] at h2
    simp only [Nat.succ_eq_add_one, pow_succ] at *
    omega

lemma even_step {G : SimpleGraph V} {U : Finset V} {m : ℕ} (hU : #U = 2 * (m + 1)) :
    Good G U (2 ^ (m + 1)) ∨ 4 * 2 ^ (m + 1) ≤ #(F G U) + #(F Gᶜ U) + 4 := by
  by_cases h1 : ∃ x ∈ U, m + 2 ≤ #(nb G U x)
  · obtain ⟨x, hx, h⟩ := h1
    exact Or.inl (good_high hx h)
  by_cases h2 : ∃ x ∈ U, m + 2 ≤ #(nb Gᶜ U x)
  · obtain ⟨x, hx, h⟩ := h2
    exact Or.inl (good_high hx h).compl
  push Not at h1 h2
  by_cases h3 : ∀ x ∈ U, #(nb G U x) = m + 1
  · exact even_reg hU h3
  by_cases h4 : ∀ x ∈ U, #(nb Gᶜ U x) = m + 1
  · rcases even_reg hU h4 with h | h
    · exact Or.inl h.compl
    · right; rw [compl_compl] at h; omega
  push Not at h3 h4
  obtain ⟨y, hy, h3⟩ := h3
  obtain ⟨x, hx, h4⟩ := h4
  have := deg_add G U x hx
  have := deg_add G U y hy
  have := h1 x hx
  have := h1 y hy
  have := h2 x hx
  have := h2 y hy
  left
  have := good_mixed (G := G) (k := m) hx hy (by omega) (by omega) (by omega)
  rwa [pow_succ, mul_comm]


lemma irr {G : SimpleGraph V} {U : Finset V} {v : V} : v ∉ nb G U v := by simp [mem_nb]

lemma nb_symm {G : SimpleGraph V} {U : Finset V} {v x : V} (hv : v ∈ U) (hx : x ∈ nb G U v) :
    v ∈ nb G U x := mem_nb.2 ⟨hv, (mem_nb.1 hx).2.symm⟩

lemma nb_sub {G : SimpleGraph V} {U : Finset V} {v : V} : nb G U v ⊆ U := filter_subset _ _

lemma mem_nbc' {G : SimpleGraph V} {U : Finset V} {v w : V} (hw : w ∈ U) (h : v ≠ w)
    (h' : w ∉ nb G U v) : w ∈ nb Gᶜ U v :=
  mem_nbc.2 ⟨hw, h, fun h2 => h' (mem_nb.2 ⟨hw, h2⟩)⟩

lemma not_both {G : SimpleGraph V} {U : Finset V} {v w : V} (h : w ∈ nb G U v)
    (h' : w ∈ nb Gᶜ U v) : False := (mem_nbc.1 h').2.2 (mem_nb.1 h).2

/-- A non-neighbour `z` of `v` with no neighbour in `N(v)` has small degree. -/
lemma deg_M {G : SimpleGraph V} {U : Finset V} {v z : V} (hv : v ∈ U) (hz : z ∈ nb Gᶜ U v)
    (h : ∀ u ∈ nb G U v, z ∉ nb G U u) : #(nb G U z) + 1 ≤ #(nb Gᶜ U v) := by
  have hzU := nb_sub hz
  have : insert z (nb G U z) ⊆ nb Gᶜ U v := by
    intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · exact hz
    · apply mem_nbc' (nb_sub hw)
      · rintro rfl
        exact not_both (nb_symm hzU hw) hz
      · intro h2; exact h w h2 (nb_symm hzU hw)
  have := card_le_card this
  rwa [card_insert_of_notMem irr] at this

lemma ne_ne {G : SimpleGraph V} {U : Finset V} {v p q : V} (hv : v ∈ U) (hp : p ∈ nb G U v)
    (hq : q ∈ nb G U v) (h : nb G U p ≠ nb G U q) : ne G U v p ≠ ne G U v q := by
  intro h2; apply h
  have := congrArg (insert v) h2
  simpa [ne, insert_erase (nb_symm hv hp), insert_erase (nb_symm hv hq)] using this

lemma ne_not_sub {G : SimpleGraph V} {U : Finset V} {v p q : V} (hv : v ∈ U) (hq : q ∈ nb G U v)
    (h : ¬ nb G U p ⊆ nb G U q) : ¬ ne G U v p ⊆ ne G U v q := by
  intro h2; apply h; intro w hw
  by_cases hwv : w = v
  · exact hwv ▸ nb_symm hv hq
  · exact (mem_erase.1 (h2 (mem_erase.2 ⟨hwv, hw⟩))).2

lemma mem_ne' {G : SimpleGraph V} {U : Finset V} {v x w : V} :
    w ∈ ne G U v x ↔ w ≠ v ∧ w ∈ nb G U x := by simp [ne]

lemma odd_regA {G : SimpleGraph V} {U : Finset V} {k : ℕ} (hk : 2 ≤ k) (hU : #U = 2 * (k + 2) + 1)
    (hd : ∀ x ∈ U, #(nb G U x) = k + 2) {v : V} (hv : v ∈ U) :
    4 * 2 ^ k ≤ #(L G U v) ∨ (3 * 2 ^ k ≤ #(L G U v) ∧ 5 * 2 ^ k ≤ #(L Gᶜ U v)) := by
  have hdc : ∀ x ∈ U, #(nb Gᶜ U x) = k + 2 := by
    intro x hx; have := deg_add G U x hx; rw [hd x hx] at this; omega
  have hN := hd v hv
  have hM := hdc v hv
  have hcard : ∀ u ∈ nb G U v, #(ne G U v u) = k + 1 := by
    intro u hu; have := ne_card hv hu; rw [hd u (nb_sub hu)] at this; omega
  have hcardc : ∀ u ∈ nb Gᶜ U v, #(ne Gᶜ U v u) = k + 1 := by
    intro u hu; have := ne_card hv hu; rw [hdc u (nb_sub hu)] at this; omega
  have hself : ∀ u, u ∉ ne G U v u := fun u h => irr (mem_ne'.1 h).2
  have hsym : ∀ a ∈ nb G U v, ∀ b ∈ nb G U v, a ∈ ne G U v b → b ∈ ne G U v a := by
    intro a ha b hb h
    refine mem_ne'.2 ⟨?_, nb_symm (nb_sub hb) (mem_ne'.1 h).2⟩
    rintro rfl; exact irr hb
  -- a set disjoint from N(v) lies in M
  have hinM : ∀ w u, w ∈ ne G U v u → w ∉ nb G U v → w ∈ nb Gᶜ U v := by
    intro w u h1 h2
    exact mem_nbc' (mem_ne.1 h1).2.1 (mem_ne.1 h1).1.symm h2
  -- vertices of M need a neighbour in N(v)
  have hMN : ∀ z ∈ nb Gᶜ U v, ∃ u ∈ nb G U v, z ∈ ne G U v u := by
    intro z hz
    by_contra hc
    push Not at hc
    have hzv : z ≠ v := fun h => irr (h ▸ hz)
    have := deg_M hv hz (fun u hu h => hc u hu (mem_ne'.2 ⟨hzv, h⟩))
    rw [hd z (nb_sub hz), hM] at this; omega
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #(nb G U v))
  have h0 : ∃ x' ∈ nb G U v, ne G U v x' ≠ ne G U v x := by
    by_contra hc
    push Not at hc
    have h1 : nb Gᶜ U v ⊆ ne G U v x := by
      intro z hz
      obtain ⟨u, hu, h⟩ := hMN z hz
      rwa [hc u hu] at h
    have := card_le_card h1
    rw [hcard x hx] at this; omega
  obtain ⟨x', hx', hne⟩ := h0
  have hns : ¬ ne G U v x' ⊆ ne G U v x := fun h =>
    hne (eq_of_subset_of_card_le h (by rw [hcard x hx, hcard x' hx']))
  have hns' : ¬ ne G U v x ⊆ ne G U v x' := fun h =>
    hne (eq_of_subset_of_card_le h (by rw [hcard x hx, hcard x' hx'])).symm
  have b2 := fam2 (ne_sub hx) (ne_sub hx')
  have b2h := out_half hns
  rw [hcard x hx] at b2
  rw [hcard x' hx'] at b2h
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  have hB : ¬ 5 * 2 ^ k ≤ #(L Gᶜ U v) := fun h => hB ⟨by rw [pow_succ] at b2 b2h; omega, h⟩
  have h3 : ∀ u ∈ nb G U v, ne G U v u ⊆ ne G U v x ∪ ne G U v x' := by
    intro u hu
    by_contra hc
    have b3 := fam3 (ne_sub hx) (ne_sub hx') (ne_sub hu)
    have b3h := out2_half hc
    rw [hcard x hx] at b3
    rw [hcard u hu] at b3h
    rw [pow_succ] at b3 b3h b2h
    omega
  by_cases hj : 2 ≤ #(ne G U v x' \ ne G U v x)
  · have b3q := out_threeq hj
    rw [hcard x' hx'] at b3q
    have h4 : ∀ u ∈ nb G U v, ne G U v u = ne G U v x ∨ ne G U v u = ne G U v x' := by
      intro u hu
      by_contra hc
      rw [not_or] at hc
      have b3 := fam3 (ne_sub hx) (ne_sub hx') (ne_sub hu)
      have b3h := out2_quarter (Z := ne G U v u) (X := ne G U v x) (Y := ne G U v x')
        (fun h => hc.1 (eq_of_subset_of_card_le h (by rw [hcard x hx, hcard u hu])))
        (fun h => hc.2 (eq_of_subset_of_card_le h (by rw [hcard x' hx', hcard u hu])))
      rw [hcard x hx] at b3
      rw [hcard u hu] at b3h
      rw [pow_succ] at b3 b3h b3q
      omega
    by_cases hxx : x' ∈ ne G U v x
    · have hxx' := hsym x' hx' x hx hxx
      have h5 : nb G U v ⊆ ne G U v x ∪ ne G U v x' := by
        intro u hu
        rcases h4 u hu with h | h
        · exact mem_union_right _ (hsym x' hx' u hu (h ▸ hxx))
        · exact mem_union_left _ (hsym x hx u hu (h ▸ hxx'))
      have h6 : nb Gᶜ U v ⊆ ne G U v x ∪ ne G U v x' := by
        intro z hz
        obtain ⟨u, hu, h⟩ := hMN z hz
        rcases h4 u hu with h' | h' <;> rw [h'] at h
        · exact mem_union_left _ h
        · exact mem_union_right _ h
      have h7 := card_le_card (union_subset h5 h6)
      have h8 : Disjoint (nb G U v) (nb Gᶜ U v) :=
        disjoint_left.2 fun w a b => not_both a b
      rw [card_union_of_disjoint h8] at h7
      have h9 := card_union_le (ne G U v x) (ne G U v x')
      rw [hcard x hx, hcard x' hx'] at h9
      omega
    · have h5 : ne G U v x ∪ ne G U v x' ⊆ nb Gᶜ U v := by
        intro w hw
        have hw2 : w ∉ nb G U v := by
          intro hwN
          rcases mem_union.1 hw with h | h
          · have h' := hsym w hwN x hx h
            rcases h4 w hwN with h6 | h6
            · rw [h6] at h'; exact hself x h'
            · rw [h6] at h'; exact hxx (hsym x hx x' hx' h')
          · have h' := hsym w hwN x' hx' h
            rcases h4 w hwN with h6 | h6
            · rw [h6] at h'; exact hxx h'
            · rw [h6] at h'; exact hself x' h'
        rcases mem_union.1 hw with h | h
        · exact hinM w _ h hw2
        · exact hinM w _ h hw2
      have h6 := card_le_card h5
      have h7 := card_sdiff_add_card (ne G U v x') (ne G U v x)
      rw [union_comm] at h7
      rw [hcard x hx] at h7
      omega
  · obtain ⟨Z, hZ⟩ : ∃ Z, Z = ne G U v x ∪ ne G U v x' := ⟨_, rfl⟩
    rw [← hZ] at h3
    have hZc : #Z = k + 2 := by
      have h7 := card_sdiff_add_card (ne G U v x') (ne G U v x)
      rw [union_comm, ← hZ, hcard x hx] at h7
      have : 0 < #(ne G U v x' \ ne G U v x) := card_pos.2 (sdiff_nonempty.2 hns)
      omega
    have hmiss : ∀ u ∈ nb G U v, ∀ a ∈ Z, a ∉ ne G U v u → ne G U v u = Z.erase a := by
      intro u hu a ha h
      apply eq_of_subset_of_card_le
      · exact subset_erase.2 ⟨h3 u hu, h⟩
      · rw [card_erase_of_mem ha, hcard u hu, hZc]; omega
    have hdis : ∀ w ∈ nb G U v, w ∉ Z := by
      intro w hw hwZ
      have e1 := hmiss w hw w hwZ (hself w)
      obtain ⟨w', hw', hw'n⟩ : ∃ w' ∈ nb G U v, ne G U v w' ≠ ne G U v w := by
        by_cases h : ne G U v x = ne G U v w
        · exact ⟨x', hx', fun h' => hne (h'.trans h.symm)⟩
        · exact ⟨x, hx, h⟩
      have e2 : w ∈ ne G U v w' := by
        by_contra h
        exact hw'n ((hmiss w' hw' w hwZ h).trans e1.symm)
      have e3 : w' ∈ Z := h3 w hw (hsym w hw w' hw' e2)
      have e4 : nb G U v ⊆ Z := by
        intro u hu
        by_contra huZ
        have e5 : w ∉ ne G U v u := fun h => huZ (h3 w hw (hsym w hw u hu h))
        have e6 := hmiss u hu w hwZ e5
        have e7 : w' ∈ ne G U v u := by
          rw [e6]; refine mem_erase.2 ⟨?_, e3⟩
          rintro rfl; exact hself _ e2
        exact huZ (h3 w' hw' (hsym w' hw' u hu e7))
      have e5 : nb G U v = Z := eq_of_subset_of_card_le e4 (by omega)
      obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #(nb Gᶜ U v))
      obtain ⟨u, hu, h⟩ := hMN z hz
      have := h3 u hu h
      rw [← e5] at this
      exact not_both this hz
    have hMZ : Z = nb Gᶜ U v := by
      apply eq_of_subset_of_card_le
      · intro w hw
        have hwN : w ∉ nb G U v := fun h => hdis w h hw
        rw [hZ] at hw
        rcases mem_union.1 hw with h | h
        · exact hinM w _ h hwN
        · exact hinM w _ h hwN
      · omega
    -- adjacency between N(v) and Z
    have hadj : ∀ u ∈ nb G U v, ∀ a ∈ Z, a ∉ ne G U v u → u ∈ ne Gᶜ U v a := by
      intro u hu a ha h
      have hav : a ≠ v := by rw [hMZ] at ha; exact fun h => irr (h ▸ ha)
      refine mem_ne'.2 ⟨fun h => irr (h ▸ hu), mem_nbc' (nb_sub hu) ?_ ?_⟩
      · rintro rfl; exact hdis _ hu ha
      · intro h2
        exact h (mem_ne'.2 ⟨hav, nb_symm (by rw [hMZ] at ha; exact nb_sub ha) h2⟩)
    have hnadj : ∀ u a, a ∈ ne G U v u → u ∉ ne Gᶜ U v a := by
      intro u a h h2
      exact (mem_nbc.1 (mem_ne'.1 h2).2).2.2 (mem_ne.1 h).2.2.symm
    have hexm : ∀ u ∈ nb G U v, ∃ a ∈ Z, a ∉ ne G U v u := by
      intro u hu
      by_contra hc
      push Not at hc
      have := card_le_card (show Z ⊆ ne G U v u from hc)
      rw [hcard u hu] at this; omega
    have huniq : ∀ u ∈ nb G U v, ∀ a ∈ Z, a ∉ ne G U v u → ∀ b ∈ Z, b ≠ a → b ∈ ne G U v u := by
      intro u hu a ha h b hb hba
      rw [hmiss u hu a ha h]; exact mem_erase.2 ⟨hba, hb⟩
    obtain ⟨a, ha, hxa⟩ := hexm x hx
    obtain ⟨b, hb, hxb⟩ := hexm x' hx'
    have hab : a ≠ b := by
      rintro rfl
      exact hne ((hmiss x' hx' a ha hxb).trans (hmiss x hx a ha hxa).symm)
    have hthird : ∃ c ∈ Z, c ≠ a ∧ c ≠ b ∧ ∃ u ∈ nb G U v, c ∉ ne G U v u := by
      by_contra hc
      push Not at hc
      have hZU : ∀ c ∈ Z, c ∈ U := fun c hc => by rw [hMZ] at hc; exact nb_sub hc
      have e1 : ∀ c ∈ Z, c ≠ a → c ≠ b → nb G U v = nb G U c := by
        intro c hcZ h1 h2
        apply eq_of_subset_of_card_le
        · intro u hu
          exact nb_symm (nb_sub hu) (mem_ne'.1 (hc c hcZ h1 h2 u hu)).2
        · rw [hN, hd c (hZU c hcZ)]
      have e2 : ∀ a' ∈ Z, ∀ b', (∀ c ∈ Z, c ≠ a' → c ≠ b' → nb G U v = nb G U c) →
          #((nb G U v).filter (fun u => a' ∉ ne G U v u)) ≤ 1 := by
        intro a' ha' b' hc'
        have ha'v : a' ≠ v := by rw [hMZ] at ha'; exact fun h => irr (h ▸ ha')
        have : nb G U a' ⊆ insert b' ((nb G U v).filter (fun u => ¬ a' ∉ ne G U v u)) := by
          intro w hw
          have hwU := nb_sub hw
          have haw := nb_symm (hZU a' ha') hw
          by_cases hwN : w ∈ nb G U v
          · exact mem_insert_of_mem (mem_filter.2 ⟨hwN, not_not.2 (mem_ne'.2 ⟨ha'v, haw⟩)⟩)
          · have hwv : v ≠ w := by
              rintro rfl; exact hdis _ haw ha'
            have hwZ : w ∈ Z := by rw [hMZ]; exact mem_nbc' hwU hwv hwN
            by_cases hwb : w = b'
            · exact hwb ▸ mem_insert_self _ _
            · have hwa : w ≠ a' := by rintro rfl; exact irr hw
              rw [← hc' w hwZ hwa hwb] at haw
              exact absurd ha' (hdis _ haw)
        have h1 := card_le_card this
        rw [hd a' (hZU a' ha')] at h1
        have h2 := card_insert_le b' ((nb G U v).filter (fun u => ¬ a' ∉ ne G U v u))
        have h3 := card_filter_add_card_filter_not (s := nb G U v) (fun u => a' ∉ ne G U v u)
        omega
      have e3 := e2 a ha b e1
      have e4 := e2 b hb a (fun c h1 h2 h3 => e1 c h1 h3 h2)
      have e5 : nb G U v ⊆ (nb G U v).filter (fun u => a ∉ ne G U v u) ∪
          (nb G U v).filter (fun u => b ∉ ne G U v u) := by
        intro u hu
        obtain ⟨c, hcZ, hcu⟩ := hexm u hu
        by_cases h1 : c = a
        · subst h1; exact mem_union_left _ (mem_filter.2 ⟨hu, hcu⟩)
        by_cases h2 : c = b
        · subst h2; exact mem_union_right _ (mem_filter.2 ⟨hu, hcu⟩)
        exact absurd (hc c hcZ h1 h2 u hu) hcu
      have e6 := (card_le_card e5).trans (card_union_le _ _)
      omega
    obtain ⟨c, hcZ, hca, hcb, u, hu, hcu⟩ := hthird
    obtain ⟨d, hd', hdn⟩ : ∃ d ∈ Z, d ∉ ({a, b, c} : Finset V) := by
      by_contra hc
      push Not at hc
      have := (card_le_card (show Z ⊆ {a, b, c} from hc)).trans card_le_three
      omega
    simp only [mem_insert, mem_singleton, not_or] at hdn
    have hZM : ∀ z ∈ Z, z ∈ nb Gᶜ U v := fun z hz => hMZ ▸ hz
    have b4 := fam4 (ne_sub (hZM d hd')) (ne_sub (hZM a ha)) (ne_sub (hZM b hb))
      (ne_sub (hZM c hcZ))
    have c1 := out_half (Z := ne Gᶜ U v a) (X := ne Gᶜ U v d) (fun h =>
      hnadj x d (huniq x hx a ha hxa d hd' hdn.1) (h (hadj x hx a ha hxa)))
    have c2 := out_half (Z := ne Gᶜ U v b) (X := ne Gᶜ U v d ∪ ne Gᶜ U v a) (fun h => by
      rcases mem_union.1 (h (hadj x' hx' b hb hxb)) with h | h
      · exact hnadj x' d (huniq x' hx' b hb hxb d hd' hdn.2.1) h
      · exact hnadj x' a (huniq x' hx' b hb hxb a ha hab) h)
    have c3 := out_half (Z := ne Gᶜ U v c) (X := ne Gᶜ U v d ∪ ne Gᶜ U v a ∪ ne Gᶜ U v b)
      (fun h => by
      rcases mem_union.1 (h (hadj u hu c hcZ hcu)) with h | h
      · rcases mem_union.1 h with h | h
        · exact hnadj u d (huniq u hu c hcZ hcu d hd' hdn.2.2) h
        · exact hnadj u a (huniq u hu c hcZ hcu a ha hca.symm) h
      · exact hnadj u b (huniq u hu c hcZ hcu b hb hcb.symm) h)
    rw [hcardc _ (hZM d hd')] at b4
    rw [hcardc _ (hZM a ha)] at c1
    rw [hcardc _ (hZM b hb)] at c2
    rw [hcardc _ (hZM c hcZ)] at c3
    rw [pow_succ] at b4 c1 c2 c3
    omega

lemma odd_reg {G : SimpleGraph V} {U : Finset V} {k : ℕ} (hk : 2 ≤ k) (hU : #U = 2 * (k + 2) + 1)
    (hd : ∀ x ∈ U, #(nb G U x) = k + 2) : Good G U (2 ^ (k + 3)) := by
  obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #U)
  have h1 := odd_regA hk hU hd hv
  have h2 := odd_regA (G := Gᶜ) hk hU (by
    intro x hx; have := deg_add G U x hx; rw [hd x hx] at this; omega) hv
  rw [compl_compl] at h2
  refine ⟨v, hv, ?_⟩
  rw [pow_add]; omega

lemma parity {G : SimpleGraph V} {U : Finset V} {d : ℕ} (hU : Odd #U) (hd : Odd d)
    (h : ∀ x ∈ U, #(nb G U x) = d) : False := by
  have h1 := (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges
  have h2 : ∀ x : (U : Set V), (G.induce (U : Set V)).degree x = d := by
    intro x
    rw [← h x.1 x.2, ← SimpleGraph.card_neighborFinset_eq_degree]
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext w
    simp [mem_nb, and_comm]
  rw [sum_congr rfl (fun x _ => h2 x)] at h1
  simp only [sum_const, smul_eq_mul, card_univ] at h1
  have h3 : Fintype.card (U : Set V) = #U := by simp
  rw [h3] at h1
  have := hU.mul hd
  rw [h1] at this
  exact (Nat.not_odd_iff_even.2 (even_two_mul _)) this

lemma five {G : SimpleGraph V} {U : Finset V} (hU : #U = 5) (hd : ∀ x ∈ U, #(nb G U x) = 2) :
    10 ≤ #(F G U) := by
  have hinj : Set.InjOn (nb G U) (U : Set V) := by
    intro u hu u' hu' h
    by_contra hne
    have hu := mem_coe.1 hu
    have hu' := mem_coe.1 hu'
    have e1 : Disjoint ({u, u'} : Finset V) (nb G U u) := by
      rw [disjoint_left]; intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact irr
      · rw [h]; exact irr
    have e2 : ({u, u'} ∪ nb G U u : Finset V) ⊆ U := by
      apply union_subset _ nb_sub
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have e3 := card_union_of_disjoint e1
    rw [hd u hu, card_pair hne] at e3
    have e4 := card_sdiff_of_subset e2
    rw [e3, hU] at e4
    obtain ⟨w, hw⟩ := card_eq_one.1 e4
    have hwm : w ∈ U \ ({u, u'} ∪ nb G U u) := by rw [hw]; simp
    have hwU := (mem_sdiff.1 hwm).1
    have hwn := (mem_sdiff.1 hwm).2
    obtain ⟨t, ht⟩ := card_pos.1 (by rw [hd w hwU]; omega : 0 < #(nb G U w))
    have hwt := nb_symm hwU ht
    have htn : t ∉ ({u, u'} ∪ nb G U u : Finset V) := by
      intro htm
      rcases mem_union.1 htm with h1 | h1
      · simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact hwn (mem_union_right _ hwt)
        · exact hwn (mem_union_right _ (h ▸ hwt))
      · have h2 := nb_symm hu h1
        have h3 := nb_symm hu' (h ▸ h1)
        have h4 : ({u, u'} : Finset V) = nb G U t := by
          apply eq_of_subset_of_card_le
          · intro s hs; simp only [mem_insert, mem_singleton] at hs
            rcases hs with rfl | rfl <;> assumption
          · rw [card_pair hne, hd t (nb_sub h1)]
        rw [← h4] at hwt
        exact hwn (mem_union_left _ hwt)
    have : t ∈ U \ ({u, u'} ∪ nb G U u) := mem_sdiff.2 ⟨nb_sub ht, htn⟩
    rw [hw, mem_singleton] at this
    subst this; exact irr ht
  have h1 : U.powersetCard 1 ∪ U.image (nb G U) ⊆ F G U := by
    intro S hS
    simp only [F, mem_filter, mem_powerset]
    rcases mem_union.1 hS with h | h
    · obtain ⟨h1, h2⟩ := mem_powersetCard.1 h
      obtain ⟨w, rfl⟩ := card_eq_one.1 h2
      have hwU := h1 (mem_singleton_self w)
      obtain ⟨t, ht⟩ := card_pos.1 (by rw [hd w hwU]; omega : 0 < #(nb G U w))
      refine ⟨h1, t, nb_sub ht, fun s hs => ?_⟩
      rw [mem_singleton.1 hs]; exact (mem_nb.1 ht).2.symm
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 h
      exact ⟨nb_sub, w, hw, fun s hs => (mem_nb.1 hs).2⟩
  have h2 : Disjoint (U.powersetCard 1) (U.image (nb G U)) := by
    rw [disjoint_left]; intro S h3 h4
    obtain ⟨w, hw, rfl⟩ := mem_image.1 h4
    have := (mem_powersetCard.1 h3).2
    rw [hd w hw] at this; omega
  have h3 := card_le_card h1
  rw [card_union_of_disjoint h2, card_powersetCard, card_image_of_injOn hinj, hU] at h3
  simpa using h3

end Swarm
