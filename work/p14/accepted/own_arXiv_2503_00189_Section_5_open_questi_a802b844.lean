import Mathlib

namespace Swarm

open Finset

/-- A finite `2 → 1` hypergraph on the vertex set `V`: a set of hyperedges, each of them a pair
`(t, h)` where `t` is the set of its two tail-vertices and `h`, not in `t`, is its only
head-vertex. The hyperedge `ab → e` is `({a, b}, e)`; its vertex set is `{a, b, e}`. -/
structure TwoOneHypergraph (V : Type) [DecidableEq V] where
  /-- the hyperedges, written as (tail, head) -/
  edges : Finset (Finset V × V)
  /-- every hyperedge has exactly two tail-vertices -/
  card_tail : ∀ e ∈ edges, e.1.card = 2
  /-- the head-vertex is not a tail-vertex -/
  head_notMem : ∀ e ∈ edges, e.2 ∉ e.1

/-- `H` contains `I₀ = {ab → e, cd → e}` with `a, b, c, d, e` pairwise distinct
as a subhypergraph. -/
def ContainsI0 {V : Type} [DecidableEq V] (H : TwoOneHypergraph V) : Prop :=
  ∃ a b c d e : V, [a, b, c, d, e].Nodup ∧ (({a, b} : Finset V), e) ∈ H.edges ∧
    (({c, d} : Finset V), e) ∈ H.edges

/-- `H` is properly `k`-colorable: the vertices can be colored with `k` colors such that every
hyperedge contains two vertices of different colors. -/
def ProperlyColorable {V : Type} [DecidableEq V] (H : TwoOneHypergraph V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ e ∈ H.edges, ∃ x ∈ insert e.2 e.1, ∃ y ∈ insert e.2 e.1, f x ≠ f y

/-- Question of B. I. Szabó, "Coloring one-headed directed hypergraphs" (arXiv:2503.00189),
Section 5, answered in the affirmative: every finite `2 → 1` hypergraph that avoids `I₀`
admits a proper 3-coloring. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : TwoOneHypergraph V),
    ¬ ContainsI0 H → ProperlyColorable H 3

variable {V : Type} [DecidableEq V]

/-- Every nonempty subset `U` of `X` has a nonempty part `U₀` such that arcs from `U₀` into `U`
stay in `U₀` and `U₀` is bipartite. (Equivalent to: no odd directed cycle in `X`.) -/
def Good (N : V → Finset V) (X : Finset V) : Prop :=
  ∀ U ⊆ X, U.Nonempty → ∃ U₀ ⊆ U, U₀.Nonempty ∧ ∃ s : V → Bool,
    ∀ x ∈ U₀, ∀ y ∈ N x, y ∈ U → y ∈ U₀ ∧ s x ≠ s y

lemma good_insert {N : V → Finset V} {X : Finset V} {v : V} (hX : Good N X)
    (hv : v ∉ N v) (hin : ∀ x ∈ X, v ∉ N x) : Good N (insert v X) := by
  intro U hU hne
  by_cases h : (U.erase v).Nonempty
  · obtain ⟨U₀, h1, h2, s, hs⟩ := hX (U.erase v) (by
      intro x hx
      have := hU (mem_of_mem_erase hx)
      exact (mem_insert.1 this).resolve_left (ne_of_mem_erase hx)) h
    refine ⟨U₀, h1.trans (erase_subset _ _), h2, s, fun x hx y hy hyU => ?_⟩
    apply hs x hx y hy
    refine mem_erase.2 ⟨?_, hyU⟩
    rintro rfl
    have hxU := h1 hx
    have := hU (mem_of_mem_erase hxU)
    exact hin x ((mem_insert.1 this).resolve_left (ne_of_mem_erase hxU)) hy
  · have hUv : ∀ x ∈ U, x = v := by
      intro x hx
      by_contra hxv
      exact h ⟨x, mem_erase.2 ⟨hxv, hx⟩⟩
    refine ⟨U, Subset.rfl, hne, fun _ => true, fun x hx y hy hyU => ?_⟩
    rw [hUv x hx, hUv y hyU] at hy
    exact absurd hy hv

lemma good_empty (N : V → Finset V) : Good N ∅ := by
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  exact absurd (hU hx) (notMem_empty _)

/-- Majority 2-coloring extending a given coloring outside `U`. -/
lemma majority_two {N : V → Finset V} {X : Finset V} (hX : Good N X) :
    ∀ n : ℕ, ∀ U ⊆ X, U.card = n → ∀ p : V → Bool, ∃ f : V → Bool,
      (∀ x ∉ U, f x = p x) ∧
      ∀ x ∈ U, 2 * ((N x).filter (fun y => f y = f x)).card ≤ (N x).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU hn p
  by_cases hne : U.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨p, fun _ _ => rfl, fun x hx => absurd hx (notMem_empty _)⟩
  by_cases hA : ∃ x ∈ U, ∃ b : Bool,
      (N x).card ≤ 2 * ((N x).filter (fun y => y ∉ U ∧ p y = b)).card
  · obtain ⟨x, hx, b, hb⟩ := hA
    obtain ⟨f, hf1, hf2⟩ := ih (U.erase x).card (hn ▸ card_erase_lt_of_mem hx) (U.erase x)
      ((erase_subset _ _).trans hU) rfl (Function.update p x (!b))
    have hfx : f x = !b := by
      rw [hf1 x (notMem_erase _ _)]; simp
    have hfo : ∀ y ∉ U, f y = p y := by
      intro y hy
      have hyx : y ≠ x := fun h => hy (h ▸ hx)
      rw [hf1 y (fun h => hy (mem_of_mem_erase h))]
      simp [hyx]
    refine ⟨f, hfo, fun z hz => ?_⟩
    by_cases hzx : z = x
    · subst hzx
      have hd : Disjoint ((N z).filter (fun y => y ∉ U ∧ p y = b))
          ((N z).filter (fun y => f y = f z)) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        have h1 := (mem_filter.1 hy).2
        have h2 := (mem_filter.1 hy').2
        rw [hfo y h1.1, h1.2, hfx] at h2
        cases b <;> simp at h2
      have := card_le_card (union_subset (filter_subset (fun y => y ∉ U ∧ p y = b) (N z))
        (filter_subset (fun y => f y = f z) (N z)))
      rw [card_union_of_disjoint hd] at this
      omega
    · exact hf2 z (mem_erase.2 ⟨hzx, hz⟩)
  · push Not at hA
    obtain ⟨U₀, h1, h2, s, hs⟩ := hX U hU hne
    obtain ⟨f, hf1, hf2⟩ := ih (U \ U₀).card (by
      rw [← hn]
      exact card_lt_card (sdiff_ssubset h1 h2)) (U \ U₀) (sdiff_subset.trans hU) rfl
      (fun y => if y ∈ U₀ then s y else p y)
    have hf0 : ∀ y ∈ U₀, f y = s y := by
      intro y hy
      rw [hf1 y (fun h => (mem_sdiff.1 h).2 hy)]
      simp [hy]
    have hfo : ∀ y ∉ U, f y = p y := by
      intro y hy
      rw [hf1 y (fun h => hy (mem_sdiff.1 h).1)]
      have : y ∉ U₀ := fun h => hy (h1 h)
      simp [this]
    refine ⟨f, hfo, fun x hx => ?_⟩
    by_cases hx0 : x ∈ U₀
    · have hsub : (N x).filter (fun y => f y = f x) ⊆
          (N x).filter (fun y => y ∉ U ∧ p y = f x) := by
        intro y hy
        obtain ⟨hyN, hyf⟩ := mem_filter.1 hy
        have hyU : y ∉ U := by
          intro hyU
          obtain ⟨h3, h4⟩ := hs x hx0 y hyN hyU
          rw [hf0 y h3, hf0 x hx0] at hyf
          exact h4 hyf.symm
        exact mem_filter.2 ⟨hyN, hyU, by rw [← hfo y hyU, hyf]⟩
      have h5 := card_le_card hsub
      have h6 := hA x hx (f x)
      omega
    · exact hf2 x (mem_sdiff.2 ⟨hx, hx0⟩)

/-- Peeling: a set in which every vertex has at most 6 neighbours is 6-colorable, or contains
a nonempty subset closed under taking neighbours. -/
lemma peel (M : V → Finset V) (hsymm : ∀ x y, y ∈ M x → x ∈ M y) (hirr : ∀ x, x ∉ M x) :
    ∀ n : ℕ, ∀ H : Finset V, H.card = n → (∀ x ∈ H, (M x).card ≤ 6) →
      (∃ f : V → Fin 6, ∀ x ∈ H, ∀ y ∈ H, y ∈ M x → f x ≠ f y) ∨
      ∃ K ⊆ H, K.Nonempty ∧ ∀ x ∈ K, M x ⊆ K := by
  intro n
  induction n with
  | zero =>
    intro H hH _
    rw [card_eq_zero] at hH
    subst hH
    exact Or.inl ⟨fun _ => 0, fun x hx => absurd hx (notMem_empty _)⟩
  | succ n ih =>
    intro H hH hdeg
    by_cases hx : ∃ x ∈ H, ¬ M x ⊆ H
    · obtain ⟨x, hxH, hxM⟩ := hx
      rcases ih (H.erase x) (by rw [card_erase_of_mem hxH, hH]; rfl)
        (fun y hy => hdeg y (mem_of_mem_erase hy)) with ⟨f, hf⟩ | ⟨K, hK, h⟩
      · left
        have hlt : (M x ∩ H).card < 6 := by
          refine lt_of_lt_of_le (card_lt_card ?_) (hdeg x hxH)
          refine ⟨inter_subset_left, fun h => hxM fun y hy => (mem_inter.1 (h hy)).2⟩
        obtain ⟨k, hk⟩ : ∃ k : Fin 6, k ∉ (M x ∩ H).image f := by
          by_contra hcon
          push Not at hcon
          have h1 : (univ : Finset (Fin 6)) ⊆ (M x ∩ H).image f := fun k _ => hcon k
          have h2 := (card_le_card h1).trans card_image_le
          simp at h2
          omega
        have hk' : ∀ y ∈ H, y ∈ M x → f y ≠ k := fun y hy hyM h =>
          hk (mem_image.2 ⟨y, mem_inter.2 ⟨hyM, hy⟩, h⟩)
        refine ⟨Function.update f x k, fun a ha b hb hab => ?_⟩
        by_cases hax : a = x
        · subst hax
          have hba : b ≠ a := fun h => hirr a (h ▸ hab)
          simpa [hba] using (hk' b hb hab).symm
        · by_cases hbx : b = x
          · subst hbx
            simpa [hax] using hk' a ha (hsymm _ _ hab)
          · simpa [hax, hbx] using
              hf a (mem_erase.2 ⟨hax, ha⟩) b (mem_erase.2 ⟨hbx, hb⟩) hab
      · exact Or.inr ⟨K, hK.trans (erase_subset _ _), h⟩
    · push Not at hx
      exact Or.inr ⟨H, Subset.rfl, card_pos.1 (by omega), hx⟩

lemma exists_perm (i j : Fin 6) (h : i ≠ j) : ∃ e : Equiv.Perm (Fin 6), e i = 0 ∧ e j = 1 := by
  refine ⟨(Equiv.swap i 0).trans (Equiv.swap (Equiv.swap i 0 j) 1), ?_, ?_⟩
  · revert i j; decide
  · simp

lemma exists_two (I : Finset (Fin 6)) (h : I.card ≤ 3) : ∃ i j : Fin 6, i ≠ j ∧ i ∉ I ∧ j ∉ I := by
  have h1 : 1 < Iᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 h1
  exact ⟨i, j, hij, mem_compl.1 hi, mem_compl.1 hj⟩

lemma fin_split (a b : Fin 6) (h : a ≠ b) (h3 : (⟨a.1 / 2, by omega⟩ : Fin 3) = ⟨b.1 / 2, by omega⟩) :
    decide (a.1 % 2 = 0) ≠ decide (b.1 % 2 = 0) := by
  revert a b; decide

/-- A digraph with out-degrees at most 3 can be partitioned into three good parts. -/
lemma partition (N : V → Finset V) (hN : ∀ x, (N x).card ≤ 3) (hirr : ∀ x, x ∉ N x) :
    ∀ n : ℕ, ∀ A : Finset V, A.card = n →
      ∃ c : V → Fin 3, ∀ i, Good N (A.filter (fun x => c x = i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn
  by_cases hne : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨fun _ => 0, fun i => by simpa using good_empty N⟩
  by_cases hlow : ∃ v ∈ A, (A.filter (fun u => v ∈ N u)).card ≤ 2
  · -- a vertex of in-degree at most two is added as a source
    obtain ⟨v, hv, hin⟩ := hlow
    obtain ⟨c, hc⟩ := ih (A.erase v).card (hn ▸ card_erase_lt_of_mem hv) (A.erase v) rfl
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ∉ (A.filter (fun u => v ∈ N u)).image c := by
      by_contra hcon
      push Not at hcon
      have h1 : (univ : Finset (Fin 3)) ⊆ (A.filter (fun u => v ∈ N u)).image c :=
        fun k _ => hcon k
      have h2 := (card_le_card h1).trans card_image_le
      simp at h2
      omega
    refine ⟨Function.update c v k, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik
      have : A.filter (fun x => Function.update c v i x = i) =
          insert v ((A.erase v).filter (fun x => c x = i)) := by
        ext x
        by_cases hx : x = v
        · subst hx; simp [hv]
        · simp [hx]
      rw [this]
      refine good_insert (hc i) (hirr v) fun x hx hvx => hk ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_image.2 ⟨x, mem_filter.2 ⟨mem_of_mem_erase h1, hvx⟩, h2⟩
    · have : A.filter (fun x => Function.update c v k x = i) =
          (A.erase v).filter (fun x => c x = i) := by
        ext x
        by_cases hx : x = v
        · subst hx; simp [Ne.symm hik]
        · simp [hx]
      rw [this]
      exact hc i
  · push Not at hlow
    -- now all in-degrees are exactly three
    have hsum : ∑ v ∈ A, (A.filter (fun u => v ∈ N u)).card = ∑ u ∈ A, (A.filter (fun v => v ∈ N u)).card := by
      simp only [card_filter]
      exact sum_comm
    have hout : ∀ u ∈ A, (A.filter (fun v => v ∈ N u)).card ≤ 3 := fun u _ =>
      (card_le_card fun v hv => (mem_filter.1 hv).2).trans (hN u)
    have hin : ∀ v ∈ A, (A.filter (fun u => v ∈ N u)).card = 3 := by
      intro v hv
      by_contra hcon
      have h1 : ∑ v ∈ A, 3 < ∑ v ∈ A, (A.filter (fun u => v ∈ N u)).card :=
        sum_lt_sum (fun w hw => hlow w hw) ⟨v, hv, lt_of_le_of_ne (hlow v hv) (Ne.symm hcon)⟩
      have h2 := sum_le_sum hout
      omega
    obtain ⟨v, hv⟩ := hne
    let M : V → Finset V := fun x => A.filter (fun u => x ∈ A ∧ (x ∈ N u ∨ u ∈ N x))
    have hMmem : ∀ x y, y ∈ M x ↔ y ∈ A ∧ x ∈ A ∧ (x ∈ N y ∨ y ∈ N x) := by
      intro x y; simp [M]
    have hMcard : ∀ x ∈ A.erase v, (M x).card ≤ 6 := by
      intro x hx
      have hxA := mem_of_mem_erase hx
      have hsub : M x ⊆ A.filter (fun u => x ∈ N u) ∪ A.filter (fun u => u ∈ N x) := by
        intro y hy
        obtain ⟨h1, _, h2⟩ := (hMmem x y).1 hy
        rcases h2 with h2 | h2
        · exact mem_union_left _ (mem_filter.2 ⟨h1, h2⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨h1, h2⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := hin x hxA
      have h3 := hout x hxA
      omega
    rcases peel M (fun x y h => by rw [hMmem] at *; tauto)
      (fun x h => by rw [hMmem] at h; exact (hirr x) (by tauto)) _ (A.erase v) rfl hMcard with
      ⟨f, hf⟩ | ⟨K, hK, hKne, hKc⟩
    · -- six colors on `A \ {v}`, paired so that `v` becomes a source of its part
      obtain ⟨i, j, hij, hi, hj⟩ := exists_two ((A.filter (fun u => v ∈ N u)).image f)
        (card_image_le.trans (hin v hv).le)
      obtain ⟨e, hei, hej⟩ := exists_perm i j hij
      let g : V → Fin 3 := fun x => ⟨(e (f x)).1 / 2, by omega⟩
      have hgood : ∀ k, Good N ((A.erase v).filter (fun x => g x = k)) := by
        intro k U hU hUne
        refine ⟨U, Subset.rfl, hUne, fun x => decide ((e (f x)).1 % 2 = 0),
          fun x hx y hy hyU => ⟨hyU, ?_⟩⟩
        obtain ⟨hxA, hxk⟩ := mem_filter.1 (hU hx)
        obtain ⟨hyA, hyk⟩ := mem_filter.1 (hU hyU)
        apply fin_split
        · intro h
          exact hf x hxA y hyA ((hMmem x y).2
            ⟨mem_of_mem_erase hyA, mem_of_mem_erase hxA, Or.inr hy⟩) (e.injective h)
        · exact hxk.trans hyk.symm
      refine ⟨Function.update g v 0, fun k => ?_⟩
      by_cases hk : k = 0
      · subst hk
        have : A.filter (fun x => Function.update g v 0 x = 0) =
            insert v ((A.erase v).filter (fun x => g x = 0)) := by
          ext x
          by_cases hx : x = v
          · subst hx; simp [hv]
          · simp [hx]
        rw [this]
        refine good_insert (hgood 0) (hirr v) fun x hx hvx => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        have hxI : f x ∈ (A.filter (fun u => v ∈ N u)).image f :=
          mem_image.2 ⟨x, mem_filter.2 ⟨mem_of_mem_erase h1, hvx⟩, rfl⟩
        have h3 : (e (f x)).1 / 2 = 0 := congrArg Fin.val h2
        have h4 : e (f x) = 0 ∨ e (f x) = 1 := by
          rcases (show (e (f x)).1 = 0 ∨ (e (f x)).1 = 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases h4 with h | h
        · exact hi (e.injective (h.trans hei.symm) ▸ hxI)
        · exact hj (e.injective (h.trans hej.symm) ▸ hxI)
      · have : A.filter (fun x => Function.update g v 0 x = k) =
            (A.erase v).filter (fun x => g x = k) := by
          ext x
          by_cases hx : x = v
          · subst hx; simp [Ne.symm hk]
          · simp [hx]
        rw [this]
        exact hgood k
    · -- a closed proper part `K`: color `K` and `A \ K` separately
      have hKA : K ⊆ A := hK.trans (erase_subset _ _)
      have hvK : v ∉ K := fun h => notMem_erase v A (hK h)
      obtain ⟨c1, hc1⟩ := ih K.card (hn ▸ card_lt_card ⟨hKA, fun h => hvK (h hv)⟩) K rfl
      obtain ⟨c2, hc2⟩ := ih (A \ K).card (hn ▸ card_lt_card (sdiff_ssubset hKA hKne)) (A \ K) rfl
      refine ⟨fun x => if x ∈ K then c1 x else c2 x, fun k U hU hUne => ?_⟩
      by_cases hUK : (U ∩ K).Nonempty
      · obtain ⟨U₀, h1, h2, s, hs⟩ := hc1 k (U ∩ K) (by
          intro x hx
          obtain ⟨hxU, hxK⟩ := mem_inter.1 hx
          have := (mem_filter.1 (hU hxU)).2
          simp only [hxK, ite_true] at this
          exact mem_filter.2 ⟨hxK, this⟩) hUK
        refine ⟨U₀, h1.trans inter_subset_left, h2, s, fun x hx y hy hyU => ?_⟩
        apply hs x hx y hy
        have hxK := (mem_inter.1 (h1 hx)).2
        exact mem_inter.2 ⟨hyU, hKc x hxK ((hMmem x y).2
          ⟨(mem_filter.1 (hU hyU)).1, hKA hxK, Or.inr hy⟩)⟩
      · refine hc2 k U (fun x hx => ?_) hUne
        have hxK : x ∉ K := fun h => hUK ⟨x, mem_inter.2 ⟨hx, h⟩⟩
        obtain ⟨h1, h2⟩ := mem_filter.1 (hU hx)
        simp only [hxK, ite_false] at h2
        exact mem_filter.2 ⟨mem_sdiff.2 ⟨h1, hxK⟩, h2⟩

/-- the color of a vertex of part `i`: one of the two colors different from `i` -/
def pick (i : Fin 3) (b : Bool) : Fin 3 := if b then i + 1 else i + 2

lemma pick_same (i : Fin 3) (a b : Bool) (h : pick i a = pick i b) : a = b := by
  revert i a b; decide

lemma pick_diff (i j : Fin 3) (a b : Bool) (hij : j ≠ i) (h : pick j a = pick i b) :
    decide (j ≠ i + 1) = b := by
  revert i j a b; decide

/-- Digraphs with out-degrees at most 3 are majority 3-colorable. -/
lemma majority_three [Fintype V] (N : V → Finset V) (hN : ∀ x, (N x).card ≤ 3)
    (hirr : ∀ x, x ∉ N x) :
    ∃ F : V → Fin 3, ∀ x, 2 * ((N x).filter (fun y => F y = F x)).card ≤ (N x).card := by
  obtain ⟨c, hc⟩ := partition N hN hirr _ univ rfl
  have h := fun i => majority_two (hc i) _ _ Subset.rfl rfl (fun y => decide (c y ≠ i + 1))
  choose f hf1 hf2 using h
  refine ⟨fun x => pick (c x) (f (c x) x), fun x => ?_⟩
  refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_))
    (hf2 (c x) x (mem_filter.2 ⟨mem_univ _, rfl⟩))
  intro y hy
  obtain ⟨hyN, hyF⟩ := mem_filter.1 hy
  refine mem_filter.2 ⟨hyN, ?_⟩
  by_cases hcy : c y = c x
  · simp only [hcy] at hyF
    exact pick_same _ _ _ hyF
  · rw [hf1 (c x) y (by simp [hcy])]
    exact pick_diff _ _ _ _ hcy hyF

/-- A family of pairwise intersecting pairs is a star or lies in a triangle. -/
lemma star_or_triangle (P : Finset V → Prop) (h2 : ∀ t, P t → t.card = 2)
    (hint : ∀ t t', P t → P t' → ¬ Disjoint t t') :
    (∀ t, ¬ P t) ∨ (∃ a, ∀ t, P t → a ∈ t) ∨
    ∃ T : Finset V, T.card = 3 ∧ (∀ t, P t → t ⊆ T) ∧ ∀ x ∈ T, ∃ t, P t ∧ x ∈ t := by
  by_cases h0 : ∀ t, ¬ P t
  · exact Or.inl h0
  by_cases h1 : ∃ a, ∀ t, P t → a ∈ t
  · exact Or.inr (Or.inl h1)
  right; right
  push Not at h0 h1
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (h2 t0 ht0)
  obtain ⟨t1, ht1, hat1⟩ := h1 a
  obtain ⟨t2, ht2, hbt2⟩ := h1 b
  have hb1 : b ∈ t1 := by
    have := hint _ _ ht0 ht1
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨x, hx, hx'⟩ := this
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact absurd hx' hat1
    · exact hx'
  have ha2 : a ∈ t2 := by
    have := hint _ _ ht0 ht2
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨x, hx, hx'⟩ := this
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hx'
    · exact absurd hx' hbt2
  have key : ∀ t : Finset V, t.card = 2 → ∀ x ∈ t, ∃ y, y ≠ x ∧ t = {x, y} := by
    intro t ht x hx
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 ht
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨q, hpq.symm, rfl⟩
    · exact ⟨p, hpq, pair_comm _ _⟩
  obtain ⟨c, hcb, rfl⟩ := key t1 (h2 _ ht1) b hb1
  obtain ⟨d, hda, rfl⟩ := key t2 (h2 _ ht2) a ha2
  have hdc : d = c := by
    have := hint _ _ ht1 ht2
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨x, hx, hx'⟩ := this
    simp only [mem_insert, mem_singleton] at hx hx' hat1 hbt2
    clear key h2 hint h1 hb1 ha2 ht0 ht1 ht2
    grind
  subst hdc
  refine ⟨{a, b, d}, ?_, ?_, ?_⟩
  · rw [card_eq_three]
    exact ⟨a, b, d, hab, hda.symm, hcb.symm, rfl⟩
  · intro t ht
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 (h2 t ht)
    have i0 := hint _ _ ht0 ht
    have i1 := hint _ _ ht1 ht
    have i2 := hint _ _ ht2 ht
    rw [Finset.not_disjoint_iff] at i0 i1 i2
    simp only [mem_insert, mem_singleton] at i0 i1 i2
    intro x hx
    simp only [mem_insert, mem_singleton] at hx hat1 hbt2 ⊢
    clear key h2 hint h1 hb1 ha2 ht0 ht1 ht2 ht
    obtain ⟨u, hu, hu'⟩ := i0
    obtain ⟨w, hw, hw'⟩ := i1
    obtain ⟨z, hz, hz'⟩ := i2
    grind
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, ht0, by simp⟩
    · exact ⟨_, ht0, by simp⟩
    · exact ⟨_, ht1, by simp⟩

theorem solution : Statement := by
  intro V _ _ H hI
  have hint : ∀ v : V, ∀ t t', (t, v) ∈ H.edges → (t', v) ∈ H.edges → ¬ Disjoint t t' := by
    intro v t t' ht ht' hd
    apply hI
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (H.card_tail _ ht)
    obtain ⟨c, d, hcd, h'⟩ := card_eq_two.1 (H.card_tail _ ht')
    simp only at h'
    subst h'
    have h1 := H.head_notMem _ ht
    have h2 := H.head_notMem _ ht'
    refine ⟨a, b, c, d, v, ?_, ht, ht'⟩
    simp only [Finset.disjoint_left, mem_insert, mem_singleton] at hd h1 h2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  have hN : ∀ v : V, ∃ S : Finset V, S.card ≤ 3 ∧ v ∉ S ∧ ∀ t, (t, v) ∈ H.edges →
      S.card < 2 * (S ∩ t).card := by
    intro v
    rcases star_or_triangle (fun t => (t, v) ∈ H.edges) (fun t ht => H.card_tail _ ht)
      (hint v) with h | ⟨a, ha⟩ | ⟨T, hT, h1, h2⟩
    · exact ⟨∅, by simp, by simp, fun t ht => absurd ht (h t)⟩
    · by_cases hav : a = v
      · refine ⟨∅, by simp, by simp, fun t ht => absurd (ha t ht) ?_⟩
        rw [hav]
        exact H.head_notMem _ ht
      · refine ⟨{a}, by simp, by simpa using Ne.symm hav, fun t ht => ?_⟩
        rw [singleton_inter_of_mem (ha t ht)]
        simp
    · refine ⟨T, hT.le, fun hv => ?_, fun t ht => ?_⟩
      · obtain ⟨t, ht, hvt⟩ := h2 v hv
        exact H.head_notMem _ ht hvt
      · rw [inter_eq_right.2 (h1 t ht), hT, H.card_tail _ ht]
        norm_num
  choose N hN1 hN2 hN3 using hN
  obtain ⟨F, hF⟩ := majority_three N hN1 hN2
  refine ⟨F, ?_⟩
  rintro ⟨t, v⟩ he
  by_contra hcon
  push Not at hcon
  have h1 := hN3 v t he
  have h2 := hF v
  have hsub : N v ∩ t ⊆ (N v).filter (fun y => F y = F v) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
    exact mem_filter.2 ⟨hy1, hcon y (mem_insert_of_mem hy2) v (mem_insert_self _ _)⟩
  have h3 := card_le_card hsub
  omega

end Swarm
