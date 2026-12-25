import Mathlib

namespace Swarm

/-- A set `X` of vertices of `H` is dominating if every vertex of `H` lies in `X` or has a
neighbour in `X`, i.e. `N[X] = V(H)`. -/
def IsDominating {W : Type*} (H : SimpleGraph W) (X : Set W) : Prop :=
  ∀ v, v ∈ X ∨ ∃ w ∈ X, H.Adj v w

/-- The domatic number `DOM(H)` of a finite graph `H`: the maximum number of parts in a partition
of the vertex set of `H` into dominating sets. (The parts of a `Finpartition` are nonempty,
pairwise disjoint and have union `V(H)`.) -/
noncomputable def domaticNumber {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) : ℕ :=
  sSup {k | ∃ P : Finpartition (Finset.univ : Finset W),
    (∀ X ∈ P.parts, IsDominating H (X : Set W)) ∧ P.parts.card = k}

/-- Problem 4 of arXiv:2606.02030 (the bound claimed by Zelinka in 1983): every finite simple graph
`G` satisfies `DOM(L(G)) ≥ δ(G)`, where `L(G)` is the line graph of `G` and `δ(G)` the minimum
degree of `G`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.minDegree ≤ domaticNumber G.lineGraph

section Vizing

open Classical

variable {V : Type*} {κ : Type*}

/-- `c` is a partial proper edge colouring of `G`: `c x y` is the colour of the edge `xy`,
or `none` if that edge is not coloured (or not an edge). -/
structure PC (G : SimpleGraph V) (c : V → V → Option κ) : Prop where
  symm : ∀ x y, c x y = c y x
  adj : ∀ x y a, c x y = some a → G.Adj x y
  proper : ∀ x y z a, c x y = some a → c x z = some a → y = z

/-- `c` is a proper colouring of all edges of `G`. -/
def Full (G : SimpleGraph V) (c : V → V → Option κ) : Prop :=
  PC G c ∧ ∀ x y, G.Adj x y → c x y ≠ none

/-- `c` colours all edges of `G` except `uv`. -/
structure Near (G : SimpleGraph V) (u v : V) (c : V → V → Option κ) : Prop where
  pc : PC G c
  huv : G.Adj u v
  none_uv : c u v = none
  only : ∀ x y, G.Adj x y → c x y = none → (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- The colour `a` is missing at `x`. -/
def Miss (c : V → V → Option κ) (x : V) (a : κ) : Prop := ∀ y, c x y ≠ some a

/-- Change the colour of the edge `uv` to `o`. -/
noncomputable def upd (c : V → V → Option κ) (u v : V) (o : Option κ) : V → V → Option κ :=
  fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then o else c x y

lemma finish {G : SimpleGraph V} {u v : V} {c : V → V → Option κ} (h : Near G u v c) {a : κ}
    (hu : Miss c u a) (hv : Miss c v a) : Full G (upd c u v (some a)) := by
  have hne := h.huv.ne
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    have := h.pc.symm x y
    unfold upd; split_ifs <;> first | rfl | tauto
  · intro x y b hb
    unfold upd at hb; split_ifs at hb with h1
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.huv
      · exact h.huv.symm
    · exact h.pc.adj _ _ _ hb
  · intro x y z b h1 h2
    have hp := h.pc.proper x y z b
    have hu1 := hu y; have hu2 := hu z; have hv1 := hv y; have hv2 := hv z
    unfold upd at h1 h2
    split_ifs at h1 h2 with h3 h4 h4
    · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨h5, rfl⟩ | ⟨h5, rfl⟩ <;>
        first | rfl | exact absurd h5 hne | exact absurd h5.symm hne
    · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    · exact hp h1 h2
  · intro x y hxy
    unfold upd; split_ifs with h1
    · simp
    · intro h2; exact h1 (h.only x y hxy h2)

lemma shift {G : SimpleGraph V} {u v w : V} {c : V → V → Option κ} (h : Near G u v c) {a : κ}
    (hv : Miss c v a) (hw : c u w = some a) :
    Near G u w (upd (upd c u w none) u v (some a)) := by
  have hne := h.huv.ne
  have hadj := h.pc.adj _ _ _ hw
  have hwv : w ≠ v := by rintro rfl; rw [h.none_uv] at hw; cases hw
  have hwu : c w u = some a := by rw [h.pc.symm]; exact hw
  have hne' := hadj.ne
  refine ⟨⟨?_, ?_, ?_⟩, hadj, ?_, ?_⟩
  · intro x y
    have := h.pc.symm x y
    unfold upd; split_ifs <;> first | rfl | tauto
  · intro x y b hb
    unfold upd at hb; split_ifs at hb with h1
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.huv
      · exact h.huv.symm
    · exact h.pc.adj _ _ _ hb
  · have key : ∀ x y z b, ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) → a = b →
        ¬ ((x = u ∧ z = w) ∨ (x = w ∧ z = u)) → c x z = some b → y = z := by
      rintro x y z b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) rfl h2 h3
      · exact absurd (Or.inl ⟨rfl, h.pc.proper _ _ _ _ h3 hw⟩) h2
      · exact absurd h3 (hv z)
    intro x y z b h1 h2
    have hp := h.pc.proper x y z b
    unfold upd at h1 h2
    split_ifs at h1 h2 with h3 h4 h4 h5 h5 h6
    · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨h5, rfl⟩ | ⟨h5, rfl⟩ <;>
        first | rfl | exact absurd h5 hne | exact absurd h5.symm hne
    · exact key x y z b h3 (by simpa using h1) (by assumption) h2
    · exact (key x z y b (by assumption) (by simpa using h2) (by assumption) h1).symm
    · exact hp h1 h2
  · unfold upd
    rw [ite_eq_right, ite_eq_left]
    · simp
    · rintro (⟨_, h1⟩ | ⟨h1, _⟩)
      · exact hwv h1
      · exact hne h1
  · intro x y hxy h1
    unfold upd at h1
    split_ifs at h1 with h2 h3
    · exact h3
    · exact absurd (h.only x y hxy h1) h2

/-- Fan step: the colour missing at `x` is the colour of the edge `uy`. -/
def Step (c : V → V → Option κ) (u x y : V) : Prop := ∃ a, Miss c x a ∧ c u y = some a

lemma fan {G : SimpleGraph V} {u : V} : ∀ (n : ℕ) (c : V → V → Option κ) (v : V) (p : ℕ → V),
    Near G u v c → p 0 = v → (∀ t < n, Step c u (p t) (p (t+1))) →
    (∃ a, Miss c u a ∧ Miss c (p n) a) → ∃ c' : V → V → Option κ, Full G c' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c v p h h0 hs ⟨a, ha, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [h0] at hn; exact ⟨_, finish h ha hn⟩
  by_cases h1 : ∃ t, 1 ≤ t ∧ t ≤ n ∧ p t = v
  · obtain ⟨t, ht1, ht2, ht3⟩ := h1
    refine ih (n - t) (by omega) c v (fun s => p (t + s)) h (by simpa using ht3) ?_ ⟨a, ha, ?_⟩
    · intro s hs'; exact hs (t + s) (by omega)
    · simpa [Nat.add_sub_cancel' ht2] using hn
  by_cases h2 : ∃ t, 2 ≤ t ∧ t ≤ n ∧ p t = p 1
  · obtain ⟨t, ht1, ht2, ht3⟩ := h2
    refine ih (n - t + 1) (by omega) c v (fun s => if s = 0 then p 0 else p (t + s - 1)) h
      (by simpa using h0) ?_ ⟨a, ha, ?_⟩
    · intro s hs'
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simpa [ht3] using hs 0 hpos
      · have := hs (t + s - 1) (by omega)
        have e : t + s - 1 + 1 = t + (s + 1) - 1 := by omega
        simpa [hs0.ne', e] using this
    · have e : t + (n - t + 1) - 1 = n := by omega
      simpa [e] using hn
  push Not at h1 h2
  obtain ⟨b, hb1, hb2⟩ := hs 0 hpos
  rw [h0] at hb1
  have hN := shift h hb1 hb2
  simp only [Nat.zero_add] at hb2 hN
  have hne := h.huv.ne
  have hmu : ∀ x, x ≠ v → x ≠ u → ∀ d, Miss c x d →
      Miss (upd (upd c u (p 1) none) u v (some b)) x d := by
    intro x hx hx' d hd y hy
    unfold upd at hy
    split_ifs at hy with h3 h4
    · rcases h3 with ⟨h5, _⟩ | ⟨h5, _⟩
      · exact hx' h5
      · exact hx h5
    · exact hd y hy
  have hpu : ∀ t, 1 ≤ t → t ≤ n → p t ≠ u := by
    intro t ht1 ht2 e
    obtain ⟨d, _, hd⟩ := hs (t-1) (by omega)
    rw [Nat.sub_add_cancel ht1] at hd
    exact (h.pc.adj _ _ _ hd).ne e.symm
  refine ih (n-1) (by omega) _ (p 1) (fun s => p (s+1)) hN rfl ?_ ⟨a, ?_, ?_⟩
  · intro s hs'
    obtain ⟨d, hd1, hd2⟩ := hs (s+1) (by omega)
    refine ⟨d, hmu _ (h1 _ (by omega) (by omega)) (hpu _ (by omega) (by omega)) d hd1, ?_⟩
    have e1 := h1 (s+1+1) (by omega) (by omega)
    have e2 := h2 (s+1+1) (by omega) (by omega)
    unfold upd
    rw [ite_eq_right, ite_eq_right]
    · exact hd2
    · rintro (⟨_, h3⟩ | ⟨h3, h4⟩)
      · exact e2 h3
      · exact hpu 1 le_rfl hpos h3.symm
    · rintro (⟨_, h3⟩ | ⟨h3, h4⟩)
      · exact e1 h3
      · exact hne h3
  · intro y hy
    unfold upd at hy
    split_ifs at hy with h3 h4
    · have : b = a := by simpa using hy
      subst this; exact ha _ hb2
    · exact ha y hy
  · have e : n - 1 + 1 = n := by omega
    simp only [e]
    exact hmu _ (h1 n hpos le_rfl) (hpu n hpos le_rfl) a hn

/-- In a graph with maximum degree at most two, three distinct vertices of degree at most one
do not lie in one component. -/
lemma three_ends [Fintype V] (K : SimpleGraph V) (h2 : ∀ x, K.degree x ≤ 2) {u x y : V}
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (du : K.degree u ≤ 1) (dx : K.degree x ≤ 1)
    (dy : K.degree y ≤ 1) : ¬ (K.Reachable u x ∧ K.Reachable u y) := by
  rintro ⟨rx, ry⟩
  let S : Set V := {z | K.Reachable u z}
  let H := K.induce S
  have hcon : H.Connected := by
    have := (K.connectedComponentMk u).connected_toSimpleGraph
    have hS : (K.connectedComponentMk u).supp = S := by
      ext z; simp [S, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.reachable_comm]
    unfold SimpleGraph.ConnectedComponent.toSimpleGraph at this
    rw [show H = K.induce S from rfl, ← hS]
    exact this
  have hcard := hcon.card_vert_le_card_edgeSet_add_one
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ z : S, H.degree z ≤ K.degree z.1 := by
    intro z
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ (fun a _ b _ h => Subtype.ext h)
    intro w hw
    have : H.Adj z w := by simpa using hw
    have : K.Adj z.1 w.1 := this
    simpa using this
  let U : S := ⟨u, SimpleGraph.Reachable.refl _⟩
  let X : S := ⟨x, rx⟩
  let Y : S := ⟨y, ry⟩
  have hb : ∑ z : S, (H.degree z + (if z ∈ ({U, X, Y} : Finset S) then 1 else 0)) ≤ ∑ _z : S, 2 := by
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with hz
    · have : K.degree z.1 ≤ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have := hdeg z; omega
    · have := hdeg z; have := h2 z.1; omega
  have h3 : ({U, X, Y} : Finset S).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨U, X, Y, by simpa [U, X] using hux, by simpa [U, Y] using huy,
      by simpa [X, Y] using hxy, rfl⟩
  rw [Finset.sum_add_distrib, hsum, Finset.sum_ite_mem, Finset.univ_inter] at hb
  simp only [Finset.sum_const, smul_eq_mul, mul_one, h3, Finset.card_univ] at hb
  have e1 : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [Nat.card_eq_fintype_card, e1] at hcard
  omega

/-- The edges coloured `α` or `β`. -/
def kempe {G : SimpleGraph V} {c : V → V → Option κ} (h : PC G c) (α β : κ) : SimpleGraph V where
  Adj x y := c x y = some α ∨ c x y = some β
  symm := ⟨fun x y hxy => by rw [h.symm y x]; exact hxy⟩
  loopless := ⟨fun x hx => by
    rcases hx with hx | hx <;> exact (h.adj _ _ _ hx).ne rfl⟩

lemma card_color_le [Fintype V] {G : SimpleGraph V} {c : V → V → Option κ} (h : PC G c) (x : V)
    (α : κ) : (Finset.univ.filter fun y => c x y = some α).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact h.proper _ _ _ _ ha hb

lemma kempe_deg [Fintype V] {G : SimpleGraph V} {c : V → V → Option κ} (h : PC G c) (α β : κ)
    (x : V) : (kempe h α β).degree x ≤ 2 ∧ (Miss c x α ∨ Miss c x β → (kempe h α β).degree x ≤ 1) := by
  have e : (kempe h α β).neighborFinset x =
      (Finset.univ.filter fun y => c x y = some α) ∪ (Finset.univ.filter fun y => c x y = some β) := by
    ext y; rw [SimpleGraph.mem_neighborFinset]; simp [kempe]
  have ha := card_color_le h x α
  have hb := card_color_le h x β
  have hu := Finset.card_union_le (Finset.univ.filter fun y => c x y = some α)
    (Finset.univ.filter fun y => c x y = some β)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e]
  refine ⟨by omega, ?_⟩
  rintro (hm | hm)
  · have : (Finset.univ.filter fun y => c x y = some α) = ∅ := by
      ext y; simpa using hm y
    rw [this] at hu ⊢; simp at hu ⊢; omega
  · have : (Finset.univ.filter fun y => c x y = some β) = ∅ := by
      ext y; simpa using hm y
    rw [this] at hu ⊢; simp at hu ⊢; omega

/-- Swap `α` and `β` on the edges at vertices of `S`. -/
noncomputable def swp (c : V → V → Option κ) (α β : κ) (S : Set V) : V → V → Option κ :=
  fun x y => if x ∈ S then (c x y).map (Equiv.swap α β) else c x y

lemma swp_near {G : SimpleGraph V} {u v : V} {c : V → V → Option κ} (h : Near G u v c) (α β : κ)
    (z : V) : Near G u v (swp c α β {x | (kempe h.pc α β).Reachable z x}) := by
  set S := {x | (kempe h.pc α β).Reachable z x} with hS
  have hnone : ∀ x y, swp c α β S x y = none ↔ c x y = none := by
    intro x y; unfold swp; split_ifs <;> simp
  refine ⟨⟨?_, ?_, ?_⟩, h.huv, (hnone _ _).2 h.none_uv, fun x y hxy hn => h.only x y hxy ((hnone _ _).1 hn)⟩
  · intro x y
    unfold swp
    rw [h.pc.symm y x]
    by_cases hk : c x y = some α ∨ c x y = some β
    · have hk' : (kempe h.pc α β).Adj x y := hk
      have : x ∈ S ↔ y ∈ S :=
        ⟨fun hx => SimpleGraph.Reachable.trans hx hk'.reachable,
          fun hy => SimpleGraph.Reachable.trans hy hk'.symm.reachable⟩
      simp only [this]
    · have : (c x y).map (Equiv.swap α β) = c x y := by
        cases hc : c x y with
        | none => rfl
        | some d =>
          rw [hc] at hk
          simp only [Option.some.injEq, not_or] at hk
          simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
      rw [this]; simp
  · intro x y a ha
    by_contra hn
    have : c x y = none := by
      cases hc : c x y with
      | none => rfl
      | some d => exact absurd (h.pc.adj _ _ _ hc) hn
    rw [(hnone _ _).2 this] at ha; cases ha
  · intro x y w a h1 h2
    unfold swp at h1 h2
    split_ifs at h1 h2 with hx
    · rw [Option.map_eq_some_iff] at h1 h2
      obtain ⟨d, hd, hd'⟩ := h1
      obtain ⟨e, he, he'⟩ := h2
      have : d = e := (Equiv.swap α β).injective (hd'.trans he'.symm)
      subst this
      exact h.pc.proper _ _ _ _ hd he
    · exact h.pc.proper _ _ _ _ h1 h2

lemma extend_near [Finite V] {G : SimpleGraph V} {u v : V} {c : V → V → Option κ}
    (h : Near G u v c) (hm : ∀ x, ∃ a, Miss c x a) : ∃ c' : V → V → Option κ, Full G c' := by
  cases nonempty_fintype V
  by_contra hno
  -- chains
  let Ch : ℕ → V → Prop := fun n x =>
    ∃ p : ℕ → V, p 0 = v ∧ p n = x ∧ ∀ t < n, Step c u (p t) (p (t+1))
  have hdis : ∀ n x, Ch n x → ∀ a, Miss c u a → Miss c x a → False := by
    rintro n x ⟨p, h0, rfl, hs⟩ a hu hx
    exact hno (fan n c v p h h0 hs ⟨a, hu, hx⟩)
  choose m hmm using hm
  let F := {x : V // ∃ n, Ch n x}
  have hg : ∀ x : F, ∃ y : F, c u y.1 = some (m x.1) := by
    rintro ⟨x, n, p, h0, rfl, hs⟩
    have : ¬ Miss c u (m (p n)) := fun hu => hdis n _ ⟨p, h0, rfl, hs⟩ _ hu (hmm _)
    unfold Miss at this
    push Not at this
    obtain ⟨y, hy⟩ := this
    refine ⟨⟨y, n+1, fun t => if t ≤ n then p t else y, by simpa using h0, by simp, ?_⟩, hy⟩
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h1 | rfl
    · simpa [h1.le, Nat.succ_le_of_lt h1] using hs t h1
    · simpa using ⟨m (p t), hmm _, hy⟩
  choose g hg using hg
  have hv0 : ∃ n, Ch n v := ⟨0, fun _ => v, rfl, rfl, by simp⟩
  have hnotinj : ¬ Function.Injective g := by
    intro hi
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hi) ⟨v, hv0⟩
    have := hg x
    rw [hx, h.none_uv] at this
    cases this
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨x, y, hgxy, hxy⟩ := hnotinj
  have hβ : m x.1 = m y.1 := by
    have h1 := hg x; have h2 := hg y
    rw [hgxy, h2] at h1
    exact (Option.some.inj h1).symm
  set β := m x.1 with hβd
  set α := m u with hαd
  have hmx : Miss c x.1 β := hmm _
  have hmy : Miss c y.1 β := by rw [hβ]; exact hmm _
  have hmu : Miss c u α := hmm _
  have hFu : ∀ n z, Ch n z → z ≠ u := by
    rintro n z ⟨p, h0, rfl, hs⟩ e
    cases n with
    | zero => exact h.huv.ne (e.symm.trans h0)
    | succ n =>
      obtain ⟨d, _, hd⟩ := hs n (by omega)
      exact (h.pc.adj _ _ _ hd).ne e.symm
  let K := kempe h.pc α β
  obtain ⟨nx, hnx⟩ := x.2
  obtain ⟨ny, hny⟩ := y.2
  have hT : ∃ n, ∃ z, Ch n z ∧ Miss c z β ∧ ¬ K.Reachable u z := by
    have := three_ends K (fun x => (kempe_deg h.pc α β x).1) (hFu _ _ hnx).symm (hFu _ _ hny).symm
      (fun e => hxy (Subtype.ext e)) ((kempe_deg h.pc α β _).2 (Or.inl hmu))
      ((kempe_deg h.pc α β _).2 (Or.inr hmx)) ((kempe_deg h.pc α β _).2 (Or.inr hmy))
    by_cases hr : K.Reachable u x.1
    · exact ⟨ny, y.1, hny, hmy, fun h' => this ⟨hr, h'⟩⟩
    · exact ⟨nx, x.1, hnx, hmx, hr⟩
  obtain ⟨z, ⟨p, h0, hpz, hs⟩, hzβ, hzu⟩ := Nat.find_spec hT
  have hmin := fun k (hk : k < Nat.find hT) => Nat.find_min hT hk
  set n := Nat.find hT with hn
  have hN := swp_near h α β z
  set S := {x | (kempe h.pc α β).Reachable z x} with hS
  have huS : u ∉ S := fun h' => hzu (SimpleGraph.Reachable.symm h')
  have hcu : ∀ y, swp c α β S u y = c u y := fun y => by unfold swp; rw [ite_eq_right huS]
  refine hno (fan n _ v p hN h0 ?_ ⟨α, ?_, ?_⟩)
  · intro t ht
    obtain ⟨a, ha1, ha2⟩ := hs t ht
    refine ⟨a, ?_, by rw [hcu]; exact ha2⟩
    have haα : a ≠ α := by rintro rfl; exact hmu _ ha2
    intro w hw
    unfold swp at hw
    split_ifs at hw with hS'
    · rw [Option.map_eq_some_iff] at hw
      obtain ⟨d, hd, hd'⟩ := hw
      by_cases haβ : a = β
      · refine hmin t ht ⟨p t, ⟨p, h0, rfl, fun s hs' => hs s (by omega)⟩, haβ ▸ ha1, ?_⟩
        intro h'
        exact hzu (h'.trans (SimpleGraph.Reachable.symm hS'))
      · have : d = a := by
          rw [← Equiv.swap_apply_of_ne_of_ne haα haβ] at hd'
          exact (Equiv.swap α β).injective hd'
        subst this
        exact ha1 _ hd
    · exact ha1 _ hw
  · intro y hy; rw [hcu] at hy; exact hmu y hy
  · intro y hy
    have hzS : p n ∈ S := by rw [hpz]; exact SimpleGraph.Reachable.refl _
    unfold swp at hy
    rw [ite_eq_left hzS, Option.map_eq_some_iff] at hy
    obtain ⟨d, hd, hd'⟩ := hy
    have : d = β := by
      have e : Equiv.swap α β β = α := Equiv.swap_apply_right _ _
      exact (Equiv.swap α β).injective (hd'.trans e.symm)
    subst this
    rw [hpz] at hd
    exact hzβ _ hd

/-- **Vizing's theorem.** -/
theorem vizing [Fintype V] [Fintype κ] (G : SimpleGraph V)
    (hd : ∀ x, G.degree x < Fintype.card κ) : ∃ c : V → V → Option κ, Full G c := by
  have hfin : {D : SimpleGraph V | D ≤ G ∧ ∃ c : V → V → Option κ, Full D c}.Finite :=
    Set.toFinite _
  obtain ⟨D, ⟨hDG, c, hc⟩, hmax⟩ := hfin.exists_maximal
    ⟨⊥, bot_le, fun _ _ => none, ⟨fun _ _ => rfl, by simp, by simp⟩, by simp⟩
  by_cases hGD : G ≤ D
  · have : D = G := le_antisymm hDG hGD
    exact ⟨c, this ▸ hc⟩
  exfalso
  have : ∃ u v, G.Adj u v ∧ ¬ D.Adj u v := by
    by_contra hcon; push Not at hcon
    exact hGD fun a b hab => hcon a b hab
  obtain ⟨u, v, huv, hnD⟩ := this
  let D' := D ⊔ SimpleGraph.edge u v
  have hD'G : D' ≤ G := by
    refine sup_le hDG ?_
    rw [SimpleGraph.edge_le_iff]
    exact Or.inr huv
  have hadj : ∀ x y, D'.Adj x y ↔ D.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
    intro x y
    have := huv.ne
    simp only [D', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · right; tauto
    · rintro (h | h)
      · exact Or.inl h
      · right
        refine ⟨by tauto, ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
  have hnone : c u v = none := by
    cases h : c u v with
    | none => rfl
    | some a => exact absurd (hc.1.adj _ _ _ h) hnD
  have hnear : Near D' u v c := by
    refine ⟨⟨hc.1.symm, fun x y a h => (hadj x y).2 (Or.inl (hc.1.adj _ _ _ h)), hc.1.proper⟩,
      (hadj u v).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hnone, ?_⟩
    intro x y hxy hn
    rcases (hadj x y).1 hxy with h | h
    · exact absurd hn (hc.2 x y h)
    · exact h
  have hmiss : ∀ x, ∃ a, Miss c x a := by
    intro x
    by_contra hcon
    unfold Miss at hcon
    push Not at hcon
    choose f hf using hcon
    have hinj : Function.Injective f := by
      intro a b hab
      have h1 := hf a; have h2 := hf b
      rw [hab, h2] at h1
      exact (Option.some.inj h1).symm
    have : Fintype.card κ ≤ G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn f ?_ hinj.injOn
      intro a _
      simpa using hDG (hc.1.adj _ _ _ (hf a))
    exact absurd (hd x) (by omega)
  obtain ⟨c', hc'⟩ := extend_near hnear hmiss
  have hle : D ≤ D' := le_sup_left
  have := hmax ⟨hD'G, c', hc'⟩ hle
  exact hnD (this ((hadj u v).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))))

end Vizing

section Main

open Classical

/-- Every graph has a colouring with `d ≥ 2` colours in which every vertex `v` sees at least
`min (deg v) (d - 1)` colours: split the vertices into pieces of degree at most `d - 1` and
apply Vizing's theorem. -/
lemma split_color {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (hd : 2 ≤ d) :
    ∃ f : V → V → Fin d, (∀ x y, f x y = f y x) ∧
      ∀ v, min (G.degree v) (d - 1) ≤
        (Finset.univ.filter fun k => ∃ w, G.Adj v w ∧ f v w = k).card := by
  have hS : ∀ v, ∃ S ⊆ G.neighborFinset v, S.card = min (G.degree v) (d - 1) := fun v =>
    Finset.exists_subset_card_eq (by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact min_le_left _ _)
  choose S hSs hSc using hS
  obtain ⟨pt, hpt⟩ : ∃ pt : V → V → V × Option V,
      ∀ v w, pt v w = (v, if w ∈ S v then none else some w) := ⟨_, fun _ _ => rfl⟩
  have hpt1 : ∀ v w, (pt v w).1 = v := fun v w => by rw [hpt]
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (V × Option V),
      ∀ a b, H.Adj a b ↔ G.Adj a.1 b.1 ∧ a = pt a.1 b.1 ∧ b = pt b.1 a.1 :=
    ⟨{ Adj := fun a b => G.Adj a.1 b.1 ∧ a = pt a.1 b.1 ∧ b = pt b.1 a.1
       symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
       loopless := ⟨fun a h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have hdeg : ∀ a, H.degree a < Fintype.card (Fin d) := by
    rintro ⟨v, o⟩
    rw [Fintype.card_fin, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hinj : Set.InjOn (fun b : V × Option V => b.1) (H.neighborFinset (v, o)) := by
      intro a ha b hb hab
      have ha' := (hH (v, o) a).1 (by simpa using ha)
      have hb' := (hH (v, o) b).1 (by simpa using hb)
      have hab' : a.1 = b.1 := hab
      rw [ha'.2.2, hb'.2.2, hab']
    cases o with
    | none =>
      have : (H.neighborFinset (v, none)).card ≤ (S v).card := by
        refine Finset.card_le_card_of_injOn _ ?_ hinj
        intro b hb
        have hb' := (hH (v, none) b).1 (by simpa using hb)
        have h1 := congrArg Prod.snd hb'.2.1
        by_contra hn
        have hn' : b.1 ∉ S v := hn
        simp [hpt, hn'] at h1
      have h2 := hSc v
      have h3 := min_le_right (G.degree v) (d - 1)
      omega
    | some w =>
      have : (H.neighborFinset (v, some w)).card ≤ ({w} : Finset V).card := by
        refine Finset.card_le_card_of_injOn _ ?_ hinj
        intro b hb
        have hb' := (hH (v, some w) b).1 (by simpa using hb)
        have h1 := congrArg Prod.snd hb'.2.1
        by_cases hn : b.1 ∈ S v
        · simp [hpt, hn] at h1
        · simp only [hpt, hn, ite_false, Option.some.injEq] at h1
          simp [h1]
      rw [Finset.card_singleton] at this
      omega
  obtain ⟨c, hc, hcf⟩ := vizing (κ := Fin d) H hdeg
  have : NeZero d := ⟨by omega⟩
  refine ⟨fun v w => (c (pt v w) (pt w v)).getD 0, fun x y => by simp only [hc.symm (pt x y)], ?_⟩
  intro v
  rw [← hSc v]
  refine Finset.card_le_card_of_injOn (fun w => (c (pt v w) (pt w v)).getD 0) ?_ ?_
  · intro w hw
    have : G.Adj v w := by simpa using hSs v hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨w, this, rfl⟩
  · intro w hw w' hw' he
    have key : ∀ w ∈ S v, c (v, none) (pt w v) = some ((c (pt v w) (pt w v)).getD 0) := by
      intro w hw
      have hadj : G.Adj v w := by simpa using hSs v hw
      have e : pt v w = (v, none) := by simp [hpt, hw]
      have h1 : c (pt v w) (pt w v) ≠ none := hcf _ _ ((hH _ _).2 (by
        simp only [hpt1]; simpa using hadj))
      rw [← e]
      cases h : c (pt v w) (pt w v) with
      | none => exact absurd h h1
      | some a => rfl
    have h1 := key w hw
    have h2 := key w' hw'
    simp only at he
    rw [he] at h1
    have h3 := congrArg Prod.fst (hc.proper _ _ _ _ h1 h2)
    rwa [hpt1, hpt1] at h3

/-- The edges of a graph with minimum degree `d ≥ 1` can be coloured with `d` colours such that the
two ends of every edge together see all colours. -/
lemma main_color {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ v, d ≤ G.degree v) :
    ∃ f : V → V → Fin d, (∀ x y, f x y = f y x) ∧
      ∀ u v, G.Adj u v → ∀ k, (∃ w, G.Adj u w ∧ f u w = k) ∨ (∃ w, G.Adj v w ∧ f v w = k) := by
  have : NeZero d := ⟨by omega⟩
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · obtain rfl : d = 1 := by omega
    exact ⟨fun _ _ => 0, fun _ _ => rfl, fun u v h k => Or.inl ⟨v, h, Subsingleton.elim _ _⟩⟩
  -- a maximal independent set
  obtain ⟨I, hI, hmax⟩ := (Set.toFinite {I : Set V | ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y}).exists_maximal
    ⟨∅, by simp⟩
  have hdom : ∀ v, v ∉ I → ∃ w ∈ I, G.Adj v w := by
    intro v hv
    by_contra hcon
    push Not at hcon
    have : insert v I ∈ {I : Set V | ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y} := by
      rintro x (rfl | hx) y (rfl | hy)
      · exact G.irrefl
      · exact hcon y hy
      · exact fun h => hcon x hx h.symm
      · exact hI x hx y hy
    exact hv (hmax this (Set.subset_insert v I) (Set.mem_insert v I))
  let G' : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ∉ I ∧ b ∉ I
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
  obtain ⟨f, hfs, hf⟩ := split_color G' d hd2
  -- the edges into `I` receive the missing colours
  have hh : ∀ v, v ∉ I → ∃ h : V → Fin d, ∀ k, (∃ w, G'.Adj v w ∧ f v w = k) ∨
      ∃ w ∈ I, G.Adj v w ∧ h w = k := by
    intro v hv
    let N := (G.neighborFinset v).filter fun w => w ∈ I
    let A := Finset.univ.filter fun k => ∃ w, G'.Adj v w ∧ f v w = k
    have hN1 : 1 ≤ N.card := by
      obtain ⟨w, hw, hvw⟩ := hdom v hv
      exact Finset.card_pos.2 ⟨w, by simp [N, hw, hvw]⟩
    have hsum : N.card + G'.degree v = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (fun w => w ∈ I)]
      congr 2
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp [G', hv]
    have hA := hf v
    have hAc : A.card + Aᶜ.card = d := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hle : Aᶜ.card ≤ N.card := by
      have := hdeg v
      have hA' : min (G'.degree v) (d - 1) ≤ A.card := by convert hA
      rcases min_le_iff.1 hA' with h | h <;> omega
    obtain ⟨T, hTN, hTc⟩ := Finset.exists_subset_card_eq hle
    let e : T ≃ (Aᶜ : Finset (Fin d)) := Finset.equivOfCardEq hTc
    refine ⟨fun w => if hw : w ∈ T then (e ⟨w, hw⟩).1 else 0, fun k => ?_⟩
    by_cases hk : k ∈ A
    · left; simpa [A] using hk
    · right
      have hk' : k ∈ Aᶜ := Finset.mem_compl.2 hk
      let w := e.symm ⟨k, hk'⟩
      have hw : w.1 ∈ N := hTN w.2
      simp only [N, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨w.1, hw.2, hw.1, by simp [w]⟩
  choose! h hh using hh
  let F : V → V → Fin d := fun x y =>
    if x ∈ I then (if y ∈ I then 0 else h y x) else (if y ∈ I then h x y else f x y)
  have hsee : ∀ v, v ∉ I → ∀ k, ∃ w, G.Adj v w ∧ F v w = k := by
    intro v hv k
    rcases hh v hv k with ⟨w, hw, hk⟩ | ⟨w, hw, hvw, hk⟩
    · exact ⟨w, hw.1, by simp [F, hv, hw.2.2, hk]⟩
    · exact ⟨w, hvw, by simp [F, hv, hw, hk]⟩
  refine ⟨F, fun x y => ?_, fun u v huv k => ?_⟩
  · by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp [F, hx, hy, hfs x y]
  · by_cases hu : u ∈ I
    · exact Or.inr (hsee v (fun hv => hI u hu v hv huv) k)
    · exact Or.inl (hsee u hu k)

end Main

theorem solution : Statement := by
  intro V _ _ G _
  classical
  rcases Nat.eq_zero_or_pos G.minDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨f, hfs, hf⟩ := main_color G G.minDegree hpos (fun v => by
    convert G.minDegree_le_degree v)
  -- `G` has an edge
  have hne : Nonempty V := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    simp at hpos
  obtain ⟨v0⟩ := hne
  obtain ⟨v1, h01⟩ : ∃ v1, G.Adj v0 v1 := by
    have := lt_of_lt_of_le hpos (G.minDegree_le_degree v0)
    exact (G.degree_pos_iff_exists_adj v0).1 this
  let col : G.edgeSet → Fin G.minDegree := fun e => Sym2.lift ⟨f, hfs⟩ e.1
  have hcol : ∀ x y (h : G.Adj x y), col ⟨s(x, y), h⟩ = f x y := fun _ _ _ => rfl
  let part : Fin G.minDegree → Finset G.edgeSet := fun k => Finset.univ.filter fun e => col e = k
  have hdom : ∀ k, IsDominating G.lineGraph (part k : Set G.edgeSet) := by
    rintro k ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : G.Adj x y := he
    have key : ∀ z w (hz : z ∈ s(x, y)) (hzw : G.Adj z w), f z w = k →
        (⟨s(x, y), he⟩ : G.edgeSet) ∈ (part k : Set G.edgeSet) ∨
          ∃ e' ∈ (part k : Set G.edgeSet), G.lineGraph.Adj ⟨s(x, y), he⟩ e' := by
      intro z w hz hzw hk
      have hm : (⟨s(z, w), hzw⟩ : G.edgeSet) ∈ (part k : Set G.edgeSet) := by
        simp only [part, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [hcol, hk]
      by_cases heq : (⟨s(x, y), he⟩ : G.edgeSet) = ⟨s(z, w), hzw⟩
      · left; rw [heq]; exact hm
      · right
        exact ⟨_, hm, SimpleGraph.lineGraph_adj_iff_exists.2 ⟨heq, z, hz, Sym2.mem_mk_left z w⟩⟩
    rcases hf x y hxy k with ⟨w, hw, hk⟩ | ⟨w, hw, hk⟩
    · exact key x w (Sym2.mem_mk_left x y) hw hk
    · exact key y w (Sym2.mem_mk_right x y) hw hk
  have hnon : ∀ k, (part k).Nonempty := by
    intro k
    rcases hdom k ⟨s(v0, v1), h01⟩ with h | ⟨e, he, _⟩
    · exact ⟨_, h⟩
    · exact ⟨e, he⟩
  have hinj : Function.Injective part := by
    intro k l hkl
    obtain ⟨e, he⟩ := hnon k
    have he' := he
    rw [hkl] at he'
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact he.symm.trans he'
  let P : Finpartition (Finset.univ : Finset G.edgeSet) :=
    { parts := Finset.univ.image part
      supIndep := by
        refine Set.PairwiseDisjoint.supIndep ?_
        intro a ha b hb hab
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
        obtain ⟨k, rfl⟩ := ha
        obtain ⟨l, rfl⟩ := hb
        change Disjoint (part k) (part l)
        rw [Finset.disjoint_left]
        intro e he he'
        simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
        exact hab (by rw [← he, ← he'])
      sup_parts := by
        ext e
        simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨part (col e), ⟨_, rfl⟩, by simp [part]⟩
      bot_notMem := by
        intro h
        obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h
        exact (hnon k).ne_empty hk }
  refine le_csSup ⟨Fintype.card G.edgeSet, ?_⟩ ⟨P, ?_, ?_⟩
  · rintro k ⟨Q, _, rfl⟩
    exact Q.card_parts_le_card.trans (by rw [Finset.card_univ])
  · intro X hX
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hX
    exact hdom k
  · change (Finset.univ.image part).card = _
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end Swarm
