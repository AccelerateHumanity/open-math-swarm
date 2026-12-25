import Mathlib

namespace Swarm

open Finset

/-- `S` is a dominating set of `G`: every vertex outside `S` has a neighbour in `S`. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u

/-- `S` is a global dominating set of `G`: it is a dominating set of both `G` and its
complement. -/
def IsGlobalDominatingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  IsDominatingSet G S ∧ IsDominatingSet Gᶜ S

/-- Two disjoint sets form a global coalition if neither is a global dominating set, but their
union is (Definition 1 of the paper). -/
def IsGlobalCoalition {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ¬ IsGlobalDominatingSet G A ∧ ¬ IsGlobalDominatingSet G B ∧
    IsGlobalDominatingSet G (A ∪ B)

/-- A gc-partition: a partition of the vertex set such that no class is a global dominating set
and every class forms a global coalition with some class (Definition 2 of the paper). -/
def IsGCPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ A ∈ P.parts, ¬ IsGlobalDominatingSet G (A : Set V) ∧
    ∃ B ∈ P.parts, IsGlobalCoalition G (A : Set V) (B : Set V)

/-- The global coalition number `GC(G)`: the maximum number of classes of a gc-partition. -/
noncomputable def GC {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ P : Finpartition (Finset.univ : Finset V), IsGCPartition G P ∧ P.parts.card = k}

/-- Conjecture 54 of "Global coalitions in graphs" (arXiv:2509.15386): for every complete
multipartite graph `G = K_{n_1,...,n_m}` with `n_1 ≥ ... ≥ n_m ≥ 1` and `m ≥ 2`,
`GC(G) = max { t + ∑_{i=1}^{t} (n_i - t + 1) : 1 ≤ t ≤ m, n_m ≥ t }`.
The parts are indexed from `0`, so `n_i` is `n ⟨i - 1, _⟩`, the smallest part is
`n ⟨m - 1, _⟩`, and `1 ≤ i ≤ t` reads `i.val < t`. The subtraction is never truncated, since
`t ≤ n_m ≤ n_i`. -/
def Statement : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (n : Fin m → ℕ), Antitone n → (∀ i, 1 ≤ n i) →
    IsGreatest
      {x : ℕ | ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ t ≤ n ⟨m - 1, by omega⟩ ∧
        x = t + ∑ i : Fin m with i.val < t, (n i - t + 1)}
      (GC (SimpleGraph.completeMultipartiteGraph (fun i : Fin m => Fin (n i))))

/-- A finite graph without isolated vertices has a spanning star forest: `f` sends every vertex
to the centre of its star, and every star has a leaf. -/
lemma exists_star {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop)
    (hs : ∀ a b, R a b → R b a) (hi : ∀ a ∈ S, ¬ R a a) (h : ∀ a ∈ S, ∃ b ∈ S, R a b) :
    ∃ f : α → α, (∀ a ∈ S, f a ∈ S ∧ f (f a) = f a ∧ (f a ≠ a → R a (f a))) ∧
      ∀ a ∈ S, f a = a → ∃ b ∈ S, b ≠ a ∧ f b = a := by
  classical
  let Good : Finset α → Prop := fun T => ∃ f : α → α,
    (∀ a ∈ T, f a ∈ T ∧ f (f a) = f a ∧ (f a ≠ a → R a (f a))) ∧
      ∀ a ∈ T, f a = a → ∃ b ∈ T, b ≠ a ∧ f b = a
  have hne : (S.powerset.filter Good).Nonempty :=
    ⟨∅, by simp [Good]; exact isEmpty_or_nonempty α⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTS, f, hf1, hf2⟩ := hT
  have key : ∀ T' : Finset α, T' ⊆ S → T ⊂ T' → ¬ Good T' := by
    intro T' h1 h2 h3
    have := hmax T' (by simp [h1, h3])
    have := Finset.card_lt_card h2
    omega
  by_cases hTS' : T = S
  · subst hTS'; exact ⟨f, hf1, hf2⟩
  exfalso
  obtain ⟨v, hvS, hvT⟩ : ∃ v ∈ S, v ∉ T := by
    by_contra hcon; push Not at hcon
    exact hTS' (Finset.Subset.antisymm hTS hcon)
  obtain ⟨w, hwS, hvw⟩ := h v hvS
  have hwv : w ≠ v := by rintro rfl; exact hi _ hvS hvw
  have hwv' := hs _ _ hvw
  by_cases hwT : w ∈ T
  · have hsub : insert v T ⊆ S := Finset.insert_subset hvS hTS
    refine key (insert v T) hsub (Finset.ssubset_insert hvT) ?_
    by_cases hw : f w = w
    · refine ⟨fun x => if x = v then w else f x, ?_, ?_⟩
      · intro a ha
        have := hf1 a
        clear key hmax hne h hTS hTS'
        grind
      · intro a ha hfa
        have := hf2 a
        clear key hmax hne h hTS hTS'
        grind
    · obtain ⟨hd1, hd2, hd3⟩ := hf1 w hwT
      have hd3 := hs _ _ (hd3 hw)
      by_cases hb : ∃ b ∈ T, b ≠ f w ∧ b ≠ w ∧ f b = f w
      · refine ⟨fun x => if x = v then w else if x = w then w else f x, ?_, ?_⟩
        · intro a ha
          have := hf1 a
          clear key hmax hne h hTS hTS'
          grind
        · intro a ha hfa
          have := hf2 a
          clear key hmax hne h hTS hTS'
          grind
      · push Not at hb
        refine ⟨fun x => if x = v then w else if x = w then w else if x = f w then w else f x,
          ?_, ?_⟩
        · intro a ha
          have := hf1 a
          have := hb a
          clear key hmax hne h hTS hTS'
          grind
        · intro a ha hfa
          have := hf2 a
          clear key hmax hne h hTS hTS'
          grind
  · refine key (insert v (insert w T))
      (Finset.insert_subset hvS (Finset.insert_subset hwS hTS)) ?_ ?_
    · exact (Finset.ssubset_insert hwT).trans_subset (Finset.subset_insert _ _)
    · refine ⟨fun x => if x = v then w else if x = w then w else f x, ?_, ?_⟩
      · intro a ha
        have := hf1 a
        clear key hmax hne h hTS hTS'
        grind
      · intro a ha hfa
        have := hf2 a
        clear key hmax hne h hTS hTS'
        grind

/-- A set of vertices of a complete multipartite graph with at least two (nonempty) parts is
globally dominating iff it meets every part. -/
lemma gds_iff {m : ℕ} (hm : 2 ≤ m) (n : Fin m → ℕ) (h1 : ∀ i, 1 ≤ n i)
    (S : Set (Σ i : Fin m, Fin (n i))) :
    IsGlobalDominatingSet (SimpleGraph.completeMultipartiteGraph (fun i : Fin m => Fin (n i))) S
      ↔ ∀ i, ∃ a, (⟨i, a⟩ : Σ i : Fin m, Fin (n i)) ∈ S := by
  constructor
  · rintro ⟨-, h⟩ i
    by_cases hv : (⟨i, ⟨0, h1 i⟩⟩ : Σ i : Fin m, Fin (n i)) ∈ S
    · exact ⟨_, hv⟩
    · obtain ⟨⟨j, a⟩, hu, hadj⟩ := h _ hv
      have : i = j := by
        have := hadj
        simp [SimpleGraph.compl_adj] at this
        exact this.2
      subst this
      exact ⟨a, hu⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨i, a⟩ -
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨b, hb⟩ := h j
      exact ⟨_, hb, by simpa using hj.symm⟩
    · rintro ⟨i, a⟩ hv
      obtain ⟨b, hb⟩ := h i
      refine ⟨_, hb, ?_⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => hv (h ▸ hb), by simp⟩

/-- Extension of the part sizes by zero. -/
def ext {m : ℕ} (n : Fin m → ℕ) (k : ℕ) : ℕ := if h : k < m then n ⟨k, h⟩ else 0

lemma sum_filter_lt {m : ℕ} (g : Fin m → ℕ) {t : ℕ} (ht : t ≤ m) :
    ∑ i : Fin m with i.val < t, g i = ∑ k ∈ range t, ext g k := by
  refine Finset.sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact Fin.ext h
  · intro k hk
    have : k < t := by simpa using hk
    exact ⟨⟨k, by omega⟩, by simpa using this, rfl⟩
  · intro i _; simp [ext]

/-- The value of the formula at `t`, without subtraction. -/
lemma val_eq {m : ℕ} (n : Fin m → ℕ) {t : ℕ} (ht : t ≤ m) (h : ∀ i, t ≤ n i) :
    (t + ∑ i : Fin m with i.val < t, (n i - t + 1)) + t * t
      = 2 * t + ∑ k ∈ range t, ext n k := by
  rw [sum_filter_lt _ ht]
  have : ∑ k ∈ range t, ext (fun i => n i - t + 1) k + ∑ _k ∈ range t, t
      = ∑ k ∈ range t, ext n k + ∑ _k ∈ range t, 1 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k < m := by have := Finset.mem_range.1 hk; omega
    have := h ⟨k, hk⟩
    simp only [ext, hk, dite_eq_left]
    omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  omega

lemma sum_le_top {m : ℕ} (n : Fin m → ℕ) (hn : Antitone n) (J : Finset (Fin m)) :
    ∑ j ∈ J, n j ≤ ∑ k ∈ range J.card, ext n k := by
  have hJ : J.card ≤ m := by simpa using Finset.card_le_univ J
  have e : ∑ j ∈ J, n j = ∑ k : Fin J.card, n (J.orderEmbOfFin rfl k) := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ J rfl]
    rw [Finset.sum_map]; rfl
  rw [e, Finset.sum_range]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : (k : ℕ) < m := by omega
  simp only [ext, hk, dite_eq_left]
  apply hn
  have key : ∀ (r : ℕ) (hr : r < J.card), r ≤ (J.orderEmbOfFin rfl ⟨r, hr⟩ : ℕ) := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 : J.orderEmbOfFin rfl ⟨r, by omega⟩ < J.orderEmbOfFin rfl ⟨r + 1, hr⟩ :=
        (J.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
      have h2 := Fin.lt_def.1 h2
      omega
  exact key k k.2

/-- The upper bound. -/
lemma upper {m : ℕ} (hm : 2 ≤ m) (n : Fin m → ℕ) (hn : Antitone n)
    (S : Finset (Finset (Σ i : Fin m, Fin (n i)))) (hS : S.Nonempty)
    (hdis : ∀ A ∈ S, ∀ B ∈ S, ∀ x, x ∈ A → x ∈ B → A = B)
    (h1 : ∀ A ∈ S, ¬ ∀ i, ∃ a, (⟨i, a⟩ : Σ i : Fin m, Fin (n i)) ∈ A)
    (h2 : ∀ A ∈ S, ∃ B ∈ S, ∀ i, ∃ a, (⟨i, a⟩ : Σ i : Fin m, Fin (n i)) ∈ A ∪ B) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ (∀ i, t ≤ n i) ∧
      S.card ≤ t + ∑ i : Fin m with i.val < t, (n i - t + 1) := by
  classical
  obtain ⟨f, hf1, hf2⟩ := exists_star S
    (fun A B => ∀ i, ∃ a, (⟨i, a⟩ : Σ i : Fin m, Fin (n i)) ∈ A ∪ B)
    (fun A B h i => by rw [Finset.union_comm]; exact h i)
    (fun A hA h => h1 A hA (by simpa using h)) h2
  have hp : ∀ A, ∃ j : Fin m, A ∈ S → ∀ a, (⟨j, a⟩ : Σ i : Fin m, Fin (n i)) ∉ A := by
    intro A
    by_cases hA : A ∈ S
    · have := h1 A hA
      push Not at this
      obtain ⟨j, hj⟩ := this
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hA⟩
  choose p hp using hp
  set C := S.filter (fun A => f A = A) with hC
  set L := S.filter (fun A => ¬ f A = A) with hL
  have hcard : C.card + L.card = S.card := Finset.card_filter_add_card_filter_not _
  -- every star meets every part
  have hstar : ∀ c ∈ C, ∀ i, ∃ a : Fin (n i), ∃ B ∈ S, f B = c ∧
      (⟨i, a⟩ : Σ i : Fin m, Fin (n i)) ∈ B := by
    intro c hc i
    obtain ⟨hcS, hcc⟩ := Finset.mem_filter.1 hc
    obtain ⟨b, hbS, hbc, hfb⟩ := hf2 c hcS hcc
    obtain ⟨a, ha⟩ := (hf1 b hbS).2.2 (by rw [hfb]; exact hbc.symm) i
    rcases Finset.mem_union.1 ha with ha | ha
    · exact ⟨a, b, hbS, hfb, ha⟩
    · exact ⟨a, c, hcS, hcc, by rwa [hfb] at ha⟩
  -- a leaf meets the part missed by its centre
  have hleaf : ∀ b ∈ L, ∃ a : Fin (n (p (f b))),
      (⟨p (f b), a⟩ : Σ i : Fin m, Fin (n i)) ∈ b := by
    intro b hb
    obtain ⟨hbS, hfb⟩ := Finset.mem_filter.1 hb
    obtain ⟨a, ha⟩ := (hf1 b hbS).2.2 hfb (p (f b))
    rcases Finset.mem_union.1 ha with ha | ha
    · exact ⟨a, ha⟩
    · exact absurd ha (hp _ (hf1 b hbS).1 a)
  have htn : ∀ i, C.card ≤ n i := by
    intro i
    have : ∀ c, ∃ a : ℕ, c ∈ C → ∃ h : a < n i, ∃ B ∈ S, f B = c ∧
        (⟨i, ⟨a, h⟩⟩ : Σ i : Fin m, Fin (n i)) ∈ B := by
      intro c
      by_cases hc : c ∈ C
      · obtain ⟨a, B, h⟩ := hstar c hc i
        exact ⟨a, fun _ => ⟨a.2, B, h⟩⟩
      · exact ⟨0, fun h => absurd h hc⟩
    choose g hg using this
    have := Finset.card_le_card_of_injOn (s := C) (t := range (n i)) g
      (fun c hc => by obtain ⟨h, -⟩ := hg c hc; simpa using h)
      (by
        intro c hc d hd hcd
        obtain ⟨h, B, hB, hBc, hB'⟩ := hg c hc
        obtain ⟨h', D, hD, hDd, hD'⟩ := hg d hd
        have hcd : g c = g d := hcd
        have e : (⟨g d, h'⟩ : Fin (n i)) = ⟨g c, h⟩ := Fin.ext hcd.symm
        rw [e] at hD'
        have := hdis B hB D hD _ hB' hD'
        rw [← hBc, ← hDd, this])
    simpa using this
  set J := C.image p with hJ
  have hpart : ∀ j ∈ J, (L.filter (fun b => p (f b) = j)).card + C.card
      ≤ n j + (C.filter (fun c => p c = j)).card := by
    intro j _
    have hsplit : (C.filter (fun c => p c = j)).card + (C.filter (fun c => ¬ p c = j)).card
        = C.card := Finset.card_filter_add_card_filter_not _
    have hdisj : Disjoint (L.filter (fun b => p (f b) = j)) (C.filter (fun c => ¬ p c = j)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [hC, hL, Finset.mem_filter] at hx hx'
      exact hx.1.2 hx'.1.2
    have hu := Finset.card_union_of_disjoint hdisj
    have : ∀ x, ∃ a : ℕ, x ∈ L.filter (fun b => p (f b) = j) ∪ C.filter (fun c => ¬ p c = j) →
        ∃ h : a < n j, ∃ B ∈ S, (⟨j, ⟨a, h⟩⟩ : Σ i : Fin m, Fin (n i)) ∈ B ∧
          ((x = B ∧ p (f x) = j) ∨ (f B = x ∧ ¬ p x = j)) := by
      intro x
      by_cases hx : x ∈ L.filter (fun b => p (f b) = j)
      · obtain ⟨hxL, hxj⟩ := Finset.mem_filter.1 hx
        obtain ⟨a, ha⟩ := hleaf x hxL
        subst hxj
        exact ⟨a, fun _ => ⟨a.2, x, (Finset.mem_filter.1 hxL).1, ha, Or.inl ⟨rfl, rfl⟩⟩⟩
      · by_cases hx' : x ∈ C.filter (fun c => ¬ p c = j)
        · obtain ⟨hxC, hxj⟩ := Finset.mem_filter.1 hx'
          obtain ⟨a, B, hB, hBx, ha⟩ := hstar x hxC j
          exact ⟨a, fun _ => ⟨a.2, B, hB, ha, Or.inr ⟨hBx, hxj⟩⟩⟩
        · exact ⟨0, fun h => by rcases Finset.mem_union.1 h with h | h <;> contradiction⟩
    choose g hg using this
    have := Finset.card_le_card_of_injOn (t := range (n j)) g
      (fun c hc => by obtain ⟨h, -⟩ := hg c hc; simpa using h)
      (by
        intro c hc d hd hcd
        obtain ⟨h, B, hB, hB', hBc⟩ := hg c hc
        obtain ⟨h', D, hD, hD', hDd⟩ := hg d hd
        have hcd : g c = g d := hcd
        have e : (⟨g d, h'⟩ : Fin (n j)) = ⟨g c, h⟩ := Fin.ext hcd.symm
        rw [e] at hD'
        have hBD := hdis B hB D hD _ hB' hD'
        subst hBD
        rcases hBc with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> rcases hDd with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
        · rfl
        · exact absurd h3 h4
        · exact absurd h4 h3
        · rfl)
    rw [hu, Finset.card_range] at this
    omega
  have hsumL : L.card = ∑ j ∈ J, (L.filter (fun b => p (f b) = j)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun b => p (f b)) ?_
    intro b hb
    obtain ⟨hbS, -⟩ := Finset.mem_filter.1 hb
    have := hf1 b hbS
    exact Finset.mem_image_of_mem p (Finset.mem_filter.2 ⟨this.1, this.2.1⟩)
  have hsumC : C.card = ∑ j ∈ J, (C.filter (fun c => p c = j)).card :=
    Finset.card_eq_sum_card_fiberwise (f := p) fun c hc => Finset.mem_image_of_mem p hc
  have hsum := Finset.sum_le_sum hpart
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsumL, ← hsumC, Finset.sum_const,
    smul_eq_mul] at hsum
  have htop := sum_le_top n hn J
  have hqt : J.card ≤ C.card := Finset.card_image_le
  have hqm : J.card ≤ m := by simpa using Finset.card_le_univ J
  have hCne : 1 ≤ J.card := by
    obtain ⟨A, hA⟩ := hS
    refine Finset.card_pos.2 ⟨p (f A), Finset.mem_image_of_mem p (Finset.mem_filter.2 ?_)⟩
    exact ⟨(hf1 A hA).1, (hf1 A hA).2.1⟩
  generalize J.card = q at *
  generalize C.card = t at *
  rcases Nat.lt_or_ge q 2 with hq | hq
  · have hq1 : q = 1 := by omega
    subst hq1
    rcases Nat.lt_or_ge t 2 with ht | ht
    · have ht1 : t = 1 := by omega
      subst ht1
      have := val_eq n (t := 1) (by omega) htn
      exact ⟨1, le_rfl, by omega, htn, by omega⟩
    · have h2n : ∀ i, 2 ≤ n i := fun i => ht.trans (htn i)
      have := val_eq n (t := 2) hm h2n
      rw [Finset.sum_range_succ] at this
      have h3 : t ≤ ext n 1 := by
        have h : 1 < m := by omega
        simp only [ext, h, dite_eq_left]
        exact htn _
      exact ⟨2, by omega, hm, h2n, by omega⟩
  · have := val_eq n hqm (fun i => hqt.trans (htn i))
    refine ⟨q, hCne, hqm, fun i => hqt.trans (htn i), ?_⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hq
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hqt
    nlinarith [Nat.zero_le (a * b)]

/-- The labelling behind the lower bound: the vertices `(i, a)` with `i < t` and `a = i` or
`a ≥ t` are singletons, the others are distributed over `t` classes `H_0, ..., H_{t-1}`, where
`H_k` misses part `k`. -/
def lab {m : ℕ} (n : Fin m → ℕ) (t : ℕ) (ht : 1 ≤ t) (v : Σ i : Fin m, Fin (n i)) :
    Fin t ⊕ (Σ i : Fin m, Fin (n i)) :=
  if (v.1 : ℕ) < t ∧ ((v.2 : ℕ) = v.1 ∨ t ≤ (v.2 : ℕ)) then Sum.inr v
  else if h : (v.2 : ℕ) < t then Sum.inl ⟨v.2, h⟩ else Sum.inl ⟨0, ht⟩

/-- The lower bound (Proposition 6 of the paper). -/
lemma lower {m : ℕ} (hm : 2 ≤ m) (n : Fin m → ℕ) (h1 : ∀ i, 1 ≤ n i) {t : ℕ} (ht : 1 ≤ t)
    (htm : t ≤ m) (htn : ∀ i, t ≤ n i) :
    ∃ P : Finpartition (Finset.univ : Finset (Σ i : Fin m, Fin (n i))),
      IsGCPartition (SimpleGraph.completeMultipartiteGraph (fun i : Fin m => Fin (n i))) P ∧
      t + ∑ i : Fin m with i.val < t, (n i - t + 1) ≤ P.parts.card := by
  classical
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  let g := lab n t ht
  let F : (Fin t ⊕ (Σ i : Fin m, Fin (n i))) → Finset (Σ i : Fin m, Fin (n i)) :=
    fun x => Finset.univ.filter (fun v => g v = x)
  let P : Finpartition (Finset.univ : Finset (Σ i : Fin m, Fin (n i))) :=
    Finpartition.ofSetoid (Setoid.ker g)
  have hP : ∀ A, A ∈ P.parts ↔ ∃ v, A = F (g v) := by
    intro A
    simp only [P, F, Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, by ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, by ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm⟩
  -- values of the labelling
  have hinr : ∀ v w, g v = Sum.inr w → v = w ∧ (v.1 : ℕ) < t := by
    intro v w h
    simp only [g, lab] at h
    split_ifs at h with h3 h4
    exact ⟨Sum.inr.inj h, h3.1⟩
  have hinr' : ∀ v : (Σ i : Fin m, Fin (n i)), (v.1 : ℕ) < t →
      ((v.2 : ℕ) = v.1 ∨ t ≤ (v.2 : ℕ)) → g v = Sum.inr v := by
    intro v h h'
    simp only [g, lab]
    rw [ite_eq_left ⟨h, h'⟩]
  have hinl : ∀ (k : Fin t) (i : Fin m), (i : ℕ) ≠ k →
      g ⟨i, ⟨k, k.2.trans_le (htn i)⟩⟩ = Sum.inl k := by
    intro k i hik
    simp only [g, lab]
    rw [ite_eq_right, dite_eq_left k.2]
    rintro ⟨h3, h4 | h4⟩
    · exact hik h4.symm
    · exact absurd k.2 (not_lt.2 h4)
  have hmiss : ∀ (k : Fin t) (v : Σ i : Fin m, Fin (n i)), g v = Sum.inl k → (v.1 : ℕ) ≠ k := by
    intro k v h hv
    have hk := k.2
    simp only [g, lab] at h
    split_ifs at h with h3 h4
    · have := congrArg Fin.val (Sum.inl.inj h)
      simp only at this
      exact h3 ⟨by omega, Or.inl (by omega)⟩
    · exact h3 ⟨by omega, Or.inr (by omega)⟩
  -- no fibre meets all parts
  have hnot : ∀ x, ¬ IsGlobalDominatingSet
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin m => Fin (n i))) (F x : Set _) := by
    intro x
    rw [gds_iff hm n h1]
    intro hall
    rcases x with k | w
    · obtain ⟨a, ha⟩ := hall ⟨k, k.2.trans_le htm⟩
      have ha : g ⟨_, a⟩ = Sum.inl k := by simpa [F] using ha
      exact hmiss k _ ha rfl
    · obtain ⟨j, hj⟩ := exists_ne w.1
      obtain ⟨a, ha⟩ := hall j
      have ha : g ⟨_, a⟩ = Sum.inr w := by simpa [F] using ha
      have := (hinr _ _ ha).1
      exact hj (congrArg Sigma.fst this)
  -- a singleton in part `k` and `H_k` together meet all parts
  have hunion : ∀ (k : Fin t) (w : Σ i : Fin m, Fin (n i)), (w.1 : ℕ) = k → g w = Sum.inr w →
      ∀ i, ∃ a, (⟨i, a⟩ : Σ i : Fin m, Fin (n i)) ∈
        ((F (Sum.inl k) : Set (Σ i : Fin m, Fin (n i))) ∪ F (Sum.inr w)) := by
    intro k w hw hgw i
    by_cases hi : (i : ℕ) = k
    · have : i = w.1 := Fin.ext (by omega)
      subst this
      exact ⟨w.2, Or.inr (by simpa [F] using hgw)⟩
    · exact ⟨_, Or.inl (by simpa [F] using hinl k i hi)⟩
  have hdisj : ∀ x y, x ≠ y → Disjoint (F x : Set (Σ i : Fin m, Fin (n i))) (F y) := by
    intro x y hxy
    rw [Set.disjoint_left]
    intro v hv hv'
    have hv : g v = x := by simpa [F] using hv
    have hv' : g v = y := by simpa [F] using hv'
    exact hxy (hv.symm.trans hv')
  -- the fibres in question are nonempty
  have hmemP : ∀ x, (∃ v, g v = x) → F x ∈ P.parts := by
    rintro x ⟨v, rfl⟩
    exact (hP _).2 ⟨v, rfl⟩
  have hexl : ∀ k : Fin t, ∃ v, g v = Sum.inl k := by
    intro k
    obtain ⟨i, hi⟩ := exists_ne (⟨k, k.2.trans_le htm⟩ : Fin m)
    exact ⟨_, hinl k i (fun h => hi (Fin.ext h))⟩
  refine ⟨P, ?_, ?_⟩
  · intro A hA
    obtain ⟨v, rfl⟩ := (hP A).1 hA
    refine ⟨hnot _, ?_⟩
    rcases hgv : g v with k | w
    · let u : Σ i : Fin m, Fin (n i) :=
        ⟨⟨k, k.2.trans_le htm⟩, ⟨k, k.2.trans_le (htn _)⟩⟩
      have hu : g u = Sum.inr u := hinr' u k.2 (Or.inl rfl)
      refine ⟨F (Sum.inr u), hmemP _ ⟨u, hu⟩, hdisj _ _ (by simp), hnot _, hnot _, ?_⟩
      rw [gds_iff hm n h1]
      exact hunion k u rfl hu
    · obtain ⟨rfl, hvt⟩ := hinr _ _ hgv
      refine ⟨F (Sum.inl ⟨v.1, hvt⟩), hmemP _ (hexl _), hdisj _ _ (by simp), hnot _, hnot _, ?_⟩
      rw [gds_iff hm n h1, Set.union_comm]
      exact hunion ⟨v.1, hvt⟩ v rfl hgv
  · let Q : Finset (Σ i : Fin m, Fin (n i)) :=
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < t)).sigma
        (fun i => Finset.univ.filter (fun a : Fin (n i) => (a : ℕ) = i ∨ t ≤ (a : ℕ)))
    have hQ : ∀ v ∈ Q, g v = Sum.inr v := by
      intro v hv
      simp only [Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hinr' v hv.1 hv.2
    have hQc : ∑ i : Fin m with i.val < t, (n i - t + 1) ≤ Q.card := by
      rw [Finset.card_sigma]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi : (i : ℕ) < t := by simpa using hi
      have hti := htn i
      have : (insert (i : ℕ) (Finset.Ico t (n i))).card = n i - t + 1 := by
        rw [Finset.card_insert_of_notMem (by simp; omega), Nat.card_Ico]
      rw [← this]
      refine Finset.card_le_card_of_surjOn (fun a : Fin (n i) => (a : ℕ)) ?_
      intro x hx
      have hx : x = i ∨ (t ≤ x ∧ x < n i) := by simpa using hx
      refine ⟨⟨x, by omega⟩, ?_, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      omega
    have hinj := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin t)).disjSum Q)
      (t := P.parts) F
      (by
        intro x hx
        rcases x with k | w
        · exact hmemP _ (hexl k)
        · exact hmemP _ ⟨w, hQ w (by simpa using hx)⟩)
      (by
        have hne : ∀ x ∈ (Finset.univ : Finset (Fin t)).disjSum Q, ∃ v, g v = x := by
          intro x hx
          rcases x with k | w
          · exact hexl k
          · exact ⟨w, hQ w (by simpa using hx)⟩
        intro x hx y hy hxy
        obtain ⟨v, hv⟩ := hne x hx
        have h3 : v ∈ F x := by simpa [F] using hv
        have hxy : F x = F y := hxy
        rw [hxy] at h3
        have h3 : g v = y := by simpa [F] using h3
        exact hv.symm.trans h3)
    rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at hinj
    omega

theorem solution : Statement := by
  classical
  intro m hm n hn h1
  set G := SimpleGraph.completeMultipartiteGraph (fun i : Fin m => Fin (n i)) with hG
  have hlast : ∀ i, n ⟨m - 1, by omega⟩ ≤ n i := fun i =>
    hn (Fin.le_def.2 (by have := i.2; simp only; omega))
  set K := {k | ∃ P : Finpartition (Finset.univ : Finset (Σ i : Fin m, Fin (n i))),
    IsGCPartition G P ∧ P.parts.card = k} with hK
  have hbdd : BddAbove K := by
    refine ⟨Fintype.card (Finset (Σ i : Fin m, Fin (n i))), ?_⟩
    rintro k ⟨P, -, rfl⟩
    exact Finset.card_le_univ _
  have hlow : ∀ t, 1 ≤ t → t ≤ m → (∀ i, t ≤ n i) →
      t + ∑ i : Fin m with i.val < t, (n i - t + 1) ≤ GC G := by
    intro t ht htm htn
    obtain ⟨P, hP, hc⟩ := lower hm n h1 ht htm htn
    exact hc.trans (le_csSup hbdd ⟨P, hP, rfl⟩)
  have hKne : K.Nonempty := by
    obtain ⟨P, hP, -⟩ := lower hm n h1 le_rfl (by omega) h1
    exact ⟨_, P, hP, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, hc⟩ := Nat.sSup_mem hKne hbdd
    have hc : P.parts.card = GC G := hc
    have hne : P.parts.Nonempty := by
      have hv : (⟨⟨0, by omega⟩, ⟨0, h1 _⟩⟩ : Σ i : Fin m, Fin (n i)) ∈
        (Finset.univ : Finset (Σ i : Fin m, Fin (n i))) := Finset.mem_univ _
      obtain ⟨A, hA, -⟩ := P.exists_mem hv
      exact ⟨A, hA⟩
    obtain ⟨t, ht, htm, htn, hle⟩ := upper hm n hn P.parts hne
      (fun A hA B hB x hx hx' => P.eq_of_mem_parts hA hB hx hx')
      (fun A hA h => (hP A hA).1 ((gds_iff hm n h1 _).2 (by simpa using h)))
      (fun A hA => by
        obtain ⟨-, B, hB, -, -, -, h⟩ := hP A hA
        exact ⟨B, hB, by simpa using (gds_iff hm n h1 _).1 h⟩)
    refine ⟨t, ht, htm, htn _, le_antisymm ?_ (hlow t ht htm htn)⟩
    rw [← hc]
    exact hle
  · rintro x ⟨t, ht, htm, htl, rfl⟩
    exact hlow t ht htm fun i => htl.trans (hlast i)

end Swarm
