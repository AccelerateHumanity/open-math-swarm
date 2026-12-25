import Mathlib

namespace Swarm

open Finset

/-- `G` is CPET: it has a connected partition of every type, that is, for every integer partition `p` of the
number of vertices there is a partition of the vertex set into blocks, each inducing a connected subgraph,
whose multiset of block sizes is `p`. -/
def IsCPET {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ p : (Fintype.card V).Partition, ∃ P : Finpartition (Finset.univ : Finset V),
    (∀ B ∈ P.parts, (G.induce (B : Set V)).Connected) ∧ P.parts.val.map Finset.card = p.parts

/-- Problem 4.8 of E. Y. H. Li, "A quantitative way to e-positivity of trees" (arXiv:2503.09484), read as
a positive statement: every CPET tree with maximum degree 4 has an odd number of vertices. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → IsCPET T → T.maxDegree = 4 → Odd (Fintype.card V)

/-- First question of Problem 4.6 of the same paper, read as a positive statement: every CPET tree with
maximum degree 4 has a vertex of degree 4 adjacent to at least two leaves. -/
def Problem46First : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → IsCPET T → T.maxDegree = 4 →
      ∃ v, T.degree v = 4 ∧ 2 ≤ ((T.neighborFinset v).filter (fun w => T.degree w = 1)).card

section general
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- `S` has a partition into connected blocks with multiset of sizes `m`. -/
def CP (S : Finset V) (m : Multiset ℕ) : Prop :=
  ∃ P : Finpartition S, (∀ B ∈ P.parts, (G.induce (B : Set V)).Connected) ∧
    P.parts.val.map Finset.card = m

omit [Fintype V] in
lemma cp_empty : CP G ∅ 0 :=
  ⟨Finpartition.empty _, by simp, by simp⟩

omit [Fintype V] in
lemma cp_add {S B : Finset V} {m : Multiset ℕ} (h : CP G S m) (hB : B.Nonempty)
    (hc : (G.induce (B : Set V)).Connected) (hd : Disjoint S B) :
    CP G (S ∪ B) (B.card ::ₘ m) := by
  obtain ⟨P, h1, h2⟩ := h
  have hne : B ≠ ⊥ := hB.ne_empty
  have hnot : B ∉ P.parts := fun hm => by
    have := P.le hm
    exact hne (Finset.disjoint_self_iff_empty _ |>.1 (hd.mono_left this))
  refine ⟨P.extend hne hd rfl, ?_, ?_⟩
  · intro C hC
    rw [Finpartition.extend_parts, Finset.mem_insert] at hC
    rcases hC with rfl | hC
    · exact hc
    · exact h1 C hC
  · rw [Finpartition.extend_parts, Finset.insert_val_of_notMem hnot, Multiset.map_cons, h2]

omit [Fintype V] in
lemma cp_card {S : Finset V} {m : Multiset ℕ} (h : CP G S m) : S.card = m.sum := by
  obtain ⟨P, _, h2⟩ := h
  rw [← h2, ← P.sum_card_parts]; rfl

omit [Fintype V] [DecidableEq V] in
lemma conn_of_desc (S : Finset V) (r : V) (hr : r ∈ S) (d : V → ℕ)
    (h : ∀ v ∈ S, v ≠ r → ∃ w ∈ S, G.Adj v w ∧ d w < d v) :
    (G.induce (S : Set V)).Connected := by
  have key : ∀ n, ∀ v (hv : v ∈ S), d v = n →
      (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hn
      by_cases hvr : v = r
      · subst hvr; exact SimpleGraph.Reachable.refl _
      · obtain ⟨w, hw, ha, hl⟩ := h v hv hvr
        have h1 := ih (d w) (hn ▸ hl) w hw rfl
        have h2 : (G.induce (S : Set V)).Adj ⟨v, hv⟩ ⟨w, hw⟩ := ha
        exact h2.reachable.trans h1
  have : Nonempty (S : Set V) := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  exact (key _ u hu rfl).trans (key _ v hv rfl).symm

/-- cutting a path (given by positions `g`) into consecutive pieces with prescribed sizes -/
lemma cp_path (g : V → ℕ) (L : ℕ) (huniq : ∀ i < L, (univ.filter (fun v => g v = i)).card = 1)
    (hadj : ∀ v w, g v + 1 = g w → g w < L → G.Adj w v) :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → ∀ (x : ℕ) (S : Finset V) (m : Multiset ℕ), x + l.sum ≤ L →
      CP G S m → (∀ v ∈ S, ¬ (x ≤ g v ∧ g v < x + l.sum)) →
      CP G (S ∪ univ.filter (fun v => x ≤ g v ∧ g v < x + l.sum)) (m + (l : Multiset ℕ)) := by
  intro l
  induction l with
  | nil =>
    intro _ x S m _ h _
    have : (univ.filter (fun v => x ≤ g v ∧ g v < x + ([] : List ℕ).sum)) = ∅ := by
      ext v; simp
    rw [this]; simpa using h
  | cons k t ih =>
    intro hpos x S m hL h hS
    have hk : 0 < k := hpos k (by simp)
    simp only [List.sum_cons] at hL hS ⊢
    set B := univ.filter (fun v => x ≤ g v ∧ g v < x + k) with hBdef
    have hcard : B.card = k := by
      have h1 : ∀ v ∈ B, g v ∈ Finset.Ico x (x + k) := by
        intro v hv; simpa [hBdef] using hv
      rw [Finset.card_eq_sum_card_fiberwise h1]
      have h2 : ∀ i ∈ Finset.Ico x (x + k), (B.filter (fun v => g v = i)).card = 1 := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [← huniq i (by omega)]
        congr 1
        ext v
        simp only [hBdef, mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by omega, h⟩
      rw [Finset.sum_congr rfl h2]; simp
    have hex : ∀ i < L, ∃ v, g v = i := by
      intro i hi
      have := huniq i hi
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 this
      have : v ∈ univ.filter (fun v => g v = i) := by rw [hv]; simp
      exact ⟨v, by simpa using this⟩
    have hBn : B.Nonempty := by rw [← Finset.card_pos, hcard]; exact hk
    obtain ⟨r, hr⟩ := hex x (by omega)
    have hinj : ∀ v, g v = x → v = r := by
      intro v hv
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (huniq x (by omega))
      have h1 : v ∈ univ.filter (fun v => g v = x) := by simp [hv]
      have h2 : r ∈ univ.filter (fun v => g v = x) := by simp [hr]
      rw [hu, mem_singleton] at h1 h2
      rw [h1, h2]
    have hcon : (G.induce (B : Set V)).Connected := by
      refine conn_of_desc G B r (by simp [hBdef, hr, hk]) g ?_
      intro v hv hvr
      simp only [hBdef, mem_filter, mem_univ, true_and] at hv
      have hne : g v ≠ x := fun h => hvr (hinj v h)
      obtain ⟨w, hw⟩ := hex (g v - 1) (by omega)
      exact ⟨w, by simp only [hBdef, mem_filter, mem_univ, true_and]; omega,
        hadj w v (by omega) (by omega), by omega⟩
    have hdis : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro v hv hvB
      simp only [hBdef, mem_filter, mem_univ, true_and] at hvB
      exact hS v hv ⟨hvB.1, by omega⟩
    have h3 := cp_add G h hBn hcon hdis
    rw [hcard] at h3
    have h4 := ih (fun y hy => hpos y (by simp [hy])) (x + k) (S ∪ B) (k ::ₘ m) (by omega) h3 (by
      intro v hv
      rw [mem_union] at hv
      rcases hv with hv | hv
      · have := hS v hv; omega
      · simp only [hBdef, mem_filter, mem_univ, true_and] at hv; omega)
    have h5 : S ∪ B ∪ univ.filter (fun v => x + k ≤ g v ∧ g v < x + k + t.sum) =
        S ∪ univ.filter (fun v => x ≤ g v ∧ g v < x + (k + t.sum)) := by
      ext v
      simp only [hBdef, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · right; omega
        · right; omega
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · by_cases h' : g v < x + k
          · exact Or.inl (Or.inr ⟨h.1, h'⟩)
          · right; omega
    rw [h5] at h4
    have h6 : (k ::ₘ m) + (t : Multiset ℕ) = m + ((k :: t : List ℕ) : Multiset ℕ) := by
      rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    rwa [h6] at h4

end general

/-- Certificate tree for the case distinction over all integer partitions. -/
inductive Cert where
  | L : ℕ → Cert
  | B : Cert → Cert → Cert

/-- the parts of `pre` which the base-16 digits of `code` send to place `j` -/
def bk : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: t, c, j => if c % 16 = j then x :: bk t (c / 16) j else bk t (c / 16) j

/-- the parts of `pre` which are sent to a place `≥ j` -/
def bkge : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: t, c, j => if j ≤ c % 16 then x :: bkge t (c / 16) j else bkge t (c / 16) j

lemma bkge_zero (l : List ℕ) (c : ℕ) : bkge l c 0 = l := by
  induction l generalizing c with
  | nil => rfl
  | cons x t ih => simp [bkge, ih]

lemma bkge_succ (l : List ℕ) (c j : ℕ) :
    (bkge l c j : Multiset ℕ) = (bk l c j : Multiset ℕ) + (bkge l c (j + 1) : Multiset ℕ) := by
  induction l generalizing c with
  | nil => rfl
  | cons x t ih =>
    have := ih (c / 16)
    simp only [bkge, bk]
    rcases lt_trichotomy (c % 16) j with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), this]
    · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by omega), ← Multiset.cons_coe, this,
        ← Multiset.cons_coe, Multiset.cons_add]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ← Multiset.cons_coe, this,
        ← Multiset.cons_coe, Multiset.add_cons]

/-- the checker: `good pre code` is tested at the leaves -/
def chk (good : List ℕ → ℕ → Bool) : Cert → ℕ → ℕ → List ℕ → Bool
  | .L c, mx, rem, pre => (mx == 0 && rem != 0) || good pre c
  | .B _ _, 0, _, _ => false
  | .B l r, mx + 1, rem, pre =>
      (Nat.blt rem (mx + 1) || chk good l (mx + 1) (rem - (mx + 1)) ((mx + 1) :: pre)) &&
        chk good r mx rem pre

lemma chk_sound (good : List ℕ → ℕ → Bool) (t : Cert) :
    ∀ mx rem pre, chk good t mx rem pre = true → ∀ m : Multiset ℕ, (∀ x ∈ m, 0 < x ∧ x ≤ mx) →
      m.sum = rem → ∃ (pre' : List ℕ) (c : ℕ) (m' : Multiset ℕ), good pre' c = true ∧
        (pre : Multiset ℕ) + m = (pre' : Multiset ℕ) + m' ∧ (∀ x ∈ m', 0 < x) := by
  induction t with
  | L c =>
    intro mx rem pre h m hm hs
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨h1, h2⟩ | h
    · exfalso
      apply h2
      rw [← hs]
      have : m = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => by have := hm x hx; omega)
      simp [this]
    · exact ⟨pre, c, m, h, rfl, fun x hx => (hm x hx).1⟩
  | B l r ihl ihr =>
    intro mx rem pre h m hm hs
    cases mx with
    | zero => simp [chk] at h
    | succ mx =>
      simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
      by_cases hx : mx + 1 ∈ m
      · obtain ⟨m1, rfl⟩ := Multiset.exists_cons_of_mem hx
        rw [Multiset.sum_cons] at hs
        have h1 := h.1.resolve_left (by omega)
        obtain ⟨p, c, m', hg, he, hp⟩ := ihl _ _ _ h1 m1
          (fun x hx => hm x (Multiset.mem_cons_of_mem hx)) (by omega)
        refine ⟨p, c, m', hg, ?_, hp⟩
        rw [← he, ← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
      · exact ihr _ _ _ h.2 m (fun x hx' => ⟨(hm x hx').1, by
          have := (hm x hx').2
          have : x ≠ mx + 1 := fun h => hx (h ▸ hx')
          omega⟩) hs
