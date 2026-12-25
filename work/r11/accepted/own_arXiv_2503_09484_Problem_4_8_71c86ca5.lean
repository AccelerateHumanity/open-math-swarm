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

/-! ### The spider with legs 12, 30, 2, 1 (46 vertices) -/

/-- Parent of a vertex. The root is `12`; the legs are `11,…,0`, then `13,…,42`, then `43,44`, then `45`. -/
def par (v : Fin 46) : Fin 46 :=
  if v.val < 12 then Fin.ofNat 46 (v.val + 1) else if v.val = 12 then 12
  else if v.val = 13 then 12 else if v.val ≤ 42 then Fin.ofNat 46 (v.val - 1)
  else if v.val = 44 then 43 else 12

/-- The spider `S(30,12,2,1)`: every vertex other than `12` is joined to its parent. -/
def spider : SimpleGraph (Fin 46) := SimpleGraph.fromRel (fun v w => par v = w)

instance : DecidableRel spider.Adj := fun v w =>
  decidable_of_iff (v ≠ w ∧ (par v = w ∨ par w = v)) (by simp [spider, SimpleGraph.fromRel_adj])

/-- distance to the centre -/
def dep (v : Fin 46) : ℕ :=
  if v.val ≤ 12 then 12 - v.val else if v.val ≤ 42 then v.val - 12
  else if v.val = 44 then 2 else 1

/-- positions on the four legs, from the outer end; `99` off the leg -/
def g1 (v : Fin 46) : ℕ := if v.val < 12 then v.val else 99
@[inherit_doc g1] def g2 (v : Fin 46) : ℕ := if v.val = 44 then 0 else if v.val = 43 then 1 else 99
@[inherit_doc g1] def g3 (v : Fin 46) : ℕ := if v.val = 45 then 0 else 99
@[inherit_doc g1] def g4 (v : Fin 46) : ℕ :=
  if v.val ≤ 12 then 99 else if v.val ≤ 42 then 42 - v.val else 99

lemma par_adj : ∀ v : Fin 46, v ≠ 12 → spider.Adj v (par v) ∧ dep (par v) < dep v := by
  decide +kernel

lemma spider_conn : spider.Connected := by
  have h := conn_of_desc spider univ 12 (mem_univ _) dep
    (fun v _ hv => ⟨par v, mem_univ _, par_adj v hv⟩)
  have : Nonempty (Fin 46) := ⟨0⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have := h.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
  exact this.map (SimpleGraph.Embedding.induce _).toHom

lemma spider_edges : spider.edgeFinset.card = 45 := by decide +kernel

lemma spider_tree : spider.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨spider_conn, ?_⟩
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, spider_edges]
  simp

lemma spider_degrees : (∀ v, spider.degree v ≤ 4) ∧ spider.degree 12 = 4 ∧
    ∀ v, spider.degree v = 4 →
      ((spider.neighborFinset v).filter (fun w => spider.degree w = 1)).card < 2 := by
  decide +kernel

lemma spider_maxDegree : spider.maxDegree = 4 :=
  le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ spider_degrees.1)
    (spider_degrees.2.1 ▸ spider.degree_le_maxDegree 12)

/-- Fill the legs from outside; the rest is one connected block. -/
lemma spider_fill (A B C R : List ℕ) (s : ℕ) (hs : 0 < s)
    (pA : ∀ x ∈ A, 0 < x) (pB : ∀ x ∈ B, 0 < x) (pC : ∀ x ∈ C, 0 < x) (pR : ∀ x ∈ R, 0 < x)
    (hA : A.sum ≤ 12) (hB : B.sum ≤ 2) (hC : C.sum ≤ 1) (hR : R.sum ≤ 30)
    (htot : s + A.sum + B.sum + C.sum + R.sum = 46) :
    CP spider univ (s ::ₘ (0 + (A : Multiset ℕ) + B + C + R)) := by
  have c1 := cp_path spider g1 12 (by decide +kernel) (by decide +kernel) A pA 0 ∅ 0 (by omega)
    (cp_empty _) (by simp)
  have c2 := cp_path spider g2 2 (by decide +kernel) (by decide +kernel) B pB 0 _ _ (by omega) c1 (by
    intro v hv
    simp only [mem_union, notMem_empty, false_or, mem_filter, mem_univ, true_and] at hv
    simp only [g1] at hv
    simp only [g2]
    split_ifs at * <;> omega)
  have c3 := cp_path spider g3 1 (by decide +kernel) (by decide +kernel) C pC 0 _ _ (by omega) c2 (by
    intro v hv
    simp only [mem_union, notMem_empty, false_or, mem_filter, mem_univ, true_and] at hv
    simp only [g1, g2] at hv
    simp only [g3]
    split_ifs at * <;> omega)
  have c4 := cp_path spider g4 30 (by decide +kernel) (by decide +kernel) R pR 0 _ _ (by omega) c3 (by
    intro v hv
    simp only [mem_union, notMem_empty, false_or, mem_filter, mem_univ, true_and] at hv
    simp only [g1, g2, g3] at hv
    simp only [g4]
    split_ifs at * <;> omega)
  set S := _ ∪ univ.filter (fun v => 0 ≤ g4 v ∧ g4 v < 0 + R.sum) with hS
  have hcS := cp_card _ c4
  simp only [Multiset.sum_add, Multiset.sum_zero, Multiset.sum_coe] at hcS
  have hmem : ∀ v : Fin 46, v ∈ Sᶜ ↔ ¬ (g1 v < A.sum ∨ g2 v < B.sum ∨ g3 v < C.sum ∨ g4 v < R.sum) := by
    intro v
    simp only [hS, mem_compl, mem_union, notMem_empty, false_or, mem_filter, mem_univ, true_and,
      Nat.zero_le, Nat.zero_add, or_assoc]
  have hcc : Sᶜ.card = s := by
    rw [Finset.card_compl, hcS, Fintype.card_fin]; omega
  have h12 : (12 : Fin 46) ∈ Sᶜ := by
    rw [hmem]
    have e1 : g1 12 = 99 := by decide
    have e2 : g2 12 = 99 := by decide
    have e3 : g3 12 = 99 := by decide
    have e4 : g4 12 = 99 := by decide
    rw [e1, e2, e3, e4]; omega
  have hpar : ∀ v : Fin 46, v ≠ 12 →
      (g1 v ≤ g1 (par v) ∨ 12 ≤ g1 (par v)) ∧ (g2 v ≤ g2 (par v) ∨ 2 ≤ g2 (par v)) ∧
      (g3 v ≤ g3 (par v) ∨ 1 ≤ g3 (par v)) ∧ (g4 v ≤ g4 (par v) ∨ 30 ≤ g4 (par v)) := by
    decide +kernel
  have hcon : (spider.induce ((Sᶜ : Finset (Fin 46)) : Set (Fin 46))).Connected := by
    refine conn_of_desc spider Sᶜ 12 h12 dep ?_
    intro v hv hne
    refine ⟨par v, ?_, par_adj v hne⟩
    rw [hmem] at hv ⊢
    have := hpar v hne
    omega
  have c5 := cp_add _ c4 ⟨12, h12⟩ hcon disjoint_compl_right
  rwa [hcc, Finset.union_compl] at c5

/-- leaf test: exactly one part at the centre, the legs are not overfull, the long leg has room -/
def good46 (pre : List ℕ) (c : ℕ) : Bool :=
  match bk pre c 0 with
  | [s] => Nat.ble (bk pre c 1).sum 12 && Nat.ble (bk pre c 2).sum 2 && Nat.ble (bk pre c 3).sum 1 &&
      Nat.ble 16 (s + (bk pre c 1).sum + (bk pre c 2).sum + (bk pre c 3).sum)
  | _ => false

set_option maxRecDepth 100000 in
/-- certificate for all partitions of 46, produced by gencert.py -/
def cert46 : Cert :=
  open Cert in
  (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (B (B (B (L 0) (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0)
   (B (L 1089) (L 0)))))))))))))))) (B (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 1089) (B (L 1089) (L 0))))))))))))))) (B (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 1089) (B (L 1089)
   (B (L 1089) (L 0)))))))))))))) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65)
   (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (L 0)))))))))))))))) (B (B (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 1089) (B (L 1089)
   (B (L 1089) (L 0))))))))))))))) (B (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 1089) (B (L 1089) (B (L 1089) (B (L 1089) (L 0)))))))))))))) (B (L 65) (B (L 65) (B (L 65)
   (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (L 0)))))))))))))))
   (B (B (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 1089) (B (L 1089)
   (B (L 1089) (B (L 1089) (B (L 1089) (L 0)))))))))))))) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65)
   (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (L 0)))))))))))))) (B (L 1) (B (L 1)
   (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1)
   (B (L 1) (L 0)))))))))))))))) (B (B (B (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 1089) (B (L 1089) (B (L 1089) (B (B (L 17425) (L 0)) (L 0))))))))))))))) (B
   (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 1089) (B (L 1089) (B (L 1089)
   (B (L 1089) (B (B (L 17425) (L 0)) (L 0)))))))))))))) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65)
   (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (B (L 1041) (L 0)) (L 0))))))))))))))) (B (B
   (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 1089) (B (L 1089) (B (L 1089)
   (B (L 1089) (B (L 1089) (B (B (L 17425) (L 0)) (L 0)))))))))))))) (B (L 65) (B (L 65) (B (L 65) (B (L 65)
   (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B
   (B (L 1041) (L 0)) (L 0)))))))))))))) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1)
   (B (L 1) (B (L 1) (B (L 1) (B (B (L 17) (L 0)) (L 0))))))))))))))) (B (B (B (B (L 0) (B (L 0) (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 1089) (B (L 1089) (B (L 1089) (B (L 1089) (B (L 1089) (B (B (L 17425)
   (B (L 17425) (L 0))) (B (B (B (L 278801) (L 0)) (L 0)) (L 0)))))))))))))) (B (L 65) (B (L 65) (B (L 65)
   (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (L 65) (B (B (L 1041) (B (L 1041) (L 0))) (B
   (B (B (L 16657) (L 0)) (L 0)) (L 0)))))))))))))) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1)
   (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (B (L 17) (B (L 17) (L 0))) (B (B
   (B (L 273) (L 0)) (L 0)) (L 0)))))))))))))) (B (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1)
   (B (L 1) (B (L 1) (B (B (L 17) (B (L 17) (B (L 17) (L 0)))) (B (B (L 17) (B (B (L 273) (L 0)) (L 0))) (B (B
   (B (B (L 4369) (L 0)) (L 0)) (L 0)) (L 0))))))))))))) (B (B (L 1) (B (L 1) (B (L 1) (B (L 1) (B (L 1)
   (B (L 1) (B (L 1) (B (B (L 17) (B (L 17) (B (L 17) (B (L 17) (L 0))))) (B (B (L 17) (B (L 17) (B
   (B (L 273) (L 0)) (L 0)))) (B (B (B (L 273) (B (L 273) (L 0))) (B (B (B (L 4369) (L 0)) (L 0)) (L 0))) (B (B
   (B (B (B (L 69905) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))))))))))) (B (B (L 1) (B (L 1) (B (L 1) (B (L 1)
   (B (L 1) (B (B (L 17) (B (L 17) (B (L 17) (B (L 17) (B (L 17) (L 0)))))) (B (B (L 17) (B (L 17) (B (L 17) (B
   (B (L 273) (L 0)) (L 0))))) (B (B (L 17) (B (B (L 273) (B (L 273) (L 0))) (B (B
   (B (L 4369) (L 0)) (L 0)) (L 0)))) (B (B (B (L 273) (B (B (L 4369) (L 0)) (L 0))) (B (B (B
   (B (L 69905) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))))))))))) (B (B (L 1) (B (L 1) (B (L 1) (B (B (L 17)
   (B (L 17) (B (L 17) (B (L 17) (B (L 17) (B (L 17) (L 0))))))) (B (B (L 17) (B (L 17) (B (L 17) (B (L 17) (B
   (B (L 273) (L 0)) (L 0)))))) (B (B (L 17) (B (L 17) (B (B (L 273) (B (L 273) (L 0))) (B (B
   (B (L 4369) (L 0)) (L 0)) (L 0))))) (B (B (B (L 273) (B (L 273) (B (L 273) (L 0)))) (B (B (L 273) (B
   (B (L 4369) (L 0)) (L 0))) (B (B (B (B (L 69905) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (L 4369)
   (B (L 4369) (L 0))) (B (B (B (L 69905) (L 0)) (L 0)) (L 0))) (B (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B
   (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))))))))) (B (B (L 1) (B (B (B (B (B (B (L 0)
   (B (L 0) (B (L 0) (B (L 0) (B (L 1328193) (B (L 1328193) (B (L 1328193) (L 0)))))))) (B (B (L 0) (B (L 0)
   (B (L 1328193) (B (L 1328193) (B (L 1328193) (B (L 1328193) (L 0))))))) (B (L 83009) (B (L 83009)
   (B (L 83009) (B (L 83009) (B (L 83009) (L 0)))))))) (B (B (L 279569) (B (L 83009) (B (L 83009) (B (L 83009)
   (B (L 83009) (B (L 83009) (L 0))))))) (B (L 5185) (B (L 5185) (B (L 5185) (B (L 5185)
   (B (L 5185) (L 0)))))))) (B (B (L 17425) (B (L 5185) (B (L 5185) (B (L 5185) (B (L 5185)
   (B (L 5185) (L 0))))))) (B (L 321) (B (L 321) (B (L 321) (B (L 321) (B (L 321) (L 0)))))))) (B (B (L 1041)
   (B (L 321) (B (L 321) (B (L 321) (B (L 321) (B (L 321) (L 0))))))) (B (L 17) (B (L 17) (B (L 17) (B (L 17)
   (B (L 17) (L 0)))))))) (B (B (L 17) (B (L 17) (B (L 17) (B (L 17) (B (L 17) (B (B (L 273) (L 0)) (L 0)))))))
   (B (B (L 17) (B (L 17) (B (L 17) (B (B (L 273) (B (L 273) (L 0))) (B (B (B (L 4369) (L 0)) (L 0)) (L 0))))))
   (B (B (L 17) (B (B (L 273) (B (L 273) (B (L 273) (L 0)))) (B (B (L 273) (B (B (L 4369) (L 0)) (L 0))) (B (B
   (B (B (L 69905) (L 0)) (L 0)) (L 0)) (L 0))))) (B (B (B (L 273) (B (L 273) (B (B (L 4369) (L 0)) (L 0)))) (B
   (B (B (L 4369) (B (L 4369) (L 0))) (B (B (B (L 69905) (L 0)) (L 0)) (L 0))) (B (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (L 4369) (B (B (L 69905) (L 0)) (L 0))) (B (B
   (B (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B
   (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))))))))) (B (B (B (B (B (B (B (L 0)
   (B (L 0) (B (L 0) (B (L 1328193) (B (L 1328193) (B (L 1328193) (B (B (L 21251089) (L 0)) (L 0)))))))) (B
   (B (L 0) (B (L 1328193) (B (L 1328193) (B (L 1328193) (B (L 1328193) (B (B (L 21251089) (L 0)) (L 0)))))))
   (B (L 83009) (B (L 83009) (B (L 83009) (B (L 83009) (B (B (L 1328145) (L 0)) (L 0)))))))) (B (B (L 279569)
   (B (L 83009) (B (L 83009) (B (L 83009) (B (L 83009) (B (B (L 1328145) (L 0)) (L 0))))))) (B (L 5185)
   (B (L 5185) (B (L 5185) (B (L 5185) (B (B (L 82961) (L 0)) (L 0)))))))) (B (B (L 17425) (B (L 5185)
   (B (L 5185) (B (L 5185) (B (L 5185) (B (B (L 82961) (L 0)) (L 0))))))) (B (L 321) (B (L 321) (B (L 321)
   (B (L 321) (B (B (L 5137) (L 0)) (L 0)))))))) (B (B (L 1041) (B (L 321) (B (L 321) (B (L 321) (B (L 321) (B
   (B (L 5137) (L 0)) (L 0))))))) (B (L 17) (B (L 17) (B (L 17) (B (L 17) (B (B (L 273) (L 0)) (L 0)))))))) (B
   (B (L 17) (B (L 17) (B (L 17) (B (L 17) (B (B (L 273) (B (L 273) (L 0))) (B (B
   (B (L 4369) (L 0)) (L 0)) (L 0))))))) (B (B (L 17) (B (L 17) (B (B (L 273) (B (L 273) (B (L 273) (L 0)))) (B
   (B (L 273) (B (B (L 4369) (L 0)) (L 0))) (B (B (B (B (L 69905) (L 0)) (L 0)) (L 0)) (L 0)))))) (B (B
   (B (L 273) (B (L 273) (B (L 273) (B (L 273) (L 0))))) (B (B (L 273) (B (L 273) (B (B (L 4369) (L 0)) (L 0))))
   (B (B (B (L 4369) (B (L 4369) (L 0))) (B (B (B (L 69905) (L 0)) (L 0)) (L 0))) (B (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))))) (B (B (B (L 273) (B (B (L 4369) (B (L 4369) (L 0))) (B
   (B (B (L 69905) (L 0)) (L 0)) (L 0)))) (B (B (B (L 4369) (B (B (L 69905) (L 0)) (L 0))) (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (B (L 69905) (B (L 69905) (L 0))) (B
   (B (B (L 1118481) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B
   (B (B (B (B (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B
   (B (L 4581298449) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))))))) (B (B (B (L 17)
   (B (L 17) (B (L 17) (B (B (L 273) (B (L 273) (B (L 273) (L 0)))) (B (B (L 273) (B (B (L 4369) (L 0)) (L 0)))
   (B (B (B (B (L 69905) (L 0)) (L 0)) (L 0)) (L 0))))))) (B (B (L 17) (B (B (B (L 16657) (B (L 4417)
   (B (L 4417) (B (L 4417) (L 0))))) (B (L 273) (B (L 273) (B (L 273) (L 0))))) (B (B (L 273) (B (L 273) (B
   (B (L 4369) (L 0)) (L 0)))) (B (B (B (L 4369) (B (L 4369) (L 0))) (B (B (B (L 69905) (L 0)) (L 0)) (L 0))) (B
   (B (B (B (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))))) (B (B (B (L 273) (B (L 273) (B (L 273) (B
   (B (L 4369) (L 0)) (L 0))))) (B (B (L 273) (B (B (L 4369) (B (L 4369) (L 0))) (B (B
   (B (L 69905) (L 0)) (L 0)) (L 0)))) (B (B (B (L 4369) (B (B (L 69905) (L 0)) (L 0))) (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))))) (B (B (B (B (L 4369) (B (L 4369)
   (B (L 4369) (L 0)))) (B (B (L 4369) (B (B (L 69905) (L 0)) (L 0))) (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (L 69905) (B (L 69905) (L 0))) (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B
   (B (B (B (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (B (L 69905) (B
   (B (L 1118481) (L 0)) (L 0))) (B (B (B (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B
   (B (L 4581298449) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B (B
   (B (L 73300775185) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))))))) (B (B (B (B (B
   (B (B (B (B (B (L 0) (B (L 0) (B (L 0) (B (L 0) (B (L 4634985537) (L 0)))))) (B (B (L 0) (B (L 0)
   (B (L 4634985537) (B (L 4634985537) (L 0))))) (B (B (L 5440291857) (B (L 4634985537)
   (B (L 4634985537) (L 0)))) (B (L 289686593) (B (L 289686593) (L 0)))))) (B (B (B (L 0) (B (L 5440291137)
   (B (L 4634985537) (B (L 4634985537) (L 0))))) (B (L 340018193) (B (L 289686593) (B (L 289686593) (L 0))))) (B
   (B (L 340018193) (B (L 289686593) (B (L 289686593) (L 0)))) (B (L 18105409) (B (L 18105409) (L 0)))))) (B (B
   (B (L 1145323793) (B (L 340017473) (B (L 289686593) (B (L 289686593) (L 0))))) (B (L 21251089)
   (B (L 18105409) (B (L 18105409) (L 0))))) (B (B (L 21251089) (B (L 18105409) (B (L 18105409) (L 0))))
   (B (L 1131585) (B (L 1131585) (L 0)))))) (B (B (B (L 71581969) (B (L 21250369) (B (L 18105409)
   (B (L 18105409) (L 0))))) (B (L 1328145) (B (L 1131585) (B (L 1131585) (L 0))))) (B (B (L 1328145)
   (B (L 1131585) (B (L 1131585) (L 0)))) (B (L 70721) (B (L 70721) (L 0)))))) (B (B (B (L 4473105)
   (B (L 1327425) (B (L 1131585) (B (L 1131585) (L 0))))) (B (L 82961) (B (L 70721) (B (L 70721) (L 0))))) (B
   (B (L 82961) (B (L 70721) (B (L 70721) (L 0)))) (B (L 4417) (B (L 4417) (L 0)))))) (B (B (B (L 278801)
   (B (L 82241) (B (L 70721) (B (L 70721) (L 0))))) (B (L 5137) (B (L 4417) (B (L 4417) (L 0))))) (B (B (L 5137)
   (B (L 4417) (B (L 4417) (L 0)))) (B (L 273) (B (L 273) (L 0)))))) (B (B (B (L 16657) (B (L 4417) (B (L 4417)
   (B (B (L 70673) (L 0)) (L 0))))) (B (L 273) (B (L 273) (B (B (L 4369) (L 0)) (L 0))))) (B (B (L 273) (B
   (B (L 4369) (B (L 4369) (L 0))) (B (B (B (L 69905) (L 0)) (L 0)) (L 0)))) (B (B (B (L 4369) (B
   (B (L 69905) (L 0)) (L 0))) (B (B (B (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))))) (B (B (B (L 273) (B (L 273) (B (B (L 4369)
   (B (L 4369) (L 0))) (B (B (B (L 69905) (L 0)) (L 0)) (L 0))))) (B (B (B (B (L 266513) (B (L 69953)
   (B (L 69953) (L 0)))) (B (L 4369) (B (L 4369) (L 0)))) (B (B (L 4369) (B (B (L 69905) (L 0)) (L 0))) (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (L 69905) (B (L 69905) (L 0))) (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B
   (B (B (B (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))))) (B (B (B (B (L 4369)
   (B (L 4369) (B (B (L 69905) (L 0)) (L 0)))) (B (B (B (L 69905) (B (L 69905) (L 0))) (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B
   (B (B (L 69905) (B (B (L 1118481) (L 0)) (L 0))) (B (B (B (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0))) (B (B
   (B (B (B (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B
   (B (L 4581298449) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (B (B (L 1118481)
   (B (L 1118481) (L 0))) (B (B (B (L 17895697) (L 0)) (L 0)) (L 0))) (B (B (B (B
   (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B
   (B (L 4581298449) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B
   (B (L 73300775185) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B (B
   (B (B (L 1172812402961) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))))) (B
   (B (B (B (L 273) (B (B (B (B (L 4460817) (B (L 1119298) (B (L 1119297) (L 0)))) (B (L 69954)
   (B (L 69953) (L 0)))) (B (L 4370) (B (L 4369) (L 0)))) (B (B (L 4369) (B (B (L 69905) (L 0)) (L 0))) (B (B (B
   (B (L 1118481) (L 0)) (L 0)) (L 0)) (L 0))))) (B (B (B (B (L 266513) (B (L 69953) (B
   (B (L 1119249) (L 0)) (L 0)))) (B (L 4369) (B (B (L 69905) (L 0)) (L 0)))) (B (B (B (L 69906)
   (B (L 69905) (L 0))) (B (B (B (L 1118481) (L 0)) (L 0)) (L 0))) (B (B (B (B
   (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (L 69905) (B (B (L 1118481) (L 0)) (L 0)))
   (B (B (B (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B
   (B (L 4581298449) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))))) (B (B (B (B (L 4369) (B
   (B (L 69906) (B (L 69905) (L 0))) (B (B (B (L 1118481) (L 0)) (L 0)) (L 0)))) (B (B (B (L 69905) (B
   (B (L 1118481) (L 0)) (L 0))) (B (B (B (B (L 17895697) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (B (L 1118482)
   (B (L 1118481) (L 0))) (B (B (B (L 17895697) (L 0)) (L 0)) (L 0))) (B (B (B (B
   (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B
   (B (L 4581298449) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B
   (B (L 73300775185) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (B
   (B (L 1118481) (B (B (L 17895697) (L 0)) (L 0))) (B (B (B (B (L 286331153) (L 0)) (L 0)) (L 0)) (L 0))) (B (B
   (B (B (B (B (L 4581298449) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B
   (B (L 73300775185) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B (B
   (B (L 1172812402961) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B
   (B (B (B (B (B
   (B (L 18764998447377) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))))
   (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (L 0) (B (L 0) (B (L 76864952077665346) (L 0))))
   (B (L 4804059504854082) (B (L 4804059504854082) (L 0)))) (B (L 300253719053378)
   (B (L 300253719053378) (L 0)))) (B (L 18765857440834) (B (L 18765857440834) (L 0)))) (B (L 1172866090050)
   (B (L 1172866090050) (L 0)))) (B (L 73304130626) (B (L 73304130626) (L 0)))) (B (L 4581508162)
   (B (L 4581508162) (L 0)))) (B (L 286344258) (B (L 286344258) (L 0)))) (B (L 17896514)
   (B (L 17896514) (L 0)))) (B (L 1118530) (B (L 1118530) (L 0)))) (B (L 69906) (B (L 69906) (L 0)))) (B
   (B (L 69906) (B (B (L 1118482) (L 0)) (L 0))) (B (B (B (B (L 17895698) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B
   (B (L 1118482) (B (L 1118482) (L 0))) (B (B (B (L 17895698) (L 0)) (L 0)) (L 0))) (B (B (B (B
   (B (L 286331154) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B
   (B (L 4581298450) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (B (L 1118482) (B
   (B (L 17895698) (L 0)) (L 0))) (B (B (B (B (L 286331154) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 4581298450) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B
   (B (L 73300775186) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B (B
   (B (L 1172812402962) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))) (B (B (B (B (B
   (B (B (L 17895698) (B (L 17895698) (L 0))) (B (B (B (L 286331154) (L 0)) (L 0)) (L 0))) (B (B (B (B
   (B (L 4581298450) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B
   (B (L 73300775186) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B
   (B (L 1172812402962) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B
   (B (B (B (L 18764998447378) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B
   (B (B (B (B (B (B (B (B (B (B (B
   (B (L 300239975158034) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))))
   (B (B (B (B (B (B (B (B (L 17895698) (B (B (L 286331170) (L 0)) (L 0))) (B (B (B
   (B (L 4581298466) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (L 73300775202) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B
   (B (L 1172812402978) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B (B (B (B (B
   (B (L 18764998447394) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0))) (B (B (B (B (B
   (B (B (B (B (B (B
   (B (L 300239975158050) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))
   (B (B (B (B (B (B (B (B (B (B (B (B (B
   (B (L 4803839602528546) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))
   (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B
   (B (L 76861433640456739) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)) (L 0)))))))))))))))))))))))))))))))))))))))))))))))

lemma cert46_ok : chk good46 cert46 46 46 [] = true := by decide +kernel

lemma spider_cpet : IsCPET spider := by
  intro p
  have hpos : ∀ x ∈ p.parts, 0 < x := fun x hx => p.parts_pos hx
  have hsum : p.parts.sum = 46 := by rw [p.parts_sum]; simp
  obtain ⟨pre, c, m, hg, he, hm⟩ := chk_sound good46 cert46 46 46 [] cert46_ok p.parts
    (fun x hx => ⟨hpos x hx, hsum ▸ Multiset.le_sum_of_mem hx⟩) hsum
  have he' : p.parts = (pre : Multiset ℕ) + m := by simpa using he
  have hpre : (pre : Multiset ℕ) = (bk pre c 0 : Multiset ℕ) + ((bk pre c 1 : Multiset ℕ) +
      ((bk pre c 2 : Multiset ℕ) + ((bk pre c 3 : Multiset ℕ) + (bkge pre c 4 : Multiset ℕ)))) := by
    rw [← bkge_succ, ← bkge_succ, ← bkge_succ, ← bkge_succ, bkge_zero]
  unfold good46 at hg
  split at hg
  · rename_i s hs
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hg
    rw [hs] at hpre
    have hall : p.parts = s ::ₘ (0 + (bk pre c 1 : Multiset ℕ) + (bk pre c 2 : Multiset ℕ) +
        (bk pre c 3 : Multiset ℕ) + ((bkge pre c 4 ++ m.toList : List ℕ) : Multiset ℕ)) := by
      rw [he', hpre, ← Multiset.coe_add, Multiset.coe_toList, ← Multiset.singleton_add,
        Multiset.coe_singleton]
      abel
    have hs2 := hsum
    rw [hall] at hs2
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_zero, Multiset.sum_coe] at hs2
    have hp' : ∀ x, x ∈ p.parts → 0 < x := hpos
    rw [hall] at hp'
    simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe] at hp'
    have := spider_fill (bk pre c 1) (bk pre c 2) (bk pre c 3) (bkge pre c 4 ++ m.toList) s
      (hp' s (by simp)) (fun x hx => hp' x (by tauto)) (fun x hx => hp' x (by tauto))
      (fun x hx => hp' x (by tauto)) (fun x hx => hp' x (by tauto)) h1 h2 h3 (by omega) (by omega)
    rw [← hall] at this
    exact this
  · simp at hg

/-- The spider `S(30,12,2,1)` answers the first question of Problem 4.6 in the negative. -/
theorem problem46_first_false : ¬ Problem46First := by
  intro h
  obtain ⟨v, h1, h2⟩ := h (Fin 46) spider spider_tree spider_cpet spider_maxDegree
  exact absurd h2 (not_le.2 (spider_degrees.2.2 v h1))

/-- The spider `S(30,12,2,1)` with 46 vertices answers Problem 4.8 in the negative. -/
theorem solution : ¬ Statement := by
  intro h
  have := h (Fin 46) spider spider_tree spider_cpet spider_maxDegree
  rw [Fintype.card_fin] at this
  exact absurd this (by decide)

end Swarm
