import Mathlib

namespace Swarm

open Finset

/-- `HasConnectedPartition G m`: the vertex set of `G` has a partition into blocks which all induce
connected subgraphs and whose sizes, with multiplicity, form the multiset `m`
(a connected partition of `G` of type `m`). -/
def HasConnectedPartition {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ P : Finpartition (univ : Finset V),
    (∀ S ∈ P.parts, (G.induce (S : Set V)).Connected) ∧ P.parts.val.map Finset.card = m

/-- `CPET G`: `G` is a tree with a connected partition of every type `μ`, for all integer
partitions `μ` of its number of vertices. -/
def CPET {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∀ μ : (Fintype.card V).Partition, HasConnectedPartition G μ.parts

/-- Problem 4.6 of arXiv:2503.09484 (A quantitative way to e-positivity of trees), read as an
assertion: in a CPET tree with maximum degree 4 some vertex of degree 4 is adjacent to at least two
leaves (vertices of degree 1), and moreover there is exactly one vertex of degree 4. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    CPET G → G.maxDegree = 4 →
      (∃ v, G.degree v = 4 ∧ 2 ≤ #{w ∈ G.neighborFinset v | G.degree w = 1}) ∧
      ∃! v, G.degree v = 4

/-- Parent map of the spider with centre 0 and legs `1`, `2,3`, `4..15`, `16..31`. -/
def par (n : ℕ) : ℕ := if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 16 then 0 else n - 1

/-- The spider S(16,12,2,1) on 32 vertices. -/
def T : SimpleGraph (Fin 32) where
  Adj i j := i ≠ j ∧ (par i = j ∨ par j = i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel T.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (par i = j ∨ par j = i)))

lemma par_lt {n : ℕ} (h : n ≠ 0) : par n < n := by unfold par; split_ifs <;> omega

/-- A set closed under taking parents, except at its root `r`, induces a connected subgraph. -/
lemma conn_of_par (S : Set (Fin 32)) (r : Fin 32) (hr : r ∈ S)
    (h : ∀ v ∈ S, v ≠ r → (v : ℕ) ≠ 0 ∧ ∃ w ∈ S, (w : ℕ) = par v) : (T.induce S).Connected := by
  have key : ∀ n : ℕ, ∀ v : Fin 32, (v : ℕ) = n → ∀ hv : v ∈ S,
      (T.induce S).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hvn hv
      by_cases hvr : v = r
      · subst hvr; exact SimpleGraph.Reachable.refl _
      · obtain ⟨h0, w, hw, hwp⟩ := h v hv hvr
        have hlt := par_lt h0
        have hadj : (T.induce S).Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
          show v ≠ w ∧ (par v = w ∨ par w = v)
          refine ⟨fun e => ?_, Or.inl hwp.symm⟩
          subst e; omega
        exact hadj.reachable.trans (ih w (by omega) w rfl hw)
  have : Nonempty S := ⟨⟨r, hr⟩⟩
  exact ⟨fun x y => (key _ x.1 rfl x.2).trans (key _ y.1 rfl y.2).symm⟩

lemma T_conn : T.Connected := by
  have h := conn_of_par Set.univ 0 trivial (fun v _ hv =>
    have h0 : (v : ℕ) ≠ 0 := fun e => hv (Fin.ext e)
    ⟨h0, ⟨par v, (par_lt h0).trans v.2⟩, trivial, rfl⟩)
  exact (SimpleGraph.induceUnivIso T).connected_iff.mp h

lemma T_tree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨T_conn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  decide +kernel

/-- The region left when `a, b, c, d` vertices next to the centre remain on the four legs. -/
def R (a b c d : ℕ) : Finset (Fin 32) :=
  univ.filter fun v => (v : ℕ) = 0 ∨ (0 < (v : ℕ) ∧ (v : ℕ) ≤ c) ∨ (1 < (v : ℕ) ∧ (v : ℕ) ≤ 1 + b) ∨
    (3 < (v : ℕ) ∧ (v : ℕ) ≤ 3 + a) ∨ (15 < (v : ℕ) ∧ (v : ℕ) ≤ 15 + d)

/-- Vertices with label in `(i, j]`. -/
def seg (i j : ℕ) : Finset (Fin 32) := univ.filter fun v => i < (v : ℕ) ∧ (v : ℕ) ≤ j

/-- `S` splits into connected blocks with sizes `m`. -/
def Tiles (S : Finset (Fin 32)) (m : Multiset ℕ) : Prop :=
  ∃ P : Finpartition S, (∀ B ∈ P.parts, (T.induce (B : Set (Fin 32))).Connected) ∧
    P.parts.val.map Finset.card = m

lemma Tiles.add {S B U : Finset (Fin 32)} {m : Multiset ℕ} (h : Tiles S m) (hB : B.Nonempty)
    (hc : (T.induce (B : Set (Fin 32))).Connected) (hd : Disjoint S B) (hU : S ∪ B = U) :
    Tiles U (B.card ::ₘ m) := by
  obtain ⟨P, h1, h2⟩ := h
  have hne : B ≠ ⊥ := hB.ne_empty
  have hnot : B ∉ P.parts := by
    intro hm
    have := P.le hm
    exact hne (Finset.disjoint_self_iff_empty B |>.mp (hd.mono_left this))
  refine ⟨P.extend hne hd hU, ?_, ?_⟩
  · intro C hC
    simp only [Finpartition.extend_parts, Finset.mem_insert] at hC
    rcases hC with rfl | hC
    · exact hc
    · exact h1 C hC
  · simp only [Finpartition.extend_parts, Finset.insert_val_of_notMem hnot, Multiset.map_cons, h2]

lemma tiles_single {S : Finset (Fin 32)} (hS : S.Nonempty)
    (hc : (T.induce (S : Set (Fin 32))).Connected) : Tiles S {S.card} := by
  refine ⟨Finpartition.indiscrete hS.ne_empty, ?_, ?_⟩
  · intro B hB
    simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
    subst hB; exact hc
  · simp

lemma R_card : ∀ a < 13, ∀ b < 3, ∀ c < 2, ∀ d < 17, (R a b c d).card = 1 + a + b + c + d := by
  decide +kernel

lemma seg_card : ∀ j < 32, ∀ i ≤ j, (seg i j).card = j - i := by decide +kernel

lemma R_conn {a b c d : ℕ} (hc : c ≤ 1) (hb : b ≤ 2) (ha : a ≤ 12) :
    (T.induce (R a b c d : Set (Fin 32))).Connected := by
  apply conn_of_par _ 0 (by simp [R])
  intro v hv hv0
  have h0 : (v : ℕ) ≠ 0 := fun e => hv0 (Fin.ext e)
  refine ⟨h0, ⟨par v, (par_lt h0).trans v.2⟩, ?_, rfl⟩
  simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
  unfold par
  split_ifs <;> omega

/-- Segments that stay inside one leg are connected. -/
lemma seg_conn {i j : ℕ} (hij : i < j) (hj : j < 32)
    (h : j ≤ 1 ∨ (1 ≤ i ∧ j ≤ 3) ∨ (3 ≤ i ∧ j ≤ 15) ∨ 15 ≤ i) :
    (T.induce (seg i j : Set (Fin 32))).Connected := by
  apply conn_of_par _ ⟨i + 1, by omega⟩ (by simp [seg]; omega)
  intro v hv hv0
  have h1 : (v : ℕ) ≠ i + 1 := fun e => hv0 (Fin.ext e)
  simp only [seg, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
  have h0 : (v : ℕ) ≠ 0 := by omega
  refine ⟨h0, ⟨par v, (par_lt h0).trans v.2⟩, ?_, rfl⟩
  simp only [seg, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  unfold par
  split_ifs <;> omega

lemma seg_nonempty {i j : ℕ} (hij : i < j) (hj : j < 32) : (seg i j).Nonempty :=
  ⟨⟨j, hj⟩, by simp [seg]; omega⟩

lemma tiles_seg {S U : Finset (Fin 32)} {m : Multiset ℕ} (i j x : ℕ) (h : Tiles S m)
    (hx : 0 < x) (hij : i + x = j) (hj : j < 32)
    (hl : j ≤ 1 ∨ (1 ≤ i ∧ j ≤ 3) ∨ (3 ≤ i ∧ j ≤ 15) ∨ 15 ≤ i)
    (hd : ∀ v : Fin 32, v ∈ S → ¬ (i < (v : ℕ) ∧ (v : ℕ) ≤ j))
    (hU : ∀ v : Fin 32, v ∈ U ↔ v ∈ S ∨ (i < (v : ℕ) ∧ (v : ℕ) ≤ j)) :
    Tiles U (x ::ₘ m) := by
  have hc := seg_card j hj i (by omega)
  have hx' : j - i = x := by omega
  rw [hx'] at hc
  rw [← hc]
  refine h.add (seg_nonempty (by omega) hj) (seg_conn (by omega) hj hl) ?_ ?_
  · rw [Finset.disjoint_left]
    intro v hv hv'
    exact hd v hv (by simpa [seg] using hv')
  · ext v
    simp [hU, seg]

/-- Backtracking search: put the parts into the legs (from outside) or, once, at the centre. -/
def solve : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | [], _, _, _, _, u => u
  | x :: l, a, b, c, d, u =>
    (Nat.ble x d && solve l a b c (d - x) u) ||
    ((Nat.ble x a && solve l (a - x) b c d u) ||
    ((Nat.ble x b && solve l a (b - x) c d u) ||
    ((Nat.ble x c && solve l a b (c - x) d u) ||
    (!u && solve l a b c d true))))

lemma solve_sound : ∀ (l : List ℕ) (a b c d : ℕ) (u : Bool), a ≤ 12 → b ≤ 2 → c ≤ 1 → d ≤ 16 →
    (∀ x ∈ l, 0 < x) → solve l a b c d u = true →
    (u = true → l.sum ≤ a + b + c + d ∧
      Tiles (R a b c d) ((1 + a + b + c + d - l.sum) ::ₘ (l : Multiset ℕ))) ∧
    (u = false → l.sum = 1 + a + b + c + d → Tiles (R a b c d) (l : Multiset ℕ)) := by
  intro l
  induction l with
  | nil =>
    intro a b c d u ha hb hc hd _ hs
    simp only [solve] at hs
    subst hs
    refine ⟨fun _ => ⟨by simp, ?_⟩, by simp⟩
    have h := tiles_single (S := R a b c d) ⟨0, by simp [R]⟩ (R_conn hc hb ha)
    rw [R_card a (by omega) b (by omega) c (by omega) d (by omega)] at h
    simpa using h
  | cons x l ih =>
    intro a b c d u ha hb hc hd hpos hs
    have hx : 0 < x := hpos x (by simp)
    have hpos' : ∀ y ∈ l, 0 < y := fun y hy => hpos y (by simp [hy])
    -- a part placed on a leg
    have leg : ∀ a' b' c' d' i j : ℕ, a' ≤ 12 → b' ≤ 2 → c' ≤ 1 → d' ≤ 16 →
        a' + b' + c' + d' + x = a + b + c + d → solve l a' b' c' d' u = true →
        i + x = j → j < 32 → (j ≤ 1 ∨ (1 ≤ i ∧ j ≤ 3) ∨ (3 ≤ i ∧ j ≤ 15) ∨ 15 ≤ i) →
        (∀ v : Fin 32, v ∈ R a' b' c' d' → ¬ (i < (v : ℕ) ∧ (v : ℕ) ≤ j)) →
        (∀ v : Fin 32, v ∈ R a b c d ↔ v ∈ R a' b' c' d' ∨ (i < (v : ℕ) ∧ (v : ℕ) ≤ j)) →
        (u = true → (x :: l).sum ≤ a + b + c + d ∧
          Tiles (R a b c d) ((1 + a + b + c + d - (x :: l).sum) ::ₘ ((x :: l : List ℕ) : Multiset ℕ))) ∧
        (u = false → (x :: l).sum = 1 + a + b + c + d →
          Tiles (R a b c d) ((x :: l : List ℕ) : Multiset ℕ)) := by
      intro a' b' c' d' i j ha' hb' hc' hd' hsum hs' hij hj hl h1 h2
      obtain ⟨g1, g2⟩ := ih a' b' c' d' u ha' hb' hc' hd' hpos' hs'
      simp only [List.sum_cons]
      refine ⟨fun hu => ?_, fun hu hS => ?_⟩
      · obtain ⟨k1, k2⟩ := g1 hu
        refine ⟨by omega, ?_⟩
        have := tiles_seg i j x k2 hx hij hj hl h1 h2
        rw [Multiset.cons_swap, Multiset.cons_coe] at this
        have e : 1 + a + b + c + d - (x + l.sum) = 1 + a' + b' + c' + d' - l.sum := by omega
        rw [e]; exact this
      · have := tiles_seg i j x (g2 hu (by omega)) hx hij hj hl h1 h2
        rwa [Multiset.cons_coe] at this
    simp only [solve, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at hs
    rcases hs with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hu, hs⟩
    · refine leg a b c (d - x) (15 + (d - x)) (15 + d) ha hb hc (by omega) (by omega) hs
        (by omega) (by omega) (by omega) ?_ ?_ <;>
      · intro v; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · refine leg (a - x) b c d (3 + (a - x)) (3 + a) (by omega) hb hc hd (by omega) hs
        (by omega) (by omega) (by omega) ?_ ?_ <;>
      · intro v; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · refine leg a (b - x) c d (1 + (b - x)) (1 + b) ha (by omega) hc hd (by omega) hs
        (by omega) (by omega) (by omega) ?_ ?_ <;>
      · intro v; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · refine leg a b (c - x) d (c - x) c ha hb (by omega) hd (by omega) hs
        (by omega) (by omega) (by omega) ?_ ?_ <;>
      · intro v; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · refine ⟨fun h => by simp [hu] at h, fun _ hS => ?_⟩
      obtain ⟨-, k⟩ := (ih a b c d true ha hb hc hd hpos' hs).1 rfl
      simp only [List.sum_cons] at hS
      have e : 1 + a + b + c + d - l.sum = x := by omega
      rwa [e, Multiset.cons_coe] at k

/-- Runs `solve` on every partition of `r` into parts at most `m`, joined to `acc`. -/
def go : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, m, r, acc =>
    match r with
    | 0 => solve acc.reverse 12 2 1 16 false
    | r + 1 =>
      match m with
      | 0 => true
      | m + 1 => go f m (r + 1) acc &&
          (!(Nat.ble (m + 1) (r + 1)) || go f (m + 1) (r - m) ((m + 1) :: acc))

lemma go_sound : ∀ (f m r : ℕ) (acc : List ℕ), go f m r acc = true →
    ∀ s : Multiset ℕ, s.sum = r → (∀ x ∈ s, 0 < x ∧ x ≤ m) →
    ∃ l : List ℕ, (l : Multiset ℕ) = s + (acc : Multiset ℕ) ∧ solve l 12 2 1 16 false = true := by
  intro f
  induction f with
  | zero => intro m r acc h; simp [go] at h
  | succ f ih =>
    intro m r acc h s hs hx
    cases r with
    | zero =>
      have : s = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro x hxs
        have h1 := Multiset.le_sum_of_mem hxs
        have h2 := (hx x hxs).1
        omega
      subst this
      exact ⟨acc.reverse, by simp, by simpa [go] using h⟩
    | succ r =>
      cases m with
      | zero =>
        exfalso
        have : s = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro x hxs
          have := hx x hxs
          omega
        subst this
        simp at hs
      | succ m =>
        simp only [go, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        obtain ⟨h1, h2⟩ := h
        by_cases hm : m + 1 ∈ s
        · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hm
          simp only [Multiset.sum_cons] at hs
          have h3 : go f (m + 1) (r - m) ((m + 1) :: acc) = true := by
            rcases h2 with h2 | h2
            · exfalso
              have : Nat.ble (m + 1) (r + 1) = true := Nat.ble_eq.mpr (by omega)
              rw [this] at h2; simp at h2
            · exact h2
          obtain ⟨l, hl, hl'⟩ := ih _ _ _ h3 t (by omega) (fun x hxt => hx x (by simp [hxt]))
          refine ⟨l, ?_, hl'⟩
          rw [hl, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
        · refine ih _ _ _ h1 s hs (fun x hxs => ?_)
          have := hx x hxs
          have hne : x ≠ m + 1 := fun e => hm (e ▸ hxs)
          omega

set_option maxRecDepth 100000 in
lemma go_true : go 70 32 32 [] = true := by decide +kernel

lemma T_CPET : CPET T := by
  refine ⟨T_tree, fun μ => ?_⟩
  have hsum : μ.parts.sum = 32 := by rw [μ.parts_sum]; simp
  obtain ⟨l, hl, hs⟩ := go_sound _ _ _ _ go_true μ.parts hsum (fun x hx =>
    ⟨μ.parts_pos hx, hsum ▸ Multiset.le_sum_of_mem hx⟩)
  have hl' : (l : Multiset ℕ) = μ.parts := by simpa using hl
  have hpos : ∀ x ∈ l, 0 < x := fun x hx => μ.parts_pos (hl' ▸ (Multiset.mem_coe.mpr hx))
  have hsl : l.sum = 32 := by rw [← hsum, ← hl', Multiset.sum_coe]
  have h := (solve_sound l 12 2 1 16 false le_rfl le_rfl le_rfl le_rfl hpos hs).2 rfl (by omega)
  have hR : R 12 2 1 16 = univ := by decide +kernel
  rw [hR, hl'] at h
  exact h

lemma T_maxDegree : T.maxDegree = 4 := by decide +kernel

lemma T_one_leaf : ¬ ∃ v, T.degree v = 4 ∧ 2 ≤ #{w ∈ T.neighborFinset v | T.degree w = 1} := by
  decide +kernel

/-- The first question of Problem 4.6 has a negative answer: in the spider S(16,12,2,1) the only
vertex of degree 4 is adjacent to exactly one leaf. -/
theorem solution : ¬ Statement := by
  intro h
  exact T_one_leaf (h (Fin 32) T T_CPET T_maxDegree).1

end Swarm
