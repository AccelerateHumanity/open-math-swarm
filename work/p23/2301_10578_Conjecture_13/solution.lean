import Mathlib

/-!
Disproof of Conjecture 13 of M. Debski, J. Grytczuk, P. Naroski, M. Sleszynska-Nowak,
"Strongly proper connected coloring of graphs", arXiv:2301.10578.

Counterexample property: the colours can be labelled by residues mod 3 so that along the
sequence the labels go up by one at each step (equivalently, equal terms occur only at
positions that are congruent mod 3).  Graphs: many internally disjoint paths ("ears") of the
same length `L`, `3 ∤ L`, between two hubs.
-/

namespace Swarm

/-- An honest property of finite sequences of colours (colours are natural numbers):
(i) every nonempty block of a sequence with the property has the property;
(ii) if `S`, `T` have the property and use disjoint sets of colours, then `S ++ T` has it;
(iii) over some finite alphabet there are arbitrarily long sequences with the property. -/
structure Honest (P : List ℕ → Prop) : Prop where
  block : ∀ S B : List ℕ, P S → B ≠ [] → B <:+: S → P B
  concat : ∀ S T : List ℕ, P S → P T → List.Disjoint S T → P (S ++ T)
  long : ∃ A : Finset ℕ, ∀ n : ℕ, ∃ S : List ℕ, n ≤ S.length ∧ (∀ a ∈ S, a ∈ A) ∧ P S

/-- `G` is 2-connected: it has at least three vertices, is connected, and stays connected
after deleting any one vertex. -/
def TwoConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ x : V, (G.induce {y | y ≠ x}).Connected

/-- The edge colouring `c` makes `G` `P`-connected: any two distinct vertices are joined by a
path whose colour sequence, read from one of its two ends, satisfies `P`. -/
def PConnected {V : Type} (P : List ℕ → Prop) (G : SimpleGraph V) (c : Sym2 V → ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧
    (P (p.edges.map c) ∨ P (p.edges.map c).reverse)

/-- `P-c(G) ≤ t`: some edge colouring of `G` with at most `t` colours is `P`-connected. -/
def PcLe {V : Type} (P : List ℕ → Prop) (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ c : Sym2 V → ℕ, (c '' G.edgeSet).ncard ≤ t ∧ PConnected P G c

/-- Conjecture 13 of arXiv:2301.10578: "Let P be any honest property of sequences. Then there
exists a constant t(P) such that every 2-connected graph G satisfies P-c(G) ≤ t(P)." -/
def Statement : Prop :=
  ∀ P : List ℕ → Prop, Honest P → ∃ t : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), TwoConnected G → PcLe P G t

/-! ### The property -/

/-- Consecutive colours get consecutive labels mod 3. -/
def Up (φ : ℕ → ZMod 3) (l : List ℕ) : Prop := l.IsChain (fun a b => φ b = φ a + 1)

/-- The counterexample property. -/
def Q (l : List ℕ) : Prop := ∃ φ : ℕ → ZMod 3, Up φ l

theorem up_shift {φ : ℕ → ZMod 3} {l : List ℕ} (k : ZMod 3) (h : Up φ l) :
    Up (fun a => φ a + k) l := by
  unfold Up at *
  refine h.imp ?_
  intro a b hab
  simp only [hab]; ring

theorem up_congr {φ ψ : ℕ → ZMod 3} {l : List ℕ} (h : Up φ l) (e : ∀ a ∈ l, ψ a = φ a) :
    Up ψ l := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.isChain_singleton a
    | cons b l =>
      unfold Up at *
      rw [List.isChain_cons_cons] at *
      refine ⟨?_, ih h.2 (fun x hx => e x (List.mem_cons_of_mem _ hx))⟩
      rw [e a (by simp), e b (by simp)]; exact h.1

theorem Q_reverse {l : List ℕ} (h : Q l) : Q l.reverse := by
  obtain ⟨φ, h⟩ := h
  refine ⟨fun a => - φ a, ?_⟩
  unfold Up at *
  rw [List.isChain_reverse]
  refine h.imp ?_
  intro a b hab
  simp only [hab]; ring

theorem Q_honest : Honest Q := by
  refine ⟨?_, ?_, ?_⟩
  · rintro S B ⟨φ, h⟩ - hB
    exact ⟨φ, h.infix hB⟩
  · rintro S T ⟨φ, hS⟩ ⟨ψ, hT⟩ hd
    classical
    rcases S.eq_nil_or_concat with rfl | ⟨S', a, rfl⟩
    · exact ⟨ψ, by simpa using hT⟩
    rcases T with _ | ⟨b, T'⟩
    · exact ⟨φ, by simpa using hS⟩
    refine ⟨fun x => if x ∈ S' ++ [a] then φ x else ψ x + (φ a + 1 - ψ b), ?_⟩
    have hb : ∀ x ∈ b :: T', x ∉ S' ++ [a] := fun x hx hx' => hd (by simpa using hx') hx
    unfold Up
    rw [List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · exact up_congr (by simpa using hS) (fun x hx => by
        have : x ∈ S' ++ [a] := by simpa using hx
        simp only [this, ite_true])
    · exact up_congr (up_shift (φ a + 1 - ψ b) hT) (fun x hx => by
        simp only [hb x hx, ite_false])
    · intro x hx y hy
      have hx' : x = a := by simpa using hx.symm
      have hy' : y = b := by simpa using hy.symm
      subst hx' hy'
      have h1 := hb y (by simp)
      have h2 : x ∈ S' ++ [x] := by simp
      simp only [h1, h2, ite_true, ite_false]; ring
  · refine ⟨Finset.range 3, fun n => ⟨(List.range n).map (· % 3), by simp, ?_, ?_⟩⟩
    · intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨x, -, rfl⟩ := ha
      simp [Nat.mod_lt]
    · refine ⟨fun a => (a : ZMod 3), ?_⟩
      unfold Up
      rw [List.isChain_map, List.isChain_iff_getElem]
      intro i hi
      simp

/-- First colour labelled `k`, then labels go up by one. -/
def Good (φ : ℕ → ZMod 3) : ZMod 3 → List ℕ → Prop
  | _, [] => True
  | k, a :: l => φ a = k ∧ Good φ (k + 1) l

theorem good_of_up {φ : ℕ → ZMod 3} : ∀ {l : List ℕ}, Up φ l → ∃ k, Good φ k l
  | [], _ => ⟨0, trivial⟩
  | [a], _ => ⟨φ a, rfl, trivial⟩
  | a :: b :: l, h => by
    unfold Up at h
    rw [List.isChain_cons_cons] at h
    obtain ⟨k, hk⟩ := good_of_up (l := b :: l) h.2
    have : k = φ a + 1 := by rw [← hk.1, h.1]
    exact ⟨φ a, rfl, this ▸ hk⟩

/-! ### Theta graphs, abstractly -/

/-- `v e i` (`0 ≤ i ≤ L`) is the `i`-th vertex of ear `e`; all ears run from `s` to `t`. -/
structure Theta {V : Type} (G : SimpleGraph V) {N : ℕ} (L : ℕ) (v : Fin N → ℕ → V)
    (s t : V) : Prop where
  h0 : ∀ e, v e 0 = s
  hL : ∀ e, v e L = t
  inj : ∀ e f i j, 0 < i → i < L → j ≤ L → v e i = v f j → e = f ∧ i = j
  st : s ≠ t
  two : 2 ≤ L
  adj : ∀ e i, i < L → G.Adj (v e i) (v e (i + 1))
  nbr : ∀ e i y, 0 < i → i < L → G.Adj (v e i) y → y = v e (i - 1) ∨ y = v e (i + 1)
  nbrs : ∀ y, G.Adj s y → ∃ f, y = v f 1
  nbrt : ∀ y, G.Adj t y → ∃ f, y = v f (L - 1)
  surj : ∀ y, ∃ e i, i ≤ L ∧ y = v e i

variable {V : Type} {G : SimpleGraph V} {N L : ℕ} {v : Fin N → ℕ → V} {s t : V}

theorem Theta.symm (T : Theta G L v s t) : Theta G L (fun e i => v e (L - i)) t s := by
  have two := T.two
  refine ⟨fun e => by simpa using T.hL e, fun e => by simpa using T.h0 e, ?_, T.st.symm, T.two,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro e f i j h1 h2 h3 h
    have := T.inj e f (L - i) (L - j) (by omega) (by omega) (by omega) h
    exact ⟨this.1, by omega⟩
  · intro e i hi
    have := T.adj e (L - (i + 1)) (by omega)
    rw [show L - (i + 1) + 1 = L - i by omega] at this
    exact this.symm
  · intro e i y h1 h2 h
    have := T.nbr e (L - i) y (by omega) (by omega) h
    rw [show L - i - 1 = L - (i + 1) by omega, show L - i + 1 = L - (i - 1) by omega] at this
    exact this.symm
  · intro y h; exact T.nbrt y h
  · intro y h
    obtain ⟨f, hf⟩ := T.nbrs y h
    exact ⟨f, by simpa [show L - (L - 1) = 1 by omega] using hf⟩
  · intro y
    obtain ⟨e, i, hi, h⟩ := T.surj y
    exact ⟨e, L - i, by omega, by simpa [show L - (L - i) = i by omega] using h⟩

/-- A path that starts at an inner vertex of ear `e` and may not go up must run down to `s`. -/
theorem run_down (T : Theta G L v s t) (c : Sym2 V → ℕ) (φ : ℕ → ZMod 3) (e : Fin N) (y : V)
    (hy : ∀ j, 0 < j → j < L → y ≠ v e j) :
    ∀ (i : ℕ) (k : ZMod 3) (w : G.Walk (v e i) y), i < L → w.IsPath →
      v e (i + 1) ∉ w.support → Good φ k (w.edges.map c) →
      (∀ j, j < i → φ (c s(v e j, v e (j + 1))) = k + ((i - 1 - j : ℕ) : ZMod 3)) ∧
      ∃ w' : G.Walk s y, w'.IsPath ∧ w'.support ⊆ w.support ∧
        (∀ j, 0 < j → j ≤ i → v e j ∉ w'.support) ∧
        Good φ (k + (i : ZMod 3)) (w'.edges.map c) := by
  intro i
  induction i with
  | zero =>
    intro k w _ hw _ hg
    refine ⟨fun j hj => by omega, w.copy (T.h0 e) rfl, by simpa using hw, by simp,
      fun j h1 h2 => by omega, ?_⟩
    simpa using hg
  | succ i ih =>
    intro k w hi hw hn hg
    cases w with
    | nil => exact absurd rfl (hy (i + 1) (by omega) hi)
    | @cons _ b _ hab w =>
      rcases T.nbr e (i + 1) b (by omega) hi hab with rfl | rfl
      · simp only [Nat.add_sub_cancel] at *
        rw [SimpleGraph.Walk.cons_isPath_iff] at hw
        simp only [SimpleGraph.Walk.edges_cons, List.map_cons, Good] at hg
        obtain ⟨h1, w', h2, h3, h5, h4⟩ := ih (k + 1) w (by omega) hw.1 hw.2 hg.2
        refine ⟨?_, w', h2, ?_, ?_, ?_⟩
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · rw [h1 j h, show i - j = (i - 1 - j) + 1 by omega]; push_cast; ring
          · have h6 := hg.1
            simp only [Nat.add_sub_cancel] at h6
            rw [Sym2.eq_swap, h6]; simp
        · intro x hx
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (h3 hx)
        · intro j hj1 hj2
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj2) with h | rfl
          · exact h5 j hj1 (by omega)
          · exact fun hx => hw.2 (h3 hx)
        · have : k + ((i + 1 : ℕ) : ZMod 3) = k + 1 + (i : ZMod 3) := by push_cast; ring
          rw [this]; exact h4
      · exact absurd (by simp) hn

/-- Mirror image of `run_down`. -/
theorem run_up (T : Theta G L v s t) (c : Sym2 V → ℕ) (φ : ℕ → ZMod 3) (e : Fin N) (y : V)
    (hy : ∀ j, 0 < j → j < L → y ≠ v e j) (i : ℕ) (k : ZMod 3) (w : G.Walk (v e i) y)
    (h0 : 0 < i) (hi : i ≤ L) (hw : w.IsPath) (hn : v e (i - 1) ∉ w.support)
    (hg : Good φ k (w.edges.map c)) :
      (∀ j, i ≤ j → j < L → φ (c s(v e j, v e (j + 1))) = k + ((j - i : ℕ) : ZMod 3)) ∧
      ∃ w' : G.Walk t y, w'.IsPath ∧ w'.support ⊆ w.support ∧
        Good φ (k + ((L - i : ℕ) : ZMod 3)) (w'.edges.map c) := by
  have key := run_down T.symm c φ e y (fun j h1 h2 => hy (L - j) (by omega) (by omega)) (L - i) k
    (w.copy (by congr 1; omega) rfl) (by omega) (by simpa using hw)
    (by simpa [show L - (L - i + 1) = i - 1 by omega] using hn) (by simpa using hg)
  obtain ⟨h1, w', h2, h3, -, h4⟩ := key
  refine ⟨?_, w', h2, by simpa using h3, h4⟩
  intro j hj hjL
  have := h1 (L - 1 - j) (by omega)
  rw [show L - (L - 1 - j) = j + 1 by omega, show L - (L - 1 - j + 1) = j by omega,
    show L - i - 1 - (L - 1 - j) = j - i by omega, Sym2.eq_swap] at this
  exact this

/-- A path inside ear `f` that runs down from position `i` to its end at position `p`. -/
theorem run_in (T : Theta G L v s t) (c : Sym2 V → ℕ) (φ : ℕ → ZMod 3) (f : Fin N) (p : ℕ)
    (hp : 0 < p) :
    ∀ (i : ℕ) (k : ZMod 3) (y : V) (w : G.Walk (v f i) y), y = v f p → p ≤ i → i < L → w.IsPath →
      v f (i + 1) ∉ w.support → Good φ k (w.edges.map c) →
      ∀ j, p ≤ j → j < i → φ (c s(v f j, v f (j + 1))) = k + ((i - 1 - j : ℕ) : ZMod 3) := by
  intro i
  induction i with
  | zero => intro k y w hy h; omega
  | succ i ih =>
    intro k y w hy hpi hi hw hn hg j hj hji
    have hne : v f (i + 1) ≠ v f p := fun h => by
      have := (T.inj f f (i + 1) p (by omega) hi (by omega) h).2
      omega
    cases w with
    | nil => exact absurd hy hne
    | @cons _ b _ hab w =>
      rcases T.nbr f (i + 1) b (by omega) hi hab with rfl | rfl
      · simp only [Nat.add_sub_cancel] at *
        rw [SimpleGraph.Walk.cons_isPath_iff] at hw
        simp only [SimpleGraph.Walk.edges_cons, List.map_cons, Good] at hg
        rcases Nat.lt_succ_iff_lt_or_eq.mp hji with h | rfl
        · rw [ih (k + 1) y w hy (by omega) (by omega) hw.1 hw.2 hg.2 j hj h,
            show i - j = (i - 1 - j) + 1 by omega]
          push_cast; ring
        · have h6 := hg.1
          simp only [Nat.add_sub_cancel] at h6
          rw [Sym2.eq_swap, h6]; simp
      · exact absurd (by simp) hn

/-- Paths between twin vertices of two equally coloured ears, leaving the first ear through
`s`: the labels are determined up to a constant. -/
theorem twin_down (T : Theta G L v s t) (c : Sym2 V → ℕ) (φ : ℕ → ZMod 3) (e f : Fin N)
    (hef : e ≠ f) (p : ℕ) (hp : 0 < p) (hpL : p < L)
    (hc : ∀ j, j < L → c s(v e j, v e (j + 1)) = c s(v f j, v f (j + 1)))
    (k : ZMod 3) (hab : G.Adj (v e p) (v e (p - 1))) (w : G.Walk (v e (p - 1)) (v f p))
    (hw : w.IsPath) (hn : v e p ∉ w.support) (h0 : φ (c s(v e p, v e (p - 1))) = k)
    (hg : Good φ (k + 1) (w.edges.map c)) :
    ∃ K : ZMod 3, (∀ j, j < p → φ (c s(v e j, v e (j + 1))) = K - j) ∧
      (∀ j, p ≤ j → j < L → φ (c s(v e j, v e (j + 1))) = K - j + 2 * L) := by
  have hy : ∀ g : Fin N, g ≠ f → ∀ j, 0 < j → j < L → v f p ≠ v g j := fun g hgf j _ h2 h =>
    hgf (T.inj f g p j hp hpL h2.le h).1.symm
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  obtain ⟨h1, w', h2, h3, h5, h4⟩ :=
    run_down T c φ e (v f (q + 1)) (hy e hef) q (k + 1) w (by omega) hw hn hg
  have hlow : ∀ j, j < q + 1 → φ (c s(v e j, v e (j + 1))) = k + q - j := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [h1 j h]
      have : ((q - 1 - j : ℕ) : ZMod 3) = q - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [this]; ring
    · rw [Sym2.eq_swap, h0]; ring
  refine ⟨k + q, hlow, ?_⟩
  -- the path from `s`
  cases w' with
  | nil =>
    exact absurd ((T.h0 f).symm ▸ rfl : v f (q + 1) = v f 0) (fun h => by
      have := (T.inj f f (q + 1) 0 hp hpL (by omega) h).2
      omega)
  | @cons _ b _ hsb w2 =>
    obtain ⟨g, rfl⟩ := T.nbrs b hsb
    rw [SimpleGraph.Walk.cons_isPath_iff] at h2
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, Good] at h4
    have hge : g ≠ e := by
      rintro rfl
      by_cases hq : q = 0
      · subst hq
        exact hn (h3 (by simp))
      · exact h5 1 (by omega) (by omega) (by simp)
    have hgf : g ≠ f := by
      rintro rfl
      have a1 := hlow 0 (by omega)
      have a2 := h4.1
      rw [hc 0 (by omega), T.h0] at a1
      rw [zero_add] at a1
      rw [a1] at a2
      have : (0 : ZMod 3) = 1 := by
        push_cast at a2
        linear_combination a2
      exact absurd this (by decide)
    obtain ⟨-, w3, h6, h7, h8⟩ := run_up T c φ g (v f (q + 1)) (hy g hgf) 1 _ w2 (by omega)
      (by omega) h2.1 (by simpa [T.h0] using h2.2) h4.2
    have hs3 : s ∉ w3.support := fun h => h2.2 (h7 h)
    cases w3 with
    | nil =>
      exact absurd ((T.hL f).symm ▸ rfl : v f (q + 1) = v f L) (fun h => by
        have := (T.inj f f (q + 1) L hp hpL le_rfl h).2
        omega)
    | @cons _ b _ htb w4 =>
      obtain ⟨g', rfl⟩ := T.nbrt b htb
      rw [SimpleGraph.Walk.cons_isPath_iff] at h6
      simp only [SimpleGraph.Walk.edges_cons, List.map_cons, Good] at h8
      by_cases hgf' : g' = f
      · subst hgf'
        have two := T.two
        have h9 := run_in T c φ g' (q + 1) hp (L - 1) _ _ w4 rfl (by omega) (by omega) h6.1
          (by simpa [show L - 1 + 1 = L by omega, T.hL] using h6.2) h8.2
        have hL1 : ((L - 1 : ℕ) : ZMod 3) = L - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        intro j hj hjL
        rw [hc j hjL]
        rcases Nat.lt_or_ge j (L - 1) with h | h
        · rw [h9 j hj h]
          have : ((L - 1 - 1 - j : ℕ) : ZMod 3) = L - 1 - 1 - j := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          rw [this, hL1]; ring
        · have hj' : j = L - 1 := by omega
          have a1 := h8.1
          rw [← T.hL g', Sym2.eq_swap] at a1
          subst hj'
          rw [show L - 1 + 1 = L by omega, a1, hL1]; ring
      · exfalso
        have two := T.two
        obtain ⟨-, w5, -, h9, -, -⟩ := run_down T c φ g' (v f (q + 1)) (hy g' hgf') (L - 1) _ w4
          (by omega) h6.1 (by simpa [show L - 1 + 1 = L by omega, T.hL] using h6.2) h8.2
        apply hs3
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr (h9 w5.start_mem_support)

/-- Paths between twin vertices of two equally coloured ears. -/
theorem twin (T : Theta G L v s t) (c : Sym2 V → ℕ) (e f : Fin N)
    (hef : e ≠ f) (p : ℕ) (hp : 0 < p) (hpL : p < L)
    (hc : ∀ j, j < L → c s(v e j, v e (j + 1)) = c s(v f j, v f (j + 1)))
    (z : V) (hz : z = v f p) (w : G.Walk (v e p) z) (hw : w.IsPath) (hQ : Q (w.edges.map c)) :
    ∃ (φ : ℕ → ZMod 3) (K ε : ZMod 3), (ε = 1 ∨ ε = -1) ∧
      (∀ j, j < p → φ (c s(v e j, v e (j + 1))) = K + ε * j) ∧
      (∀ j, p ≤ j → j < L → φ (c s(v e j, v e (j + 1))) = K + ε * j - ε * (2 * L)) := by
  obtain ⟨φ, hφ⟩ := hQ
  obtain ⟨k, hk⟩ := good_of_up hφ
  refine ⟨φ, ?_⟩
  cases w with
  | nil => exact absurd (T.inj e f p p hp hpL hpL.le hz).1 hef
  | @cons _ b _ hab w =>
    subst hz
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, Good] at hk
    rcases T.nbr e p b hp hpL hab with rfl | rfl
    · obtain ⟨K, h1, h2⟩ := twin_down T c φ e f hef p hp hpL hc k hab w hw.1 hw.2 hk.1 hk.2
      refine ⟨K, -1, Or.inr rfl, fun j hj => ?_, fun j hj hjL => ?_⟩
      · rw [h1 j hj]; ring
      · rw [h2 j hj hjL]; ring
    · have e1 : L - (L - p) = p := by omega
      have e2 : L - (L - p - 1) = p + 1 := by omega
      obtain ⟨K, h1, h2⟩ := twin_down T.symm c φ e f hef (L - p) (by omega) (by omega)
        (fun j hj => by
          have := hc (L - (j + 1)) (by omega)
          rw [show L - (j + 1) + 1 = L - j by omega] at this
          simpa only [Sym2.eq_swap] using this) k
        (by simpa only [e1, e2] using hab) (w.copy (by simp only [e2]) (by simp only [e1]))
        (by simpa using hw.1) (by simpa [e1] using hw.2)
        (by simpa only [e1, e2] using hk.1) (by simpa using hk.2)
      have cst : ∀ j, j < L → ((L - 1 - j : ℕ) : ZMod 3) = L - 1 - j := fun j hj => by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      refine ⟨K + L + 1, 1, Or.inl rfl, fun j hj => ?_, fun j hj hjL => ?_⟩
      · have := h2 (L - 1 - j) (by omega) (by omega)
        rw [show L - (L - 1 - j) = j + 1 by omega, show L - (L - 1 - j + 1) = j by omega,
          Sym2.eq_swap, cst j (by omega)] at this
        rw [this]; ring
      · have := h1 (L - 1 - j) (by omega)
        rw [show L - (L - 1 - j) = j + 1 by omega, show L - (L - 1 - j + 1) = j by omega,
          Sym2.eq_swap, cst j (by omega)] at this
        rw [this]; ring

/-- Two equally coloured ears are impossible when `3 ∤ L` and an ear repeats a colour. -/
theorem no_twins (T : Theta G L v s t) (c : Sym2 V → ℕ) (hP : PConnected Q G c) (hL : ¬ 3 ∣ L)
    (e f : Fin N) (hef : e ≠ f)
    (hc : ∀ j, j < L → c s(v e j, v e (j + 1)) = c s(v f j, v f (j + 1)))
    (i j : ℕ) (hij : i < j) (hj : j + 1 < L)
    (hr : c s(v e i, v e (i + 1)) = c s(v e j, v e (j + 1))) : False := by
  have key : ∀ p, 0 < p → p < L → ∃ (φ : ℕ → ZMod 3) (K ε : ZMod 3), (ε = 1 ∨ ε = -1) ∧
      (∀ j, j < p → φ (c s(v e j, v e (j + 1))) = K + ε * j) ∧
      (∀ j, p ≤ j → j < L →
        φ (c s(v e j, v e (j + 1))) = K + ε * j - ε * (2 * L)) := fun p hp hpL => by
    obtain ⟨w, hw, hQ⟩ := hP (v e p) (v f p) (fun h => hef (T.inj e f p p hp hpL hpL.le h).1)
    have hQ' : Q (w.edges.map c) := by
      rcases hQ with h | h
      · exact h
      · simpa using Q_reverse h
    exact twin T c e f hef p hp hpL hc _ rfl w hw hQ'
  obtain ⟨φ, K, ε, hε, h1, -⟩ := key (j + 1) (by omega) hj
  obtain ⟨φ', K', ε', hε', h1', h2'⟩ := key j (by omega) (by omega)
  have a1 : (i : ZMod 3) = j := by
    have := h1 i (by omega)
    rw [hr, h1 j (by omega)] at this
    rcases hε with rfl | rfl
    · linear_combination -this
    · linear_combination this
  have a2 : (L : ZMod 3) = 0 := by
    have := h1' i hij
    rw [hr, h2' j le_rfl (by omega), a1] at this
    have h3 : (3 : ZMod 3) = 0 := by decide
    rcases hε' with rfl | rfl
    · linear_combination this + (L : ZMod 3) * h3
    · linear_combination -this + (L : ZMod 3) * h3
  exact hL ((ZMod.natCast_eq_zero_iff L 3).mp a2)

/-! ### Theta graphs are 2-connected -/

theorem seg (T : Theta G L v s t) (x : V) (e : Fin N) (a : ℕ) :
    ∀ b, a ≤ b → b ≤ L → (h : ∀ j, a ≤ j → j ≤ b → v e j ≠ x) → ∀ (ha : v e a ≠ x)
      (hb : v e b ≠ x),
      (G.induce {y | y ≠ x}).Reachable ⟨v e a, ha⟩ ⟨v e b, hb⟩ := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _ _ _ _; exact SimpleGraph.Reachable.refl _
  | succ b hab ih =>
    intro hb h ha hb'
    have hbx := h b hab (by omega)
    refine (ih (by omega) (fun j h1 h2 => h j h1 (by omega)) ha hbx).trans ?_
    apply SimpleGraph.Adj.reachable
    exact T.adj e b (by omega)

theorem theta_twoConnected [Fintype V] (T : Theta G L v s t) (hN : 2 ≤ N) (hL : 3 ≤ L) :
    TwoConnected G := by
  have e0 : Fin N := ⟨0, by omega⟩
  have other : ∀ e : Fin N, ∃ f : Fin N, f ≠ e := fun e => by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    exact exists_ne e
  have del : ∀ x : V, (G.induce {y | y ≠ x}).Connected := by
    intro x
    -- it is enough to find one vertex reachable from all others
    suffices H : ∃ r : {y | y ≠ x}, ∀ y, (G.induce {y | y ≠ x}).Reachable y r by
      obtain ⟨r, hr⟩ := H
      have : Nonempty {y | y ≠ x} := ⟨r⟩
      exact ⟨fun a b => (hr a).trans (hr b).symm⟩
    by_cases hs : s = x
    · have ht : t ≠ x := fun h => T.st (hs.trans h.symm)
      refine ⟨⟨t, ht⟩, ?_⟩
      rintro ⟨y, hy⟩
      obtain ⟨e, i, hi, rfl⟩ := T.surj y
      have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h => hy (by rw [h, T.h0, hs]))
      have := seg T x e i L hi le_rfl (fun j h1 h2 h => by
        rcases Nat.lt_or_ge j L with h3 | h3
        · have := (T.inj e e j 0 (by omega) h3 (by omega) (by rw [h, T.h0, hs])).2
          omega
        · rw [show j = L by omega, T.hL] at h
          exact ht h) hy (by rw [T.hL]; exact ht)
      simpa only [T.hL] using this
    · refine ⟨⟨s, hs⟩, ?_⟩
      have down : ∀ (e : Fin N) (i : ℕ) (hy : v e i ≠ x), i ≤ L → (∀ j, j ≤ i → v e j ≠ x) →
          (G.induce {y | y ≠ x}).Reachable ⟨v e i, hy⟩ ⟨s, hs⟩ := by
        intro e i hy hi h
        have := (seg T x e 0 i (by omega) hi (fun j _ h2 => h j h2) (h 0 (by omega)) hy).symm
        simpa only [T.h0] using this
      rintro ⟨y, hy⟩
      obtain ⟨e, i, hi, rfl⟩ := T.surj y
      by_cases hd : ∀ j, j ≤ i → v e j ≠ x
      · exact down e i hy hi hd
      push Not at hd
      obtain ⟨m, hm, hmx⟩ := hd
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hs (by rw [← hmx, h, T.h0]))
      have hmi : m < i := lt_of_le_of_ne hm (fun h => hy (by rw [← h, hmx]))
      have hmL : m < L := by omega
      have uniq : ∀ g j, j ≤ L → v g j = x → g = e ∧ j = m := fun g j hj h => by
        have := T.inj e g m j hm0 hmL hj (hmx.trans h.symm)
        exact ⟨this.1.symm, this.2.symm⟩
      have htx : v e L ≠ x := fun h => by have := (uniq e L le_rfl h).2; omega
      have r1 := seg T x e i L hi le_rfl (fun j h1 h2 h => by
        have := (uniq e j h2 h).2; omega) hy htx
      obtain ⟨f, hf⟩ := other e
      have htf : v f L ≠ x := fun h => hf (uniq f L le_rfl h).1
      have r2 := down f L htf le_rfl (fun j hj h => hf (uniq f j hj h).1)
      refine r1.trans ?_
      have : (⟨v e L, htx⟩ : {y | y ≠ x}) = ⟨v f L, htf⟩ := by
        apply Subtype.ext; simp only [T.hL]
      rw [this]; exact r2
  refine ⟨?_, ?_, del⟩
  · have hinj : Function.Injective (fun i : Fin 3 => v e0 i) := by
      intro i j h
      have hi := i.2
      have hj := j.2
      simp only at h
      apply Fin.ext
      by_cases h0 : (i : ℕ) = 0
      · by_cases h1 : (j : ℕ) = 0
        · omega
        · exact (T.inj e0 e0 j i (by omega) (by omega) (by omega) h.symm).2.symm
      · exact (T.inj e0 e0 i j (by omega) (by omega) (by omega) h).2
    simpa using Fintype.card_le_of_injective _ hinj
  · have : Nonempty V := ⟨s⟩
    refine ⟨fun a b => ?_⟩
    -- delete a vertex different from `a` and `b`
    obtain ⟨x, hxa, hxb⟩ : ∃ x, a ≠ x ∧ b ≠ x := by
      by_contra hcon
      push Not at hcon
      have hd : ∀ i j, 0 < i → i < L → j ≤ L → i ≠ j → v e0 i ≠ v e0 j :=
        fun i j h1 h2 h3 h4 h => h4 (T.inj e0 e0 i j h1 h2 h3 h).2
      have d1 := hd 1 0 (by omega) (by omega) (by omega) (by omega)
      have d2 := hd 2 0 (by omega) (by omega) (by omega) (by omega)
      have d3 := hd 1 2 (by omega) (by omega) (by omega) (by omega)
      have c0 := hcon (v e0 0)
      have c1 := hcon (v e0 1)
      have c2 := hcon (v e0 2)
      by_cases h0 : a = v e0 0 <;> by_cases h1 : a = v e0 1 <;> by_cases h2 : a = v e0 2 <;>
        grind
    have := (del x).preconnected ⟨a, hxa⟩ ⟨b, hxb⟩
    exact this.map (SimpleGraph.Embedding.induce _).toHom

/-! ### A concrete theta graph -/

/-- Vertices: two hubs and `L - 1` inner vertices on each of `N` ears. -/
abbrev TV (N L : ℕ) : Type := Bool ⊕ (Fin N × Fin (L - 1))

/-- The `i`-th vertex of ear `e`. -/
def tv (N L : ℕ) (e : Fin N) (i : ℕ) : TV N L :=
  if i = 0 then Sum.inl false else
    if h : i - 1 < L - 1 then Sum.inr (e, ⟨i - 1, h⟩) else Sum.inl true

/-- The theta graph with `N` ears of length `L`. -/
def TG (N L : ℕ) : SimpleGraph (TV N L) where
  Adj x y := x ≠ y ∧ ∃ e i, i < L ∧
    ((x = tv N L e i ∧ y = tv N L e (i + 1)) ∨ (y = tv N L e i ∧ x = tv N L e (i + 1)))
  symm := ⟨fun x y ⟨h, e, i, hi, h'⟩ => ⟨h.symm, e, i, hi, h'.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem tv_inj (N L : ℕ) (e f : Fin N) (i j : ℕ) (h0 : 0 < i) (h1 : i < L) (h2 : j ≤ L)
    (h : tv N L e i = tv N L f j) : e = f ∧ i = j := by
  unfold tv at h
  rw [ite_eq_right (by omega), dite_eq_left (by omega)] at h
  split_ifs at h with h3 h4
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by omega⟩

theorem tg_theta (N L : ℕ) (hN : 0 < N) (hL : 2 ≤ L) :
    Theta (TG N L) L (tv N L) (Sum.inl false) (Sum.inl true) := by
  have h0 : ∀ e, tv N L e 0 = Sum.inl false := fun e => by simp [tv]
  have h1 : ∀ e, tv N L e L = Sum.inl true := fun e => by
    unfold tv; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
  have inj := tv_inj N L
  have ne : (Sum.inl false : TV N L) ≠ Sum.inl true := by simp
  have ne' : ∀ e f i, 0 < i → i < L → tv N L e i ≠ tv N L f 0 := fun e f i a b h => by
    have := (inj e f i 0 a b (by omega) h).2; omega
  have ne'' : ∀ e f i, 0 < i → i < L → tv N L e i ≠ tv N L f L := fun e f i a b h => by
    have := (inj e f i L a b le_rfl h).2; omega
  refine ⟨h0, h1, inj, ne, hL, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i hi
    refine ⟨fun h => ?_, e, i, hi, Or.inl ⟨rfl, rfl⟩⟩
    by_cases hi0 : i = 0
    · subst hi0
      have := (inj e e (0 + 1) 0 (by omega) (by omega) (by omega) h.symm).2
      omega
    · have := (inj e e i (i + 1) (by omega) hi (by omega) h).2
      omega
  · rintro e i y hi hiL ⟨-, f, j, hj, ⟨h, rfl⟩ | ⟨rfl, h⟩⟩
    · obtain ⟨rfl, rfl⟩ := inj e f i j hi hiL (by omega) h
      exact Or.inr rfl
    · obtain ⟨rfl, rfl⟩ := inj e f i (j + 1) hi hiL (by omega) h
      exact Or.inl rfl
  · rintro y ⟨-, f, j, hj, ⟨h, rfl⟩ | ⟨rfl, h⟩⟩
    · by_cases hj0 : j = 0
      · subst hj0; exact ⟨f, rfl⟩
      · exact absurd ((h0 f).trans h).symm (ne' f f j (by omega) hj)
    · exfalso
      by_cases hj0 : j + 1 = L
      · rw [hj0, h1] at h; exact ne h
      · exact absurd ((h0 f).trans h).symm (ne' f f (j + 1) (by omega) (by omega))
  · rintro y ⟨-, f, j, hj, ⟨h, rfl⟩ | ⟨rfl, h⟩⟩
    · exfalso
      by_cases hj0 : j = 0
      · rw [hj0, h0] at h; exact ne h.symm
      · exact absurd ((h1 f).trans h).symm (ne'' f f j (by omega) hj)
    · by_cases hj0 : j + 1 = L
      · exact ⟨f, by rw [← hj0]; simp⟩
      · exact absurd ((h1 f).trans h).symm (ne'' f f (j + 1) (by omega) (by omega))
  · rintro ((_ | _) | ⟨e, i⟩)
    · exact ⟨⟨0, hN⟩, 0, by omega, (h0 _).symm⟩
    · exact ⟨⟨0, hN⟩, L, le_rfl, (h1 _).symm⟩
    · have := i.2
      refine ⟨e, i + 1, by omega, ?_⟩
      unfold tv
      rw [ite_eq_right (by omega), dite_eq_left (by omega)]
      simp

/-- Conjecture 13 of arXiv:2301.10578 is false. -/
theorem solution : ¬ Statement := by
  intro H
  obtain ⟨t, ht⟩ := H Q Q_honest
  classical
  set L := 3 * t + 4 with hLdef
  set N := t ^ L + 2 with hNdef
  have T := tg_theta N L (by omega) (by omega)
  obtain ⟨c, hc, hP⟩ := ht (TV N L) (TG N L) (theta_twoConnected T (by omega) (by omega))
  have hfin : (c '' (TG N L).edgeSet).Finite := (Set.toFinite _).image c
  set C : Finset ℕ := hfin.toFinset with hC
  have hCt : C.card ≤ t := by rwa [Set.ncard_eq_toFinset_card _ hfin] at hc
  have hmem : ∀ e i, i < L → c s(tv N L e i, tv N L e (i + 1)) ∈ C := fun e i hi => by
    rw [hC, Set.Finite.mem_toFinset]
    exact ⟨_, (SimpleGraph.mem_edgeSet _).mpr (T.adj e i hi), rfl⟩
  -- two ears with the same colour word
  let W : Fin N → (Fin L → C) := fun e i => ⟨_, hmem e i i.2⟩
  obtain ⟨e, f, hef, hW⟩ : ∃ e f, e ≠ f ∧ W e = W f := by
    apply Fintype.exists_ne_map_eq_of_card_lt
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    calc C.card ^ L ≤ t ^ L := Nat.pow_le_pow_left hCt L
      _ < N := by omega
  have hsame : ∀ j, j < L → c s(tv N L e j, tv N L e (j + 1)) = c s(tv N L f j, tv N L f (j + 1)) :=
    fun j hj => congrArg Subtype.val (congrFun hW ⟨j, hj⟩)
  -- a repeated colour on the ear
  let R : Fin (t + 1) → C := fun i => ⟨_, hmem e i (by have := i.2; omega)⟩
  obtain ⟨i, j, hij, hR⟩ : ∃ i j, i ≠ j ∧ R i = R j := by
    apply Fintype.exists_ne_map_eq_of_card_lt
    simp only [Fintype.card_coe, Fintype.card_fin]
    omega
  have hR' := congrArg Subtype.val hR
  have hi := i.2
  have hj := j.2
  have h3 : ¬ 3 ∣ L := by omega
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
  · exact no_twins T c hP h3 e f hef hsame i j h (by omega) hR'
  · exact no_twins T c hP h3 e f hef hsame j i h (by omega) hR'.symm

end Swarm
