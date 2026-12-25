import Mathlib

namespace Swarm

/-!
# The maximum size of a graph with mobile general position number two

Conjecture 3.4 of E. Shallcross, J. Tuite, A. Evans, A. Krishnakumar, S. Boshar,
"Solution to some conjectures on mobile position problems", arXiv:2507.16622.

`T(n,3)` is Mathlib's `SimpleGraph.turanGraph n 3`. The paper writes `n ≥ 3`, but for `n = 3` the
graph `T(3,3) = K₃` has mobile general position number `3` (`mob_turanGraph_three` below), so the
statement is meant, and proved here, for `n ≥ 4`.
-/

open Finset

section Defs

variable {V : Type*} [DecidableEq V]

/-- `S` is a general position set of `G`: no shortest path of `G` passes through more than two
vertices of `S`. (A walk whose length is the distance of its ends is the same as a shortest path;
vertices in different components are joined by no walk.) -/
def IsGenPos (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.length = G.dist u v → (S.filter (· ∈ p.support)).card ≤ 2

/-- A legal move: `S` and `S'` are general position sets and `S'` arises from `S` by moving one robot
from a vertex `u ∈ S` to an adjacent vertex `u' ∉ S`. -/
def LegalMove (G : SimpleGraph V) (S S' : Finset V) : Prop :=
  IsGenPos G S ∧ IsGenPos G S' ∧ ∃ u ∈ S, ∃ u', u' ∉ S ∧ G.Adj u u' ∧ S' = insert u' (S.erase u)

/-- `S` is a mobile general position set: it is in general position and there is a sequence of legal
moves `S = S₀, S₁, …, S_m` such that every vertex of `G` belongs to some `S_i`. -/
def IsMobile (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsGenPos G S ∧ ∃ l : List (Finset V), List.IsChain (LegalMove G) (S :: l) ∧
    ∀ v : V, ∃ S' ∈ S :: l, v ∈ S'

/-- The mobile general position number: the largest order of a mobile general position set. -/
noncomputable def mob (G : SimpleGraph V) : ℕ := sSup {k | ∃ S : Finset V, S.card = k ∧ IsMobile G S}

end Defs

/-- **Conjecture 3.4 of arXiv:2507.16622** (for `n ≥ 4`; the case `n = 3` of the printed statement
fails since `T(3,3) = K₃` has mobile general position number `3`): `T(n,3)` is the unique graph with
order `n`, mobile general position number two and maximum size. That is, `T(n,3)` has mobile general
position number two, every graph of order `n` with mobile general position number two has at most as
many edges as `T(n,3)`, and if it has equally many, then it is isomorphic to `T(n,3)`. -/
def Statement : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    mob (SimpleGraph.turanGraph n 3) = 2 ∧
    ∀ G : SimpleGraph (Fin n), mob G = 2 →
      G.edgeSet.ncard ≤ (SimpleGraph.turanGraph n 3).edgeSet.ncard ∧
      (G.edgeSet.ncard = (SimpleGraph.turanGraph n 3).edgeSet.ncard →
        Nonempty (G ≃g SimpleGraph.turanGraph n 3))

section Local

variable {V : Type*} {G : SimpleGraph V}

/-- Abstract bookkeeping: `T x y z` means that three robots can reach the configuration `{x,y,z}`
from the start, and `v` is a vertex that no reachable configuration contains. -/
structure Sys (G : SimpleGraph V) (v : V) (T : V → V → V → Prop) : Prop where
  sw1 : ∀ {x y z}, T x y z → T y x z
  sw2 : ∀ {x y z}, T x y z → T x z y
  step : ∀ {x y z x'}, T x y z → G.Adj x x' → 1 ≤ G.dist y x' → 1 ≤ G.dist z x' →
    G.dist y x' + G.dist z x' ≠ G.dist y z → G.dist y x' + G.dist y z ≠ G.dist z x' →
    G.dist z x' + G.dist y z ≠ G.dist y x' → T x' y z
  nv : ∀ {x y z}, T x y z → x ≠ v

/-- Four pairwise adjacent vertices, three of which are a reachable configuration. -/
structure Good (G : SimpleGraph V) (T : V → V → V → Prop) (a b c d : V) : Prop where
  ab : G.Adj a b
  ac : G.Adj a c
  ad : G.Adj a d
  bc : G.Adj b c
  bd : G.Adj b d
  cd : G.Adj c d
  t : T a b c

theorem d1 {x y : V} (h : G.Adj x y) : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h

variable {v : V} {T : V → V → V → Prop}

theorem Good.s1 {a b c d : V} (S : Sys G v T) (h : Good G T a b c d) : Good G T b a c d :=
  ⟨h.ab.symm, h.bc, h.bd, h.ac, h.ad, h.cd, S.sw1 h.t⟩
theorem Good.s2 {a b c d : V} (S : Sys G v T) (h : Good G T a b c d) : Good G T a c b d :=
  ⟨h.ac, h.ab, h.ad, h.bc.symm, h.cd, h.bd, S.sw2 h.t⟩
theorem Good.s3 {a b c d : V} (S : Sys G v T) (h : Good G T a b c d) : Good G T a b d c := by
  refine ⟨h.ab, h.ad, h.ac, h.bd, h.bc, h.cd.symm, ?_⟩
  have h1 : T c a b := S.sw1 (S.sw2 h.t)
  have h2 : T d a b := S.step h1 h.cd (by rw [d1 h.ad]) (by rw [d1 h.bd])
    (by rw [d1 h.ad, d1 h.bd, d1 h.ab]; omega) (by rw [d1 h.ad, d1 h.bd, d1 h.ab]; omega)
    (by rw [d1 h.ad, d1 h.bd, d1 h.ab]; omega)
  exact S.sw2 (S.sw1 h2)

/-- replace the last vertex of the clique by another common neighbour. -/
theorem Good.repl {a b c d x : V} (h : Good G T a b c d) (ha : G.Adj x a) (hb : G.Adj x b)
    (hc : G.Adj x c) : Good G T a b c x :=
  ⟨h.ab, h.ac, ha.symm, h.bc, hb.symm, hc.symm, h.t⟩

/-- Consecutive vertices of `P 0, …, P r` are adjacent. -/
def Pth (G : SimpleGraph V) (P : ℕ → V) (r : ℕ) : Prop := ∀ i < r, G.Adj (P i) (P (i + 1))

/-- `w` is at distance `i+1` from `P i` before `j` and at distance `i` from `j` on. -/
def J (G : SimpleGraph V) (P : ℕ → V) (r : ℕ) (w : V) (j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ r + 1 ∧ ∀ i ≤ r, (i < j → G.dist w (P i) = i + 1) ∧ (j ≤ i → G.dist w (P i) = i)

theorem pth_dist (hc : G.Connected) {P : ℕ → V} {r : ℕ} (hP : Pth G P r) (w : V) (i k : ℕ)
    (h : i + k ≤ r) : G.dist w (P (i + k)) ≤ G.dist w (P i) + k ∧
      G.dist w (P i) ≤ G.dist w (P (i + k)) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (by omega)
    have ha := hP (i + k) (by omega)
    have h1 := hc.dist_triangle (u := w) (v := P (i + k)) (w := P (i + k + 1))
    have h2 := hc.dist_triangle (u := w) (v := P (i + k + 1)) (w := P (i + k))
    rw [d1 ha] at h1
    rw [d1 ha.symm] at h2
    rw [← add_assoc]
    omega

theorem exists_pth (hc : G.Connected) (x y : V) :
    ∃ P : ℕ → V, Pth G P (G.dist x y) ∧ P 0 = x ∧ P (G.dist x y) = y := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  refine ⟨p.getVert, fun i hi => p.adj_getVert_succ (by omega), by simp, ?_⟩
  rw [← hp]; simp

theorem self_dist (hc : G.Connected) {P : ℕ → V} {r : ℕ} (hP : Pth G P r) {w : V} (h0 : P 0 = w)
    (hr : r ≤ G.dist w (P r)) (i : ℕ) (hi : i ≤ r) : G.dist w (P i) = i := by
  have h1 := pth_dist hc hP w 0 i (by omega)
  have h2 := pth_dist hc hP w i (r - i) (by omega)
  rw [show i + (r - i) = r by omega] at h2
  rw [zero_add, h0, SimpleGraph.dist_self] at h1
  omega

theorem exists_J (hc : G.Connected) {P : ℕ → V} {r : ℕ} (hP : Pth G P r) {a w : V} (h0 : P 0 = a)
    (hw : G.Adj w a) (hr : r ≤ G.dist w (P r)) : ∃ j, J G P r w j := by
  classical
  have key : ∀ i ≤ r, i ≤ G.dist w (P i) ∧ G.dist w (P i) ≤ i + 1 := by
    intro i hi
    have h1 := pth_dist hc hP w 0 i (by omega)
    have h2 := pth_dist hc hP w i (r - i) (by omega)
    rw [show i + (r - i) = r by omega] at h2
    rw [zero_add, h0, d1 hw] at h1
    omega
  have hex : ∃ j, j = r + 1 ∨ G.dist w (P j) = j := ⟨r + 1, Or.inl rfl⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex (Or.inl rfl), ?_⟩
  · by_contra h
    have h0' : Nat.find hex = 0 := by omega
    have := Nat.find_spec hex
    rw [h0', h0, d1 hw] at this
    omega
  · intro i hi
    constructor
    · intro hlt
      have := Nat.find_min hex hlt
      have := key i hi
      omega
    · intro hle
      have hs := Nat.find_spec hex
      set j := Nat.find hex
      have h3 := pth_dist hc hP w j (i - j) (by omega)
      rw [show j + (i - j) = i by omega] at h3
      have := key i hi
      omega

theorem slide (S : Sys G v T) {P : ℕ → V} {r : ℕ} (hP : Pth G P r) {y z : V} (s k : ℕ)
    (hk : s + k ≤ r) (h : T (P s) y z)
    (hh : ∀ i, s < i → i ≤ s + k → 1 ≤ G.dist y (P i) ∧ 1 ≤ G.dist z (P i) ∧
      G.dist y (P i) + G.dist z (P i) ≠ G.dist y z ∧ G.dist y (P i) + G.dist y z ≠ G.dist z (P i) ∧
      G.dist z (P i) + G.dist y z ≠ G.dist y (P i)) : T (P (s + k)) y z := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 := ih (by omega) (fun i hi hi' => hh i hi (by omega))
    obtain ⟨a1, a2, a3, a4, a5⟩ := hh (s + k + 1) (by omega) (by omega)
    exact S.step h1 (hP _ (by omega)) a1 a2 a3 a4 a5

/-- Two vertices of the clique with the same distances along the path let the robot through. -/
theorem lemA (S : Sys G v T) {a b c d : V} (g : Good G T a b c d) {P : ℕ → V} {r : ℕ}
    (hP : Pth G P r) (h0 : P 0 = a) (hv : P r = v) {j j' : ℕ} (hb : J G P r b j)
    (hcj : J G P r c j') : j ≠ j' := by
  rintro rfl
  have h := slide S hP (y := b) (z := c) 0 r (by omega) (by rw [h0]; exact g.t) (by
    intro i hi hi'
    have h1 := hb.2.2 i (by omega)
    have h2 := hcj.2.2 i (by omega)
    rw [d1 g.bc]
    rcases lt_or_ge i j with h | h
    · rw [h1.1 h, h2.1 h]; omega
    · rw [h1.2 h, h2.2 h]; omega)
  rw [zero_add, hv] at h
  exact S.nv h rfl

theorem two_le_dist (hc : G.Connected) {x y : V} (h : x ≠ y) (h' : ¬ G.Adj x y) :
    2 ≤ G.dist x y := by
  have h1 : G.dist x y ≠ 0 := fun h0 => h ((hc.dist_eq_zero_iff).1 h0)
  have h2 : G.dist x y ≠ 1 := fun h0 => h' (SimpleGraph.dist_eq_one_iff_adj.1 h0)
  omega

theorem lemB (hc : G.Connected) (S : Sys G v T) {a b c d : V} (g : Good G T a b c d) {P : ℕ → V}
    {r : ℕ} (hP : Pth G P r) (h0 : P 0 = a) (hv : P r = v) (hra : r ≤ G.dist a v)
    (hrb : r ≤ G.dist b v) {j1 j2 j3 : ℕ}
    (hj1 : J G P r b j1) (hj2 : J G P r c j2) (hj3 : J G P r d j3) (h12 : j1 < j2) (h23 : j2 < j3) :
    j1 = 1 ∧ j2 = 2 ∧ ∃ Q : ℕ → V, Pth G Q r ∧ Q 0 = c ∧ Q r = v ∧ ∀ i, 2 ≤ i → Q i = P i := by
  have e1 := hj1.1
  have e3 := hj3.2.1
  have hl : G.dist c (P j2) = j2 := (hj2.2.2 j2 (by omega)).2 le_rfl
  obtain ⟨Q', hQ', hQ0, hQl⟩ := exists_pth hc c (P j2)
  rw [hl] at hQ' hQl
  let Q : ℕ → V := fun i => if i < j2 then Q' i else P i
  have hQ : Pth G Q r := by
    intro i hi
    rcases lt_trichotomy (i + 1) j2 with h | h | h
    · simp only [Q, h, ite_true, show i < j2 by omega]; exact hQ' i (by omega)
    · have := hQ' i (by omega)
      rw [h, hQl] at this
      simp only [Q, show i < j2 by omega, ite_true, h, lt_irrefl, ite_false]; exact this
    · simp only [Q, show ¬ i < j2 by omega, show ¬ i + 1 < j2 by omega, ite_false]; exact hP i hi
  have hQ0' : Q 0 = c := by simp only [Q, show 0 < j2 by omega, ite_true, hQ0]
  have hQP : ∀ i, j2 ≤ i → Q i = P i := by
    intro i hi; simp only [Q, show ¬ i < j2 by omega, ite_false]
  have hQv : Q r = v := by rw [hQP r (by omega), hv]
  have g' : Good G T c a b d := (g.s2 S).s1 S
  -- the vertex `q = Q 1`
  have hcq : G.Adj c (Q 1) := by have := hQ 0 (by omega); rwa [hQ0'] at this
  by_cases hq : G.Adj a (Q 1) ∧ G.Adj b (Q 1)
  · exfalso
    obtain ⟨ja, hja⟩ := exists_J hc hQ hQ0' g.ac (by rw [hQv]; exact hra)
    obtain ⟨jb, hjb⟩ := exists_J hc hQ hQ0' g.bc (by rw [hQv]; exact hrb)
    have hne := lemA S g' hQ hQ0' hQv hja hjb
    have h1 := (hja.2.2 1 (by omega)).1
    have h2 := (hjb.2.2 1 (by omega)).1
    rw [d1 hq.1] at h1
    rw [d1 hq.2] at h2
    have := hja.1
    have := hjb.1
    omega
  by_cases hbad : j2 = 2 ∧ G.dist (Q 1) (P (j2 - 1)) = 1
  · obtain ⟨h2, -⟩ := hbad
    subst h2
    exact ⟨by omega, rfl, Q, hQ, hQ0', hQv, hQP⟩
  exfalso
  -- a vertex `w` among `a, b` that is not adjacent to `q`
  obtain ⟨w, hwd, hwc, hw, hwP⟩ : ∃ w, G.Adj d w ∧ G.Adj w c ∧ ¬ G.Adj w (Q 1) ∧
      ∀ i ≤ r, j2 - 1 ≤ i → G.dist w (P i) = i := by
    by_cases ha : G.Adj a (Q 1)
    · have hb : ¬ G.Adj b (Q 1) := fun h => hq ⟨ha, h⟩
      exact ⟨b, g.bd.symm, g.bc, hb, fun i hi hi' => (hj1.2.2 i hi).2 (by omega)⟩
    · exact ⟨a, g.ad.symm, g.ac, ha,
        fun i hi _ => self_dist hc hP h0 (by rw [hv]; exact hra) i hi⟩
  have hcomm : ∀ x y : V, G.dist x y = G.dist y x := fun x y => SimpleGraph.dist_comm
  -- distances of `q`
  have hqP : ∀ i ≤ r, j2 ≤ i → G.dist (Q 1) (P i) = i - 1 := by
    intro i hi hi'
    have h1 := pth_dist hc hQ (Q 1) 1 (i - 1) (by omega)
    rw [show 1 + (i - 1) = i by omega, SimpleGraph.dist_self, hQP i hi'] at h1
    have h2 := hc.dist_triangle (u := c) (v := Q 1) (w := P i)
    rw [d1 hcq, (hj2.2.2 i hi).2 hi'] at h2
    omega
  have hδ1 : j2 - 1 ≤ G.dist (Q 1) (P (j2 - 1)) := by
    have h2 := hc.dist_triangle (u := c) (v := Q 1) (w := P (j2 - 1))
    rw [d1 hcq, (hj2.2.2 (j2 - 1) (by omega)).1 (by omega)] at h2
    omega
  have hδ2 : G.dist (Q 1) (P (j2 - 1)) ≤ j2 := by
    have h2 := pth_dist hc hP (Q 1) (j2 - 1) 1 (by omega)
    rw [show j2 - 1 + 1 = j2 by omega, hqP j2 (by omega) le_rfl] at h2
    omega
  have hdq : G.dist d (Q 1) = 2 := by
    have h1 := hc.dist_triangle (u := d) (v := c) (w := Q 1)
    rw [d1 hcq, d1 g.cd.symm] at h1
    have h2 := hc.dist_triangle (u := d) (v := Q 1) (w := P j2)
    rw [hqP j2 (by omega) le_rfl, (hj3.2.2 j2 (by omega)).1 h23] at h2
    omega
  have hwq : G.dist w (Q 1) = 2 := by
    have h1 := hc.dist_triangle (u := w) (v := c) (w := Q 1)
    rw [d1 hcq, d1 hwc] at h1
    have hne : w ≠ Q 1 := by
      rintro h
      have h3 := hqP j2 (by omega) le_rfl
      rw [← h, hwP j2 (by omega) (by omega)] at h3
      omega
    have := two_le_dist hc hne hw
    omega
  -- first part of the walk
  have t0 : T a c d := ((g.s2 S).s3 S).t
  have t1 : T (P (0 + (j2 - 1))) c d := slide S hP 0 (j2 - 1) (by omega) (by rw [h0]; exact t0) (by
    intro i hi hi'
    rw [(hj2.2.2 i (by omega)).1 (by omega), (hj3.2.2 i (by omega)).1 (by omega), d1 g.cd]
    omega)
  rw [zero_add] at t1
  have t2 : T (Q 1) (P (j2 - 1)) d := by
    have e := (hj3.2.2 (j2 - 1) (by omega)).1 (by omega)
    refine S.step (S.sw1 t1) hcq ?_ ?_ ?_ ?_ ?_ <;>
    simp only [hcomm (P (j2 - 1)) (Q 1), hcomm (P (j2 - 1)) d, hdq, e] <;> omega
  have t3 : T w (P (j2 - 1)) (Q 1) := by
    have hh : T d (P (j2 - 1)) (Q 1) := S.sw1 (S.sw2 (S.sw1 t2))
    have q1 := hwP (j2 - 1) (by omega) le_rfl
    refine S.step hh hwd ?_ ?_ ?_ ?_ ?_ <;>
    simp only [hcomm (P (j2 - 1)) w, hcomm (Q 1) w, hcomm (P (j2 - 1)) (Q 1), hwq, q1] <;> omega
  have t4 := slide S hP (y := Q 1) (z := w) (j2 - 1) (r - (j2 - 1)) (by omega)
    (S.sw2 (S.sw1 t3)) (by
      intro i hi hi'
      rw [hqP i (by omega) (by omega), hwP i (by omega) (by omega), hcomm, hwq]
      omega)
  rw [show j2 - 1 + (r - (j2 - 1)) = r by omega, hv] at t4
  exact S.nv t4 rfl

/-- one of the three other vertices of the clique is adjacent to `P 1`. -/
theorem lemM (hc : G.Connected) (S : Sys G v T) {a b c d : V} (g : Good G T a b c d) {P : ℕ → V}
    {r : ℕ} (hP : Pth G P r) (h0 : P 0 = a) (hv : P r = v) (hra : r ≤ G.dist a v)
    (hrb : r ≤ G.dist b v) (hrc : r ≤ G.dist c v) (hrd : r ≤ G.dist d v) {j1 j2 j3 : ℕ}
    (hj1 : J G P r b j1) (hj2 : J G P r c j2) (hj3 : J G P r d j3) : j1 = 1 ∨ j2 = 1 ∨ j3 = 1 := by
  have n1 := lemA S g hP h0 hv hj1 hj2
  have n2 := lemA S (g.s3 S) hP h0 hv hj1 hj3
  have n3 := lemA S ((g.s2 S).s3 S) hP h0 hv hj2 hj3
  rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n3 with h3 | h3
  · exact Or.inl (lemB hc S g hP h0 hv hra hrb hj1 hj2 hj3 h1 h3).1
  · exact Or.inl (lemB hc S (g.s3 S) hP h0 hv hra hrb hj1 hj3 hj2 h2 h3).1
  · omega
  · exact Or.inr (Or.inr (lemB hc S (((g.s3 S).s2 S)) hP h0 hv hra hrd hj3 hj1 hj2 h2 h1).1)
  · exact Or.inr (Or.inl (lemB hc S (g.s2 S) hP h0 hv hra hrc hj2 hj1 hj3 h1 h2).1)
  · omega
  · exact Or.inr (Or.inl (lemB hc S ((g.s2 S).s3 S) hP h0 hv hra hrc hj2 hj3 hj1 h3 h2).1)
  · exact Or.inr (Or.inr (lemB hc S (((g.s3 S).s2 S).s3 S) hP h0 hv hra hrd hj3 hj2 hj1 h3 h1).1)

/-- distance from a further neighbour of three clique vertices. -/
theorem lemX (hc : G.Connected) (S : Sys G v T) {x a b y : V} (g : Good G T x a b y) {r : ℕ}
    (hra : r ≤ G.dist a v) (hrb : r ≤ G.dist b v) : r ≤ G.dist x v := by
  by_contra hlt
  obtain ⟨P, hP, h0, hv⟩ := exists_pth hc x v
  obtain ⟨ja, hja⟩ := exists_J hc hP h0 g.ab.symm (by rw [hv]; omega)
  obtain ⟨jb, hjb⟩ := exists_J hc hP h0 g.ac.symm (by rw [hv]; omega)
  have hne := lemA S g hP h0 hv hja hjb
  have h1 := (hja.2.2 _ le_rfl).2
  have h2 := (hjb.2.2 _ le_rfl).2
  rw [hv] at h1 h2
  have := hja.2.1
  have := hjb.2.1
  omega

/-- A vertex `x` adjacent to `a`, `b`, `y` cannot exist (`{y,z} = {c,d}`). -/
theorem lemC (hc : G.Connected) (S : Sys G v T) {a b y z x : V} (g : Good G T a b y z) {P : ℕ → V}
    {r : ℕ} (hP : Pth G P r) (h0 : P 0 = a) (hv : P r = v) (hra : r ≤ G.dist a v)
    (hrb : r ≤ G.dist b v) (hry : r ≤ G.dist y v) (hrz : r ≤ G.dist z v) {jy jz : ℕ}
    (hb : J G P r b 1) (hy : J G P r y jy) (hz : J G P r z jz) (hy2 : 2 ≤ jy) (hz2 : 2 ≤ jz)
    (hr : 1 ≤ r) (hxz : x ≠ z) (xa : G.Adj x a) (xb : G.Adj x b) (xy : G.Adj x y) : False := by
  have g1 : Good G T a b y x := g.repl xa xb xy
  have hrx : r ≤ G.dist x v :=
    lemX hc S ((((g1.s3 S).s2 S).s1 S)) hra hrb
  obtain ⟨jx, hx⟩ := exists_J hc hP h0 xa (by rw [hv]; exact hrx)
  have hx1 : jx ≠ 1 := (lemA S (g1.s3 S) hP h0 hv hb hx).symm
  have hx2 : 2 ≤ jx := by have := hx.1; omega
  by_cases xz : G.Adj x z
  · have g2 : Good G T a y z x := ((g.s2 S).s3 S).repl xa xy xz
    have := lemM hc S g2 hP h0 hv hra hry hrz hrx hy hz hx
    omega
  have hcomm : ∀ x y : V, G.dist x y = G.dist y x := fun x y => SimpleGraph.dist_comm
  have dzx : G.dist z x = 2 := by
    have h1 := hc.dist_triangle (u := z) (v := a) (w := x)
    rw [d1 g.ad.symm, d1 xa.symm] at h1
    have := two_le_dist hc hxz.symm (fun h => xz h.symm)
    omega
  have t0 : T (P 0) z y := by rw [h0]; exact S.sw2 ((g.s2 S).s3 S).t
  have t1 : T (P (0 + 1)) z y := slide S hP 0 1 (by omega) t0 (by
    intro i hi hi'
    have : i = 1 := by omega
    subst this
    rw [(hy.2.2 1 hr).1 (by omega), (hz.2.2 1 hr).1 (by omega), d1 g.cd.symm]
    omega)
  rw [zero_add] at t1
  have t2 : T x (P 1) z := by
    have hh : T y (P 1) z := S.sw1 (S.sw2 t1)
    have e1 := (hx.2.2 1 hr).1 (by omega)
    have e2 := (hz.2.2 1 hr).1 (by omega)
    refine S.step hh xy.symm ?_ ?_ ?_ ?_ ?_ <;>
    simp only [hcomm (P 1) x, hcomm (P 1) z, dzx, e1, e2] <;> omega
  have t3 := slide S hP (y := z) (z := x) 1 (r - 1) (by omega) (S.sw2 (S.sw1 t2)) (by
    intro i hi hi'
    rw [dzx]
    have h1 := hz.2.2 i (by omega)
    have h2 := hx.2.2 i (by omega)
    rcases lt_or_ge i jz with h | h <;> rcases lt_or_ge i jx with h' | h'
    · rw [h1.1 h, h2.1 h']; omega
    · rw [h1.1 h, h2.2 h']; omega
    · rw [h1.2 h, h2.1 h']; omega
    · rw [h1.2 h, h2.2 h']; omega)
  rw [show 1 + (r - 1) = r by omega, hv] at t3
  exact S.nv t3 rfl

/-- `x` is adjacent to at least three of the four vertices. -/
def Three (G : SimpleGraph V) (x a b c d : V) : Prop :=
  (G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) ∨ (G.Adj x a ∧ G.Adj x b ∧ G.Adj x d) ∨
  (G.Adj x a ∧ G.Adj x c ∧ G.Adj x d) ∨ (G.Adj x b ∧ G.Adj x c ∧ G.Adj x d)

/-- The structure forced by an unreachable vertex. -/
def Concl (G : SimpleGraph V) (v a b c d : V) : Prop :=
  (2 ≤ G.dist a v ∧ 2 ≤ G.dist b v ∧ 2 ≤ G.dist c v ∧ 2 ≤ G.dist d v) ∧
  ∃ a', (a' = a ∨ a' = b ∨ a' = c ∨ a' = d) ∧
    ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → Three G x a b c d → ¬ G.Adj x a'

theorem Concl.s1 {a b c d : V} (h : Concl G v b a c d) : Concl G v a b c d := by
  obtain ⟨h1, a', h2, h3⟩ := h
  refine ⟨by tauto, a', by tauto, fun x x1 x2 x3 x4 h4 => h3 x x2 x1 x3 x4 ?_⟩
  unfold Three at *; tauto
theorem Concl.s2 {a b c d : V} (h : Concl G v a c b d) : Concl G v a b c d := by
  obtain ⟨h1, a', h2, h3⟩ := h
  refine ⟨by tauto, a', by tauto, fun x x1 x2 x3 x4 h4 => h3 x x1 x3 x2 x4 ?_⟩
  unfold Three at *; tauto
theorem Concl.s3 {a b c d : V} (h : Concl G v a b d c) : Concl G v a b c d := by
  obtain ⟨h1, a', h2, h3⟩ := h
  refine ⟨by tauto, a', by tauto, fun x x1 x2 x3 x4 h4 => h3 x x1 x2 x4 x3 ?_⟩
  unfold Three at *; tauto

theorem lemF (hc : G.Connected) (S : Sys G v T) {a b c d : V} (g : Good G T a b c d) {P : ℕ → V}
    {r : ℕ} (hP : Pth G P r) (h0 : P 0 = a) (hv : P r = v) (hra : r ≤ G.dist a v)
    (hrb : r ≤ G.dist b v) (hrc : r ≤ G.dist c v) (hrd : r ≤ G.dist d v) {j1 j2 j3 : ℕ}
    (hj1 : J G P r b j1) (hj2 : J G P r c j2) (hj3 : J G P r d j3) (h12 : j1 < j2) (h23 : j2 < j3) :
    Concl G v a b c d := by
  obtain ⟨e1, e2, Q, hQ, hQ0, hQv, hQP⟩ := lemB hc S g hP h0 hv hra hrb hj1 hj2 hj3 h12 h23
  subst e1; subst e2
  have hr2 : 2 ≤ r := by have := hj3.2.1; omega
  refine ⟨by omega, ?_⟩
  have g' : Good G T c a b d := (g.s2 S).s1 S
  obtain ⟨ka, hka⟩ := exists_J hc hQ hQ0 g.ac (by rw [hQv]; exact hra)
  obtain ⟨kb, hkb⟩ := exists_J hc hQ hQ0 g.bc (by rw [hQv]; exact hrb)
  obtain ⟨kd, hkd⟩ := exists_J hc hQ hQ0 g.cd.symm (by rw [hQv]; exact hrd)
  have hkd3 : 2 < kd := by
    have h1 := (hkd.2.2 2 hr2).2
    rw [hQP 2 le_rfl, (hj3.2.2 2 hr2).1 h23] at h1
    omega
  have hm := lemM hc S g' hQ hQ0 hQv hrc hra hrb hrd hka hkb hkd
  have hne := lemA S g' hQ hQ0 hQv hka hkb
  have ka1 := hka.1
  have kb1 := hkb.1
  have c1 : ∀ x, x ≠ d → G.Adj x a → G.Adj x b → G.Adj x c → False := fun x h ha hb hcc =>
    lemC hc S g hP h0 hv hra hrb hrc hrd hj1 hj2 hj3 le_rfl (by omega) (by omega) h ha hb hcc
  have c2 : ∀ x, x ≠ c → G.Adj x a → G.Adj x b → G.Adj x d → False := fun x h ha hb hcc =>
    lemC hc S (g.s3 S) hP h0 hv hra hrb hrd hrc hj1 hj3 hj2 (by omega) le_rfl (by omega) h ha hb hcc
  rcases (show ka = 1 ∨ kb = 1 by omega) with h | h
  · subst h
    refine ⟨a, Or.inl rfl, fun x x1 x2 x3 x4 h3 ha => ?_⟩
    have c3 : G.Adj x c → G.Adj x d → False := fun hcc hd =>
      lemC hc S (g'.s3 S) hQ hQ0 hQv hrc hra hrd hrb hka hkd hkb (by omega) (by omega) (by omega)
        x2 hcc ha hd
    have := c1 x x4 ha
    have := c2 x x3 ha
    unfold Three at h3; tauto
  · subst h
    refine ⟨b, Or.inr (Or.inl rfl), fun x x1 x2 x3 x4 h3 hb => ?_⟩
    have c3 : G.Adj x c → G.Adj x d → False := fun hcc hd =>
      lemC hc S ((g'.s2 S).s3 S) hQ hQ0 hQv hrc hrb hrd hra hkb hkd hka (by omega) (by omega)
        (by omega) x1 hcc hb hd
    have := fun h => c1 x x4 h hb
    have := fun h => c2 x x3 h hb
    unfold Three at h3; tauto

theorem lemG (hc : G.Connected) (S : Sys G v T) {a b c d : V} (g : Good G T a b c d)
    (hb : G.dist a v ≤ G.dist b v) (hcc : G.dist a v ≤ G.dist c v) (hd : G.dist a v ≤ G.dist d v) :
    Concl G v a b c d := by
  obtain ⟨P, hP, h0, hv⟩ := exists_pth hc a v
  obtain ⟨j1, hj1⟩ := exists_J hc hP h0 g.ab.symm (by rw [hv]; exact hb)
  obtain ⟨j2, hj2⟩ := exists_J hc hP h0 g.ac.symm (by rw [hv]; exact hcc)
  obtain ⟨j3, hj3⟩ := exists_J hc hP h0 g.ad.symm (by rw [hv]; exact hd)
  have n1 := lemA S g hP h0 hv hj1 hj2
  have n2 := lemA S (g.s3 S) hP h0 hv hj1 hj3
  have n3 := lemA S ((g.s2 S).s3 S) hP h0 hv hj2 hj3
  rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n3 with h3 | h3
  · exact lemF hc S g hP h0 hv le_rfl hb hcc hd hj1 hj2 hj3 h1 h3
  · exact (lemF hc S (g.s3 S) hP h0 hv le_rfl hb hd hcc hj1 hj3 hj2 h2 h3).s3
  · omega
  · exact ((lemF hc S ((g.s3 S).s2 S) hP h0 hv le_rfl hd hb hcc hj3 hj1 hj2 h2 h1).s2).s3
  · exact (lemF hc S (g.s2 S) hP h0 hv le_rfl hcc hb hd hj2 hj1 hj3 h1 h2).s2
  · omega
  · exact ((lemF hc S ((g.s2 S).s3 S) hP h0 hv le_rfl hcc hd hb hj2 hj3 hj1 h3 h2).s3).s2
  · exact (((lemF hc S (((g.s3 S).s2 S).s3 S) hP h0 hv le_rfl hd hcc hb hj3 hj2 hj1 h3 h1).s3).s2).s3

/-- **Local lemma.** If three robots that start in a `K₄` cannot reach `v`, then `v` is at distance
at least two from the `K₄`, and some vertex `a'` of the `K₄` has no neighbour outside the `K₄`
that is adjacent to three vertices of the `K₄`. -/
theorem local_lemma (hc : G.Connected) (S : Sys G v T) {a b c d : V} (g : Good G T a b c d) :
    Concl G v a b c d := by
  rcases le_total (G.dist a v) (G.dist b v) with h1 | h1 <;>
  rcases le_total (G.dist c v) (G.dist d v) with h2 | h2 <;>
  rcases le_total (G.dist a v) (G.dist c v) with h3 | h3 <;>
  rcases le_total (G.dist a v) (G.dist d v) with h4 | h4 <;>
  rcases le_total (G.dist b v) (G.dist c v) with h5 | h5 <;>
  rcases le_total (G.dist b v) (G.dist d v) with h6 | h6 <;>
  first
  | exact lemG hc S g (by omega) (by omega) (by omega)
  | exact (lemG hc S (g.s1 S) (by omega) (by omega) (by omega)).s1
  | exact ((lemG hc S ((g.s2 S).s1 S) (by omega) (by omega) (by omega)).s1).s2
  | exact (((lemG hc S (((g.s3 S).s2 S).s1 S) (by omega) (by omega) (by omega)).s1).s2).s3

end Local

section Basic

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem IsGenPos.mono {S S' : Finset V} (h : IsGenPos G S) (hs : S' ⊆ S) : IsGenPos G S' :=
  fun u v p hp => (card_le_card (filter_subset_filter _ hs)).trans (h u v p hp)

omit [DecidableEq V] in
/-- positions on a shortest path determine distances. -/
theorem dist_getVert {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) = j - i := by
  have key : ∀ (k i : ℕ), i + k ≤ p.length →
      ∃ q : G.Walk (p.getVert i) (p.getVert (i + k)), q.length = k := by
    intro k
    induction k with
    | zero => intro i _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ k ih =>
      intro i hi
      obtain ⟨q, hq⟩ := ih i (by omega)
      have h := p.adj_getVert_succ (i := i + k) (by omega)
      exact ⟨q.concat h, by rw [SimpleGraph.Walk.length_concat, hq]⟩
  obtain ⟨q1, h1⟩ := key i 0 (by omega)
  obtain ⟨q2, h2⟩ := key (j - i) i (by omega)
  obtain ⟨q3, h3⟩ := key (p.length - j) j (by omega)
  have le2 := SimpleGraph.dist_le q2
  rw [h2] at le2
  rw [show i + (j - i) = j by omega] at le2
  obtain ⟨q2', h2'⟩ : ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = G.dist _ _ := by
    apply SimpleGraph.Reachable.exists_walk_length_eq_dist
    have := q2.reachable
    rwa [show i + (j - i) = j by omega] at this
  have q1' : ∃ q : G.Walk u (p.getVert i), q.length = i := by
    have := key i 0 (by omega); rwa [zero_add, SimpleGraph.Walk.getVert_zero] at this
  have q3' : ∃ q : G.Walk (p.getVert j) v, q.length = p.length - j := by
    have := key (p.length - j) j (by omega)
    rwa [show j + (p.length - j) = p.length by omega, SimpleGraph.Walk.getVert_length] at this
  obtain ⟨r1, l1⟩ := q1'
  obtain ⟨r3, l3⟩ := q3'
  have := SimpleGraph.dist_le ((r1.append q2').append r3)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append] at this
  omega

theorem genPos_triple {x y z : V} (h1 : G.dist x y + G.dist x z ≠ G.dist y z)
    (h2 : G.dist x y + G.dist y z ≠ G.dist x z) (h3 : G.dist x z + G.dist y z ≠ G.dist x y) :
    IsGenPos G {x, y, z} := by
  intro u v p hp
  by_contra hlt
  have hc : ({x, y, z} : Finset V).card ≤ 3 := card_le_three
  have hf : ({x, y, z} : Finset V).filter (· ∈ p.support) = {x, y, z} :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hm : ∀ w ∈ ({x, y, z} : Finset V), ∃ i ≤ p.length, p.getVert i = w := by
    intro w hw
    rw [← hf, mem_filter] at hw
    obtain ⟨i, hi, hi'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hw.2
    exact ⟨i, hi', hi⟩
  obtain ⟨i, hi, rfl⟩ := hm x (by simp)
  obtain ⟨j, hj, rfl⟩ := hm y (by simp)
  obtain ⟨k, hk, rfl⟩ := hm z (by simp)
  have D : ∀ i j, i ≤ p.length → j ≤ p.length →
      G.dist (p.getVert i) (p.getVert j) = (i - j) + (j - i) := by
    intro i j hi hj
    rcases le_total i j with h | h
    · rw [dist_getVert p hp h hj]; omega
    · rw [SimpleGraph.dist_comm, dist_getVert p hp h hi]; omega
  rw [D i j hi hj, D i k hi hk, D j k hj hk] at h1 h2 h3
  omega

/-- an induced path on three vertices is not in general position. -/
theorem not_genPos_path {x y z : V} {S : Finset V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxz : x ≠ z) (xy : G.Adj x y) (yz : G.Adj y z) (nxz : ¬ G.Adj x z) : ¬ IsGenPos G S := by
  intro h
  let p : G.Walk x z := .cons xy (.cons yz .nil)
  have hp : p.length = G.dist x z := by
    have h1 : G.dist x z ≤ 2 := SimpleGraph.dist_le p
    have h0 : G.dist x z ≠ 0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.2 ⟨hxz, p.reachable⟩
    have h2 : G.dist x z ≠ 1 := fun h => nxz (SimpleGraph.dist_eq_one_iff_adj.1 h)
    change 2 = _
    omega
  have h3 := h x z p hp
  have hs : ({x, y, z} : Finset V) ⊆ S.filter (· ∈ p.support) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rw [mem_filter]
    rcases hw with rfl | rfl | rfl <;> simp [p, *]
  have h4 := card_le_card hs
  rw [card_eq_three.2 ⟨x, y, z, xy.ne, hxz, yz.ne, rfl⟩] at h4
  omega

theorem LegalMove.symm {S S' : Finset V} (h : LegalMove G S S') : LegalMove G S' S := by
  obtain ⟨h1, h2, u, hu, u', hu', ha, rfl⟩ := h
  have hne : u ≠ u' := fun h => hu' (h ▸ hu)
  refine ⟨h2, h1, u', mem_insert_self _ _, u, ?_, ha.symm, ?_⟩
  · simp [hne]
  · rw [erase_insert (by simp [hu']), insert_erase hu]

/-- Lemma 2.4 of the paper: it is enough that every single vertex can be reached. -/
theorem isMobile_of_reach [Fintype V] {S : Finset V} (h : IsGenPos G S)
    (hr : ∀ v, ∃ S', Relation.ReflTransGen (LegalMove G) S S' ∧ v ∈ S') : IsMobile G S := by
  refine ⟨h, ?_⟩
  have key : ∀ A : Finset V, ∃ l : List (Finset V), List.IsChain (LegalMove G) (S :: l) ∧
      ∀ v ∈ A, ∃ S' ∈ S :: l, v ∈ S' := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨[], .singleton _, by simp⟩
    | insert a A _ ih =>
      obtain ⟨l, hl, hA⟩ := ih
      obtain ⟨S', hS', ha⟩ := hr a
      -- from the last configuration back to `S`
      have back : ∀ (l : List (Finset V)) (S : Finset V), List.IsChain (LegalMove G) (S :: l) →
          Relation.ReflTransGen (LegalMove G) ((S :: l).getLast (List.cons_ne_nil _ _)) S := by
        intro l
        induction l with
        | nil => intro S _; exact .refl
        | cons B l ih =>
          intro S hS
          rw [List.isChain_cons_cons] at hS
          rw [List.getLast_cons (List.cons_ne_nil _ _)]
          exact (ih B hS.2).tail hS.1.symm
      obtain ⟨m, hm, hm'⟩ := List.exists_isChain_cons_of_relationReflTransGen
        ((back l S hl).trans hS')
      refine ⟨l ++ m, ?_, ?_⟩
      · rw [← List.cons_append]
        refine List.IsChain.append hl ?_ ?_
        · exact hm.tail
        · intro x hx y hy
          rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hx
          simp only [Option.mem_def, Option.some.injEq] at hx
          cases m with
          | nil => simp at hy
          | cons b m =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            rw [List.isChain_cons_cons] at hm
            rw [← hx, ← hy]; exact hm.1
      · intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · refine ⟨S', ?_, ha⟩
          have hmem : S' ∈ (S :: l).getLast (List.cons_ne_nil _ _) :: m := by
            rw [← hm']; exact List.getLast_mem _
          rcases List.mem_cons.1 hmem with h | h
          · rw [h, ← List.cons_append]
            exact List.mem_append_left _ (List.getLast_mem _)
          · rw [← List.cons_append]; exact List.mem_append_right _ h
        · obtain ⟨B, hB, hvB⟩ := hA v hv
          refine ⟨B, ?_, hvB⟩
          rw [← List.cons_append]; exact List.mem_append_left _ hB
  obtain ⟨l, hl, hA⟩ := key univ
  exact ⟨l, hl, fun v => hA v (mem_univ v)⟩

theorem bdd [Fintype V] : BddAbove {k | ∃ S : Finset V, S.card = k ∧ IsMobile G S} :=
  ⟨Fintype.card V, by rintro k ⟨S, rfl, -⟩; exact card_le_univ S⟩

theorem le_mob [Fintype V] {S : Finset V} (h : IsMobile G S) : S.card ≤ mob G :=
  le_csSup bdd ⟨S, rfl, h⟩

/-- three robots starting in a `K₄` of a graph with `mob G = 2` leave some vertex unvisited. -/
theorem exists_sys [Fintype V] (hm : mob G = 2) {a b c d : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d)
    (cd : G.Adj c d) : ∃ v T, Sys G v T ∧ Good G T a b c d := by
  have hg : IsGenPos G {a, b, c} := by
    apply genPos_triple <;> rw [d1 ab, d1 ac, d1 bc] <;> omega
  have hcard : ({a, b, c} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, c, ab.ne, ac.ne, bc.ne, rfl⟩
  have : ∃ v, ∀ S', Relation.ReflTransGen (LegalMove G) {a, b, c} S' → v ∉ S' := by
    by_contra hcon
    push Not at hcon
    have := le_mob (isMobile_of_reach hg hcon)
    omega
  obtain ⟨v, hv⟩ := this
  let T : V → V → V → Prop := fun x y z =>
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ IsGenPos G {x, y, z} ∧
      Relation.ReflTransGen (LegalMove G) {a, b, c} {x, y, z}
  refine ⟨v, T, ⟨?_, ?_, ?_, ?_⟩, ⟨ab, ac, ad, bc, bd, cd, ab.ne, ac.ne, bc.ne, hg, .refl⟩⟩
  · rintro x y z ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1.symm, h3, h2, ?_, ?_⟩ <;> rwa [Finset.insert_comm y x]
  · rintro x y z ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h2, h1, h3.symm, ?_, ?_⟩ <;> rwa [Finset.pair_comm z y]
  · rintro x y z x' ⟨h1, h2, h3, h4, h5⟩ hadj e1 e2 e3 e4 e5
    have n1 : x' ≠ y := by rintro rfl; simp at e1
    have n2 : x' ≠ z := by rintro rfl; simp at e2
    have hg' : IsGenPos G {x', y, z} := by
      apply genPos_triple <;>
      rw [SimpleGraph.dist_comm (u := x') (v := y), SimpleGraph.dist_comm (u := x') (v := z)] <;>
      omega
    refine ⟨n1, n2, h3, hg', h5.tail ⟨h4, hg', x, by simp, x', ?_, hadj, ?_⟩⟩
    · simp [n1, n2, hadj.ne']
    · rw [erase_insert (by simp [h1, h2])]
  · rintro x y z ⟨-, -, -, -, h5⟩ rfl
    exact hv _ h5 (by simp)

/-- Every component contains one or two robots. -/
def Spread (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ v, ∃ x ∈ S, G.Reachable x v) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Reachable x y → G.Reachable y z → x = y ∨ x = z ∨ y = z

theorem Spread.genPos {S : Finset V} (h : Spread G S) : IsGenPos G S := by
  intro u v p _
  by_contra hlt
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := two_lt_card.1 (not_le.1 hlt)
  simp only [mem_filter] at hx hy hz
  have r : ∀ w ∈ p.support, G.Reachable u w := fun w hw => (p.takeUntil w hw).reachable
  rcases h.2 x hx.1 y hy.1 z hz.1 ((r x hx.2).symm.trans (r y hy.2))
    ((r y hy.2).symm.trans (r z hz.2)) with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem Spread.move {S : Finset V} (h : Spread G S) {x x' : V} (hx : x ∈ S) (ha : G.Adj x x') : Spread G (insert x' (S.erase x)) := by
  constructor
  · intro v
    obtain ⟨y, hy, hr⟩ := h.1 v
    by_cases hyx : y = x
    · subst hyx
      exact ⟨x', mem_insert_self _ _, ha.symm.reachable.trans hr⟩
    · exact ⟨y, mem_insert_of_mem (mem_erase.2 ⟨hyx, hy⟩), hr⟩
  · -- pull back along `x' ↦ x`
    let f : V → V := fun w => if w = x' then x else w
    have f1 : ∀ w ∈ insert x' (S.erase x), f w ∈ S ∧ G.Reachable (f w) w := by
      intro w hw
      by_cases hwx : w = x'
      · simp only [f, hwx, ite_true]; exact ⟨hx, ha.reachable⟩
      · simp only [f, hwx, ite_false]
        exact ⟨(mem_erase.1 ((mem_insert.1 hw).resolve_left hwx)).2, .refl _⟩
    have f2 : ∀ w ∈ insert x' (S.erase x), ∀ y ∈ insert x' (S.erase x), f w = f y → w = y := by
      intro w hw y hy hwy
      by_cases h1 : w = x' <;> by_cases h2 : y = x'
      · rw [h1, h2]
      · simp only [f, h1, h2, ite_true, ite_false] at hwy
        exact absurd hwy.symm (mem_erase.1 ((mem_insert.1 hy).resolve_left h2)).1
      · simp only [f, h1, h2, ite_true, ite_false] at hwy
        exact absurd hwy (mem_erase.1 ((mem_insert.1 hw).resolve_left h1)).1
      · simpa only [f, h1, h2, ite_false] using hwy
    intro u hu y hy z hz h1 h2
    have := h.2 _ (f1 u hu).1 _ (f1 y hy).1 _ (f1 z hz).1
      ((f1 u hu).2.trans (h1.trans (f1 y hy).2.symm))
      ((f1 y hy).2.trans (h2.trans (f1 z hz).2.symm))
    rcases this with h | h | h
    · exact Or.inl (f2 _ hu _ hy h)
    · exact Or.inr (Or.inl (f2 _ hu _ hz h))
    · exact Or.inr (Or.inr (f2 _ hy _ hz h))

theorem Spread.isMobile [Fintype V] {S : Finset V} (h : Spread G S) : IsMobile G S := by
  refine isMobile_of_reach h.genPos fun v => ?_
  obtain ⟨x, hx, ⟨p⟩⟩ := h.1 v
  have key : ∀ (x v : V) (p : G.Walk x v) (S : Finset V), Spread G S → x ∈ S →
      ∃ S', Relation.ReflTransGen (LegalMove G) S S' ∧ v ∈ S' := by
    intro x v p
    induction p with
    | nil => intro S _ hx; exact ⟨S, .refl, hx⟩
    | @cons a b c hab q ih =>
      intro S hS ha
      by_cases hb : b ∈ S
      · exact ih S hS hb
      · have hS' := hS.move ha hab
        obtain ⟨S', h1, h2⟩ := ih _ hS' (mem_insert_self _ _)
        exact ⟨S', .head ⟨hS.genPos, hS'.genPos, a, ha, b, hb, hab, rfl⟩ h1, h2⟩
  exact key x v p S h hx

/-- With an edge there are at least two robots, and three if the graph is disconnected. -/
theorem two_le_mob [Fintype V] {a b : V} (hab : G.Adj a b) :
    2 ≤ mob G ∧ (¬ G.Connected → 3 ≤ mob G) := by
  classical
  let f : V → V := fun v => (G.connectedComponentMk v).out
  have hf : ∀ v, G.Reachable (f v) v := fun v =>
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
  have hfe : ∀ {x y}, G.Reachable x y → f x = f y := fun {x y} h => by
    simp only [f, SimpleGraph.ConnectedComponent.sound h]
  -- an end of the edge that is not a representative
  obtain ⟨e, he⟩ : ∃ e, f e ≠ e := by
    by_contra hcon
    push Not at hcon
    exact hab.ne (by rw [← hcon a, ← hcon b, hfe hab.reachable])
  have hidem : ∀ x, f (f x) = f x := fun x => hfe (hf x)
  have he' : e ∉ univ.image f := by
    intro h
    obtain ⟨x, -, hx⟩ := mem_image.1 h
    exact he (by rw [← hx, hidem])
  let S := insert e (univ.image f)
  have hS : Spread G S := by
    constructor
    · intro v
      exact ⟨f v, mem_insert_of_mem (mem_image_of_mem f (mem_univ v)), hf v⟩
    · intro x hx y hy z hz h1 h2
      have hh : ∀ w ∈ S, w = e ∨ f w = w := by
        intro w hw
        rcases mem_insert.1 hw with h | h
        · exact Or.inl h
        · obtain ⟨x, -, rfl⟩ := mem_image.1 h
          exact Or.inr (hidem x)
      have e1 := hfe h1
      have e2 := hfe h2
      rcases hh x hx with h | h <;> rcases hh y hy with h' | h' <;> rcases hh z hz with h'' | h''
      · exact Or.inl (h.trans h'.symm)
      · exact Or.inl (h.trans h'.symm)
      · exact Or.inr (Or.inl (h.trans h''.symm))
      · exact Or.inr (Or.inr (by rw [← h', ← h'', e2]))
      · exact Or.inr (Or.inr (h'.trans h''.symm))
      · exact Or.inr (Or.inl (by rw [← h, ← h'', e1, e2]))
      · exact Or.inl (by rw [← h, ← h', e1])
      · exact Or.inl (by rw [← h, ← h', e1])
  have hc : S.card = (univ.image f).card + 1 := card_insert_of_notMem he'
  have hle := le_mob hS.isMobile
  constructor
  · have : 0 < (univ.image f).card := card_pos.2 ⟨f a, mem_image_of_mem f (mem_univ a)⟩
    omega
  · intro hn
    have : ∃ x y, ¬ G.Reachable x y := by
      by_contra hcon
      push Not at hcon
      exact hn ((SimpleGraph.connected_iff _).2 ⟨fun x y => hcon x y, ⟨a⟩⟩)
    obtain ⟨x, y, hxy⟩ := this
    have : 1 < (univ.image f).card := one_lt_card.2
      ⟨f x, mem_image_of_mem f (mem_univ x), f y, mem_image_of_mem f (mem_univ y), fun h =>
        hxy ((hf x).symm.trans (h ▸ hf y))⟩
    omega

end Basic

section Extremal

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- number of neighbours of `x` in `S`. -/
def dg (x : V) (S : Finset V) : ℕ := (S.filter (fun y => G.Adj x y)).card

/-- number of adjacent pairs in `A × B`; `pr G S S` is twice the number of edges inside `S`. -/
def pr (A B : Finset V) : ℕ := ∑ x ∈ A, dg G x B

theorem pr_comm (A B : Finset V) : pr G A B = pr G B A := by
  simp only [pr, dg, card_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

theorem dg_union (x : V) {A B : Finset V} (h : Disjoint A B) :
    dg G x (A ∪ B) = dg G x A + dg G x B := by
  simp only [dg, card_filter]; exact sum_union h

theorem pr_split {A B : Finset V} (h : Disjoint A B) :
    pr G (A ∪ B) (A ∪ B) = pr G A A + 2 * pr G B A + pr G B B := by
  have h1 : pr G (A ∪ B) (A ∪ B) = pr G A (A ∪ B) + pr G B (A ∪ B) := sum_union h
  have h2 : ∀ C, pr G C (A ∪ B) = pr G C A + pr G C B := by
    intro C; simp only [pr, dg_union G _ h, sum_add_distrib]
  rw [h1, h2, h2, pr_comm G A B]; ring

theorem pr_erase {S : Finset V} {y : V} (hy : y ∈ S) :
    pr G S S = 2 * dg G y S + pr G (S.erase y) (S.erase y) := by
  have hd : Disjoint {y} (S.erase y) := by simp
  have hu : {y} ∪ S.erase y = S := by rw [← insert_eq, insert_erase hy]
  have h := pr_split G hd
  rw [hu, pr_comm G (S.erase y) {y}] at h
  have h1 : dg G y {y} = 0 := by simp [dg, filter_singleton]
  have h2 : dg G y S = dg G y {y} + dg G y (S.erase y) := by rw [← dg_union G y hd, hu]
  simp only [pr, sum_singleton] at h ⊢
  omega

/-- every `K₄` has a vertex not adjacent to any outside vertex with three neighbours in the `K₄`. -/
def Q : Prop := ∀ W : Finset V, G.IsNClique 4 W →
  ∃ a ∈ W, ∀ x, x ∉ W → 3 ≤ dg G x W → ¬ G.Adj x a

variable {G}

theorem Q.le_three (hQ : Q G) {W : Finset V} (hW : G.IsNClique 4 W) {x : V} (hx : x ∉ W) :
    dg G x W ≤ 3 := by
  obtain ⟨a, ha, h⟩ := hQ W hW
  by_contra hlt
  have h1 : W.filter (fun y => G.Adj x y) = W :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hW.card_eq]; unfold dg at hlt; omega)
  have h2 : a ∈ W.filter (fun y => G.Adj x y) := by rw [h1]; exact ha
  exact h x hx (by omega) (mem_filter.1 h2).2

theorem Q.indep (hQ : Q G) {W : Finset V} (hW : G.IsNClique 4 W) {x y : V} (hx : x ∉ W)
    (hy : y ∉ W) (hx3 : 3 ≤ dg G x W) (hy3 : 3 ≤ dg G y W) : ¬ G.Adj x y := by
  intro hxy
  obtain ⟨a, ha, h⟩ := hQ W hW
  have key : ∀ z, z ∉ W → 3 ≤ dg G z W → ∀ w ∈ W.erase a, G.Adj z w := by
    intro z hz hz3 w hw
    have hs : W.filter (fun y => G.Adj z y) ⊆ W.erase a := by
      intro u hu
      rw [mem_filter] at hu
      exact mem_erase.2 ⟨fun hua => h z hz hz3 (hua ▸ hu.2), hu.1⟩
    have h1 := eq_of_subset_of_card_le hs (by
      rw [card_erase_of_mem ha, hW.card_eq]; exact hz3)
    rw [← h1] at hw
    exact (mem_filter.1 hw).2
  have hW' : G.IsNClique 4 (insert x (W.erase a)) := by
    have h3 : G.IsNClique 3 (W.erase a) := by
      refine ⟨hW.isClique.subset (by simp), ?_⟩
      rw [card_erase_of_mem ha, hW.card_eq]
    exact h3.insert (key x hx hx3)
  have hy' : y ∉ insert x (W.erase a) := by
    simp only [mem_insert, not_or]
    exact ⟨hxy.ne', fun h => hy (mem_of_mem_erase h)⟩
  have h4 := hQ.le_three hW' hy'
  have h5 : (insert x (W.erase a)).filter (fun z => G.Adj y z) = insert x (W.erase a) := by
    apply filter_true_of_mem
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hxy.symm
    · exact key y hy hy3 z hz
  unfold dg at h4
  rw [h5, hW'.card_eq] at h4
  omega

theorem pr_clique {W : Finset V} (hW : G.IsNClique 4 W) : pr G W W = 12 := by
  have : ∀ x ∈ W, dg G x W = 3 := by
    intro x hx
    have : W.filter (fun y => G.Adj x y) = W.erase x := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2.ne', h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, hW.isClique hx h2 h1.symm⟩
    rw [dg, this, card_erase_of_mem hx, hW.card_eq]
  rw [pr, sum_congr rfl this, sum_const, hW.card_eq]; rfl

/-- Turán's theorem inside `S`. -/
theorem pr_cliqueFree (S : Finset V) (h : ∀ W ⊆ S, ¬ G.IsNClique 4 W) :
    pr G S S ≤ 2 * (S.card ^ 2 / 3) := by
  let H := G.induce (S : Set V)
  have hf : H.CliqueFree (3 + 1) := by
    intro W hW
    refine h (W.map (Function.Embedding.subtype _)) ?_ ?_
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    · have := hW.map (f := Function.Embedding.subtype _)
      refine this.mono ?_
      intro x y hxy
      rw [SimpleGraph.map_adj] at hxy
      obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
      exact huv
  classical
  have h1 := hf.card_edgeFinset_le
  rw [SimpleGraph.turanNumber_three] at h1
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∀ x : (S : Set V), H.degree x = dg G x S := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, dg,
      ← card_map (Function.Embedding.subtype (· ∈ (S : Set V)))]
    congr 1
    ext y
    simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.subtype_apply, mem_filter]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
    · rintro ⟨hy, hxy⟩; exact ⟨⟨y, hy⟩, hxy, rfl⟩
  have h4 : pr G S S = ∑ x : (S : Set V), H.degree x := by
    simp only [h3, pr]
    exact (sum_coe_sort S (fun x => dg G x S)).symm
  have h5 : Fintype.card (S : Set V) = S.card := by simp
  rw [h5] at h1
  rw [h4, h2]
  omega

theorem sq_step (m : ℕ) : (m + 1) ^ 2 / 3 = m ^ 2 / 3 + (2 * m + 2) / 3 := by
  obtain ⟨k, s, hs, rfl⟩ : ∃ k s, s < 3 ∧ m = 3 * k + s := ⟨m / 3, m % 3, by omega, by omega⟩
  have e1 : (3 * k + s + 1) ^ 2 = 3 * (3 * k ^ 2 + 2 * k * (s + 1)) + (s + 1) ^ 2 := by ring
  have e2 : (3 * k + s) ^ 2 = 3 * (3 * k ^ 2 + 2 * k * s) + s ^ 2 := by ring
  rw [e1, e2]
  interval_cases s <;> omega

theorem sq_step4 (m : ℕ) : (m + 4) ^ 2 / 3 = m ^ 2 / 3 + 2 * m + 3 + (2 * m + 8) / 3 := by
  have h1 := sq_step m
  have h2 : (m + 2) ^ 2 / 3 = (m + 1) ^ 2 / 3 + (2 * (m + 1) + 2) / 3 := sq_step (m + 1)
  have h3 : (m + 3) ^ 2 / 3 = (m + 2) ^ 2 / 3 + (2 * (m + 2) + 2) / 3 := sq_step (m + 2)
  have h4 : (m + 4) ^ 2 / 3 = (m + 3) ^ 2 / 3 + (2 * (m + 3) + 2) / 3 := sq_step (m + 3)
  have h5 : (2 * m + 2) / 3 + (2 * (m + 1) + 2) / 3 + (2 * (m + 2) + 2) / 3 = 2 * m + 3 := by
    obtain h | h | h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    all_goals omega
  have h6 : 2 * (m + 3) + 2 = 2 * m + 8 := by ring
  rw [h6] at h4
  omega

/-- facts about a `K₄` inside `S`. `X` is the set of vertices with three neighbours in it. -/
theorem step (hQ : Q G) {S W : Finset V} (hWS : W ⊆ S) (hW : G.IsNClique 4 W) :
    ∃ X : Finset V, X ⊆ S \ W ∧ (∀ y ∈ X, 3 ≤ dg G y W) ∧
      pr G S S = 12 + 2 * pr G (S \ W) W + pr G (S \ W) (S \ W) ∧
      pr G (S \ W) W ≤ 2 * (S \ W).card + X.card ∧
      (∀ v ∈ S \ W, dg G v W = 0 → pr G (S \ W) W + 2 ≤ 2 * (S \ W).card + X.card) ∧
      ∀ y ∈ X, dg G y S + X.card + 1 ≤ S.card := by
  refine ⟨(S \ W).filter (fun x => 3 ≤ dg G x W), filter_subset _ _,
    fun y hy => (mem_filter.1 hy).2, ?_, ?_, ?_, ?_⟩
  · have := pr_split G (disjoint_sdiff (s := W) (t := S))
    rwa [union_sdiff_of_subset hWS, pr_clique hW] at this
  · rw [card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have := hQ.le_three hW (mem_sdiff.1 hx).2
    split_ifs <;> omega
  · intro v hv hv0
    rw [card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, pr,
      ← add_sum_erase _ _ hv, ← add_sum_erase _ _ hv, hv0]
    have : ∑ x ∈ (S \ W).erase v, dg G x W ≤
        ∑ x ∈ (S \ W).erase v, (2 + if 3 ≤ dg G x W then 1 else 0) := by
      apply sum_le_sum
      intro x hx
      have := hQ.le_three hW (mem_sdiff.1 (mem_of_mem_erase hx)).2
      split_ifs <;> omega
    simp only [show ¬ 3 ≤ 0 by omega, ite_false]
    omega
  · intro y hy
    set X := (S \ W).filter (fun x => 3 ≤ dg G x W) with hX
    obtain ⟨a, ha, h⟩ := hQ W hW
    have hy' := mem_filter.1 hy
    have hyW := (mem_sdiff.1 hy'.1).2
    have haX : a ∉ X := fun h => (mem_sdiff.1 (mem_filter.1 h).1).2 ha
    have hd : Disjoint (S.filter (fun z => G.Adj y z)) (insert a X) := by
      rw [disjoint_left]
      intro z hz hz'
      have hz2 := (mem_filter.1 hz).2
      rcases mem_insert.1 hz' with rfl | hz'
      · exact h y hyW hy'.2 hz2
      · have hz'' := mem_filter.1 hz'
        exact hQ.indep hW hyW (mem_sdiff.1 hz''.1).2 hy'.2 hz''.2 hz2
    have hs : S.filter (fun z => G.Adj y z) ∪ insert a X ⊆ S := by
      apply union_subset (filter_subset _ _)
      apply insert_subset (hWS ha)
      exact (filter_subset _ _).trans sdiff_subset
    have := card_le_card hs
    rw [card_union_of_disjoint hd, card_insert_of_notMem haX] at this
    unfold dg
    omega

/-- A graph with property `Q` has at most one edge more than the Turán graph. -/
theorem boundC (hQ : Q G) : ∀ (n : ℕ) (S : Finset V), S.card = n →
    pr G S S ≤ 2 * (n ^ 2 / 3) + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    by_cases hf : ∀ W ⊆ S, ¬ G.IsNClique 4 W
    · have := pr_cliqueFree S hf
      rw [hS] at this; omega
    push Not at hf
    obtain ⟨W, hWS, hW⟩ := hf
    obtain ⟨X, hX, -, h1, h2, -, h4⟩ := step hQ hWS hW
    have hm : (S \ W).card + 4 = n := by
      have := card_sdiff_add_card_eq_card hWS
      rw [hW.card_eq] at this; omega
    have hXc := card_le_card hX
    set m := (S \ W).card with hmdef
    have hs4 := sq_step4 m
    by_cases hm0 : m = 0
    · have hE : S \ W = ∅ := card_eq_zero.1 (by rw [← hmdef]; exact hm0)
      have h5 : pr G (S \ W) W = 0 := by rw [hE]; simp [pr]
      have h6 : pr G (S \ W) (S \ W) = 0 := by rw [hE]; simp [pr]
      rw [h5, h6] at h1
      rw [← hm, hm0]
      omega
    by_cases hx : 3 * X.card + 1 ≤ 2 * m
    · have h5 := ih m (by omega) (S \ W) rfl
      rw [← hm, hs4]
      omega
    · obtain ⟨y, hy⟩ : X.Nonempty := by rw [← card_pos]; omega
      have hyS : y ∈ S := (mem_sdiff.1 (hX hy)).1
      have h5 := ih (m + 3) (by omega) (S.erase y) (by rw [card_erase_of_mem hyS]; omega)
      have h6 := pr_erase G hyS
      have h7 := h4 y hy
      have h8 := sq_step (m + 3)
      rw [show m + 3 + 1 = m + 4 by omega] at h8
      rw [← hm, h8]
      omega

/-- With a vertex that has no neighbour in some `K₄` there are fewer edges than in `T(n,3)`. -/
theorem boundD (hQ : Q G) {W : Finset V} (hW : G.IsNClique 4 W) {v : V} (hv : v ∉ W)
    (hv0 : dg G v W = 0) : ∀ (n : ℕ) (S : Finset V), S.card = n → W ⊆ S → v ∈ S →
    pr G S S + 2 ≤ 2 * (n ^ 2 / 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hWS hvS
    obtain ⟨X, hX, hX3, h1, -, h3, h4⟩ := step hQ hWS hW
    have hm : (S \ W).card + 4 = n := by
      have := card_sdiff_add_card_eq_card hWS
      rw [hW.card_eq] at this; omega
    have hvM : v ∈ S \ W := mem_sdiff.2 ⟨hvS, hv⟩
    have h3 := h3 v hvM hv0
    have hm1 : 0 < (S \ W).card := card_pos.2 ⟨v, hvM⟩
    have h5 := boundC hQ _ (S \ W) rfl
    set m := (S \ W).card with hmdef
    have hs4 := sq_step4 m
    by_cases hx : 3 * X.card + 1 ≤ 2 * m
    · rw [← hm, hs4]
      omega
    · obtain ⟨y, hy⟩ : X.Nonempty := by rw [← card_pos]; omega
      have hyS : y ∈ S := (mem_sdiff.1 (hX hy)).1
      have hyW : y ∉ W := (mem_sdiff.1 (hX hy)).2
      have hyv : v ≠ y := by
        rintro rfl
        have := hX3 v hy
        omega
      have h5 := ih (m + 3) (by omega) (S.erase y) (by rw [card_erase_of_mem hyS]; omega)
        (fun w hw => mem_erase.2 ⟨fun h => hyW (h ▸ hw), hWS hw⟩) (mem_erase.2 ⟨hyv, hvS⟩)
      have h6 := pr_erase G hyS
      have h7 := h4 y hy
      have h8 := sq_step (m + 3)
      rw [show m + 3 + 1 = m + 4 by omega] at h8
      rw [← hm, h8]
      omega

end Extremal

section Final

theorem k4_vertices {V : Type*} [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    (h : G.IsNClique 4 W) : ∃ a b c d, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧
      G.Adj b d ∧ G.Adj c d ∧ W = {a, b, c, d} := by
  obtain ⟨a, ha⟩ : W.Nonempty := by rw [← card_pos, h.card_eq]; omega
  have h3 : (W.erase a).card = 3 := by rw [card_erase_of_mem ha, h.card_eq]
  obtain ⟨b, c, d, bc, bd, cd, he⟩ := card_eq_three.1 h3
  have hW : W = {a, b, c, d} := by rw [← insert_erase ha, he]
  have hm : ∀ x ∈ ({b, c, d} : Finset V), x ∈ W ∧ a ≠ x := by
    intro x hx
    rw [← he, mem_erase] at hx
    exact ⟨hx.2, hx.1.symm⟩
  have hb := hm b (by simp)
  have hc := hm c (by simp)
  have hd := hm d (by simp)
  exact ⟨a, b, c, d, h.isClique ha hb.1 hb.2, h.isClique ha hc.1 hc.2, h.isClique ha hd.1 hd.2,
    h.isClique hb.1 hc.1 bc, h.isClique hb.1 hd.1 bd, h.isClique hc.1 hd.1 cd, hW⟩

/-- three residues without an induced path, before and after a move: impossible. -/
theorem residues {x y u w : ℕ} (hx : x < 3) (hy : y < 3) (hu : u < 3) (hw : w < 3) (h : u ≠ w)
    (a1 : x ≠ u → u ≠ y → x ≠ y) (a2 : u ≠ x → x ≠ y → u ≠ y) (a3 : u ≠ y → y ≠ x → u ≠ x)
    (b1 : x ≠ w → w ≠ y → x ≠ y) (b2 : w ≠ x → x ≠ y → w ≠ y) (b3 : w ≠ y → y ≠ x → w ≠ x) :
    False := by
  interval_cases x <;> interval_cases y <;> interval_cases u <;> interval_cases w <;> simp_all

theorem dg_four {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    dg G x {a, b, c, d} = (if G.Adj x a then 1 else 0) + ((if G.Adj x b then 1 else 0) +
      ((if G.Adj x c then 1 else 0) + if G.Adj x d then 1 else 0)) := by
  rw [dg, card_filter, sum_insert (by simp [ab, ac, ad]), sum_insert (by simp [bc, bd]),
    sum_insert (by simp [cd]), sum_singleton]

/-- What the local lemma says about a `K₄` of a connected graph with `mob G = 2`. -/
theorem clique_facts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc : G.Connected) (hm : mob G = 2) {W : Finset V}
    (hW : G.IsNClique 4 W) :
    (∃ v, v ∉ W ∧ dg G v W = 0) ∧ ∃ a ∈ W, ∀ x, x ∉ W → 3 ≤ dg G x W → ¬ G.Adj x a := by
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := k4_vertices hW
  obtain ⟨v, T, S, g⟩ := exists_sys hm ab ac ad bc bd cd
  obtain ⟨⟨e1, e2, e3, e4⟩, a', ha', h⟩ := local_lemma hc S g
  have f : ∀ w, 2 ≤ G.dist w v → v ≠ w ∧ ¬ G.Adj v w := by
    intro w hw
    constructor
    · rintro rfl; simp at hw
    · intro h; rw [d1 h.symm] at hw; omega
  constructor
  · refine ⟨v, ?_, ?_⟩
    · simp [(f a e1).1, (f b e2).1, (f c e3).1, (f d e4).1]
    · rw [dg_four ab.ne ac.ne ad.ne bc.ne bd.ne cd.ne]
      simp [(f a e1).2, (f b e2).2, (f c e3).2, (f d e4).2]
  · refine ⟨a', by simp only [mem_insert, mem_singleton]; exact ha', fun x hx h3 => ?_⟩
    simp only [mem_insert, mem_singleton, not_or] at hx
    refine h x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 ?_
    rw [dg_four ab.ne ac.ne ad.ne bc.ne bd.ne cd.ne] at h3
    unfold Three
    by_cases p : G.Adj x a <;> by_cases q : G.Adj x b <;> by_cases r : G.Adj x c <;>
      by_cases s : G.Adj x d <;> simp [p, q, r, s] at h3 ⊢

theorem turan_edges (n : ℕ) : (SimpleGraph.turanGraph n 3).edgeSet.ncard = n ^ 2 / 3 := by
  rw [← SimpleGraph.turanNumber_three, SimpleGraph.turanNumber, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]

/-- The mobile general position number of `T(n,3)` is two for `n ≥ 4`. -/
theorem mob_turanGraph {n : ℕ} (hn : 4 ≤ n) : mob (SimpleGraph.turanGraph n 3) = 2 := by
  have h2 : 2 ≤ mob (SimpleGraph.turanGraph n 3) := by
    refine (two_le_mob (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) ?_).1
    simp [SimpleGraph.turanGraph_adj]
  refine le_antisymm ?_ h2
  by_contra hlt
  have hne : {k | ∃ S : Finset (Fin n), S.card = k ∧
      IsMobile (SimpleGraph.turanGraph n 3) S}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : mob (SimpleGraph.turanGraph n 3) = 0 := by rw [mob, h]; simp
    omega
  obtain ⟨S, hS, hg, l, hl, hv⟩ := Nat.sSup_mem hne bdd
  change S.card = mob _ at hS
  -- no induced path on three vertices
  have np : ∀ T : Finset (Fin n), IsGenPos (SimpleGraph.turanGraph n 3) T →
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ z → (x : ℕ) % 3 ≠ y % 3 → (y : ℕ) % 3 ≠ z % 3 →
      (x : ℕ) % 3 ≠ z % 3 := by
    intro T hT x hx y hy z hz hxz h1 h2 h3
    exact not_genPos_path hx hy hz hxz h1 h2 (fun h => (SimpleGraph.turanGraph_adj.1 h) h3) hT
  cases l with
  | nil =>
    have hall : ∀ v, v ∈ S := by
      intro v
      obtain ⟨S', h1, h2⟩ := hv v
      simp only [List.mem_singleton] at h1
      exact h1 ▸ h2
    have := np S hg ⟨0, by omega⟩ (hall _) ⟨1, by omega⟩ (hall _) ⟨3, by omega⟩ (hall _)
      (by simp) (by simp) (by simp)
    simp at this
  | cons S' l =>
    rw [List.isChain_cons_cons] at hl
    obtain ⟨⟨-, hg', u, hu, u', hu', hadj, rfl⟩, -⟩ := hl
    have hcard : 1 < (S.erase u).card := by rw [card_erase_of_mem hu]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hcard
    have hxu := (mem_erase.1 hx).1
    have hyu := (mem_erase.1 hy).1
    have hxS := (mem_erase.1 hx).2
    have hyS := (mem_erase.1 hy).2
    have hxu' : x ≠ u' := fun h => hu' (h ▸ hxS)
    have hyu' : y ≠ u' := fun h => hu' (h ▸ hyS)
    have hx' := mem_insert_of_mem (b := u') hx
    have hy' := mem_insert_of_mem (b := u') hy
    have hu'' := mem_insert_self u' (S.erase u)
    rw [SimpleGraph.turanGraph_adj] at hadj
    have a1 := np S hg x hxS u hu y hyS hxy
    have a2 := np S hg u hu x hxS y hyS hyu.symm
    have a3 := np S hg u hu y hyS x hxS hxu.symm
    have b1 := np _ hg' x hx' u' hu'' y hy' hxy
    have b2 := np _ hg' u' hu'' x hx' y hy' hyu'.symm
    have b3 := np _ hg' u' hu'' y hy' x hx' hxu'.symm
    exact residues (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) hadj a1 a2 a3 b1 b2 b3

/-- For `n = 3` the graph `T(3,3) = K₃` has mobile general position number three, so the printed
range `n ≥ 3` has to be read as `n ≥ 4`. -/
theorem mob_turanGraph_three : mob (SimpleGraph.turanGraph 3 3) = 3 := by
  have hg : IsGenPos (SimpleGraph.turanGraph 3 3) univ := by
    have : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [this]
    have h1 : (SimpleGraph.turanGraph 3 3).Adj 0 1 := by simp [SimpleGraph.turanGraph_adj]
    have h2 : (SimpleGraph.turanGraph 3 3).Adj 0 2 := by simp [SimpleGraph.turanGraph_adj]
    have h3 : (SimpleGraph.turanGraph 3 3).Adj 1 2 := by simp [SimpleGraph.turanGraph_adj]
    apply genPos_triple <;> rw [d1 h1, d1 h2, d1 h3] <;> omega
  have hm : IsMobile (SimpleGraph.turanGraph 3 3) univ :=
    ⟨hg, [], .singleton _, fun v => ⟨univ, by simp, mem_univ v⟩⟩
  apply le_antisymm
  · refine csSup_le ⟨_, univ, rfl, hm⟩ ?_
    rintro k ⟨S, rfl, -⟩
    simpa using card_le_univ S
  · simpa using le_mob hm

/-- Conjecture 3.4 holds for all `n ≥ 4`. -/
theorem solution : Statement := by
  classical
  intro n hn
  refine ⟨mob_turanGraph hn, fun G hm => ?_⟩
  have hG : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  by_cases hf : G.CliqueFree (3 + 1)
  · have h1 := hf.card_edgeFinset_le
    rw [Fintype.card_fin, SimpleGraph.turanNumber_three] at h1
    rw [turan_edges, hG]
    refine ⟨h1, fun h => ?_⟩
    have hmax : G.IsTuranMaximal 3 := by
      refine ⟨hf, fun {H} _ hH => ?_⟩
      have h2 := hH.card_edgeFinset_le
      rw [Fintype.card_fin, SimpleGraph.turanNumber_three] at h2
      rw [h]; convert h2
    have := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph (by omega)).1 hmax
    rwa [Fintype.card_fin] at this
  · -- a `K₄` forces strictly fewer edges
    simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hf
    obtain ⟨W, hW⟩ := hf
    obtain ⟨a, b, c, d, ab, -⟩ := k4_vertices hW
    have hc : G.Connected := by
      by_contra hcon
      have := (two_le_mob ab).2 hcon
      omega
    have hQ : Q G := fun W hW => (clique_facts hc hm hW).2
    obtain ⟨v, hv, hv0⟩ := (clique_facts hc hm hW).1
    have hb := boundD hQ hW hv hv0 n univ (by simp) (subset_univ _) (mem_univ _)
    have he : pr G univ univ = 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges, pr]
      refine sum_congr rfl fun x _ => ?_
      rw [dg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rw [he] at hb
    rw [turan_edges, hG]
    exact ⟨by omega, fun h => by omega⟩

end Final

end Swarm
