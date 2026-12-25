import Mathlib
namespace Swarm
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
    · simp only [Q, h, if_true, show i < j2 by omega]; exact hQ' i (by omega)
    · have := hQ' i (by omega)
      rw [h, hQl] at this
      simp only [Q, show i < j2 by omega, if_true, h, lt_irrefl, if_false]; exact this
    · simp only [Q, show ¬ i < j2 by omega, show ¬ i + 1 < j2 by omega, if_false]; exact hP i hi
  have hQ0' : Q 0 = c := by simp only [Q, show 0 < j2 by omega, if_true, hQ0]
  have hQP : ∀ i, j2 ≤ i → Q i = P i := by
    intro i hi; simp only [Q, show ¬ i < j2 by omega, if_false]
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
  have t0 : T a c d := (((g.s2 S).s3 S)).s2 S |>.s2 S |>.t |> fun h => by
    first
    | exact h
    | exact S.sw2 h
  have t1 : T (P (0 + (j2 - 1))) c d := slide S hP 0 (j2 - 1) (by omega) (by rw [h0]; exact t0) (by
    intro i hi hi'
    rw [(hj2.2.2 i (by omega)).1 (by omega), (hj3.2.2 i (by omega)).1 (by omega), d1 g.cd]
    omega)
  rw [zero_add] at t1
  have t2 : T (Q 1) (P (j2 - 1)) d := by
    refine S.step (S.sw1 t1) hcq ?_ ?_ ?_ ?_ ?_ <;>
    rw [hdq] <;> rw [hcomm (P (j2 - 1)) (Q 1)] <;> try rw [hcomm (P (j2 - 1)) d]
    all_goals try rw [(hj3.2.2 (j2 - 1) (by omega)).1 (by omega)]
    all_goals omega
  have t3 : T w (P (j2 - 1)) (Q 1) := by
    have hh : T d (P (j2 - 1)) (Q 1) := S.sw1 (S.sw2 (S.sw1 t2))
    have q1 := hwP (j2 - 1) (by omega) le_rfl
    refine S.step hh hwd ?_ ?_ ?_ ?_ ?_ <;>
    rw [hcomm _ w] <;> try rw [hcomm (Q 1) w]
    all_goals try rw [hcomm (P (j2 - 1)) (Q 1)]
    all_goals try rw [hwq]
    all_goals try rw [q1]
    all_goals omega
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
end Swarm
