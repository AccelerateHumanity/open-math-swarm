import Mathlib
namespace Swarm
open Finset Classical

set_option linter.unusedSectionVars false

/-- `HasWalk D l u v`: there is a directed walk with exactly `l` arcs from `u` to `v`. -/
def HasWalk {V : Type*} (D : Digraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | l + 1, u, v => ∃ w, HasWalk D l u w ∧ D.Adj w v

/-- A digraph is strong if there is a directed walk from every vertex to every vertex. -/
def Strong {V : Type*} (D : Digraph V) : Prop := ∀ u v, ∃ l, HasWalk D l u v

/-- The directed distance: the least length of a directed walk from `u` to `v`. -/
noncomputable def ddist {V : Type*} (D : Digraph V) (u v : V) : ℕ := sInf {l | HasWalk D l u v}

/-- Out-degree. -/
noncomputable def outDeg {V : Type*} (D : Digraph V) (v : V) : ℕ := Set.ncard {w | D.Adj v w}

/-- In-degree. -/
noncomputable def inDeg {V : Type*} (D : Digraph V) (v : V) : ℕ := Set.ncard {w | D.Adj w v}

/-- A (loopless) digraph is Eulerian if it is strong and every vertex has equal in- and
out-degree. Multiple arcs cannot occur in Mathlib's `Digraph`; opposite arcs may. -/
def Eulerian {V : Type*} (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ Strong D ∧ ∀ v, outDeg D v = inDeg D v

/-- The minimum degree `min_v min (deg⁺ v) (deg⁻ v)`. -/
noncomputable def minDeg {V : Type*} (D : Digraph V) : ℕ := ⨅ v, min (outDeg D v) (inDeg D v)

/-- The eccentricity `max_x d(v,x)`. -/
noncomputable def ecc {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  univ.sup fun x => ddist D v x

/-- The average eccentricity. -/
noncomputable def avec {V : Type*} [Fintype V] (D : Digraph V) : ℝ :=
  (∑ v, (ecc D v : ℝ)) / Fintype.card V

/-- Conjecture 4.1 of F. J. Osaye, "On the average eccentricity of Eulerian and bipartite Eulerian
digraphs" (arXiv:2611.12951): there is an absolute constant `c` such that every Eulerian digraph
`D` of order `n` and minimum degree `δ` satisfies `avec(D) ≤ 3n/(δ+2) + c`. -/
def Statement : Prop :=
  ∃ c : ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V), Eulerian D →
    avec D ≤ 3 * (Fintype.card V : ℝ) / ((minDeg D : ℝ) + 2) + c

/-! ### Counting at distance layers -/

/-- Abstract distance data of an Eulerian digraph: arc relation `r`, distance `d`,
all degrees at least `N - 1`. The axioms are invariant under reversing all arcs. -/
structure DD {V : Type*} [Fintype V] (r : V → V → Prop) (d : V → V → ℕ) (N : ℕ) : Prop where
  irr : ∀ x, ¬ r x x
  self : ∀ x, d x x = 0
  tri : ∀ x y z, d x z ≤ d x y + d y z
  step : ∀ x y, r x y → d x y ≤ 1
  pred : ∀ x y s, d x y = s + 1 → ∃ z, d x z = s ∧ r z y
  succ : ∀ x y s, d x y = s + 1 → ∃ z, r x z ∧ d z y = s
  eq0 : ∀ x y, d x y = 0 → x = y
  deg : ∀ x, N ≤ #{y | r x y} + 1
  bal : ∀ x, #{y | r x y} = #{y | r y x}

variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : V → V → ℕ} {N : ℕ}

lemma DD.flip (h : DD r d N) : DD (fun x y => r y x) (fun x y => d y x) N where
  irr := h.irr
  self := h.self
  tri x y z := by have := h.tri z y x; omega
  step x y := h.step y x
  pred x y s hs := by obtain ⟨z, a, b⟩ := h.succ _ _ _ hs; exact ⟨z, b, a⟩
  succ x y s hs := by obtain ⟨z, a, b⟩ := h.pred _ _ _ hs; exact ⟨z, b, a⟩
  eq0 x y e := (h.eq0 y x e).symm
  deg x := by have := h.deg x; have := h.bal x; omega
  bal x := (h.bal x).symm

/-- Number of arcs from `A` to `B`. -/
noncomputable def m (r : V → V → Prop) (A B : Finset V) : ℕ := ∑ a ∈ A, #{b ∈ B | r a b}

lemma m_comm (A B : Finset V) : m r A B = ∑ b ∈ B, #{a ∈ A | r a b} := by
  unfold m
  simp only [card_filter]
  exact sum_comm

lemma DD.cut (h : DD r d N) (X : Finset V) : m r X Xᶜ = m r Xᶜ X := by
  have h1 : ∑ x ∈ X, #{y | r x y} = m r X X + m r X Xᶜ := by
    unfold m
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [card_filter]
    exact (sum_add_sum_compl X _).symm
  have h2 : ∑ x ∈ X, #{y | r y x} = m r X X + m r Xᶜ X := by
    rw [m_comm, m_comm, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [card_filter]
    exact (sum_add_sum_compl X _).symm
  have h3 : ∑ x ∈ X, #{y | r x y} = ∑ x ∈ X, #{y | r y x} := sum_congr rfl fun x _ => h.bal x
  omega

/-- Counting at one layer `L`, with previous layer `P` and next layer `Q`. -/
lemma DD.layer (h : DD r d N) (X L P Q : Finset V) (hLX : L ⊆ X) (hL : L.Nonempty)
    (hin : ∀ a b, a ∉ X → b ∈ X → r a b → a ∈ P ∧ b ∈ L)
    (hout : ∀ a b, a ∈ L → b ∈ X → r a b → b ∈ L ∨ b ∈ Q) (hPX : ∀ p ∈ P, p ∉ X) :
    N ≤ #P + #L + #Q ∧ (#P + #L + #Q ≤ N →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → r a b) ∧ (∀ a ∈ P, ∀ b ∈ L, r a b) ∧
      (∀ a ∈ L, ∀ b ∈ Q, a ≠ b → r a b) ∧ (∀ a b, a ∈ X → b ∉ X → r a b → a ∈ L)) := by
  have hLpos : 0 < #L := hL.card_pos
  -- arcs into X
  have e1 : m r Xᶜ X = ∑ b ∈ L, #{a ∈ P | r a b} := by
    rw [m_comm]
    rw [← sum_subset hLX]
    · refine sum_congr rfl fun b hb => ?_
      congr 1; ext a
      simp only [mem_filter, mem_compl]
      constructor
      · rintro ⟨ha, hr⟩; exact ⟨(hin a b ha (hLX hb) hr).1, hr⟩
      · rintro ⟨ha, hr⟩; exact ⟨hPX a ha, hr⟩
    · intro b hb hbL
      rw [card_eq_zero, filter_eq_empty_iff]
      intro a ha hr
      exact hbL (hin a b (by simpa using ha) hb hr).2
  have i1 : ∀ b ∈ L, #{a ∈ P | r a b} ≤ #P := fun b _ => card_filter_le _ _
  have i2 : ∀ a ∈ L, #{b ∈ X | r a b} ≤ #((L ∪ Q).erase a) := by
    intro a ha
    apply card_le_card
    intro b hb
    rw [mem_filter] at hb
    rw [mem_erase, mem_union]
    exact ⟨fun e => h.irr a (e ▸ hb.2), hout a b ha hb.1 hb.2⟩
  have i2' : ∀ a ∈ L, #((L ∪ Q).erase a) + 1 ≤ #L + #Q := by
    intro a ha
    rw [card_erase_add_one (mem_union_left _ ha)]
    exact card_union_le _ _
  have e3 : m r X Xᶜ = ∑ a ∈ L, #{b ∈ Xᶜ | r a b} + ∑ a ∈ X \ L, #{b ∈ Xᶜ | r a b} := by
    unfold m; rw [add_comm, sum_sdiff hLX]
  have e4 : ∀ a, #{y | r a y} = #{b ∈ X | r a b} + #{b ∈ Xᶜ | r a b} := by
    intro a; simp only [card_filter]; exact (sum_add_sum_compl X _).symm
  have hc := h.cut X
  have s1 : ∑ b ∈ L, #{a ∈ P | r a b} ≤ #L * #P := by
    simpa using sum_le_sum i1
  have s0 : #L * N ≤ ∑ a ∈ L, (#{b ∈ X | r a b} + #{b ∈ Xᶜ | r a b} + 1) := by
    have : ∀ a ∈ L, N ≤ #{b ∈ X | r a b} + #{b ∈ Xᶜ | r a b} + 1 := fun a _ => by
      rw [← e4]; exact h.deg a
    simpa using sum_le_sum this
  have s2 : ∑ a ∈ L, (#{b ∈ X | r a b} + 1) ≤ #L * (#L + #Q) := by
    have : ∀ a ∈ L, #{b ∈ X | r a b} + 1 ≤ #L + #Q := fun a ha => by
      have := i2 a ha; have := i2' a ha; omega
    simpa using sum_le_sum this
  have s3 : ∑ a ∈ L, (#{b ∈ X | r a b} + #{b ∈ Xᶜ | r a b} + 1)
      = ∑ a ∈ L, (#{b ∈ X | r a b} + 1) + ∑ a ∈ L, #{b ∈ Xᶜ | r a b} := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
  have ex : #L * (#P + #L + #Q) = #L * #P + #L * (#L + #Q) := by ring
  have tot : #L * N ≤ #L * (#P + #L + #Q) := by omega
  refine ⟨Nat.le_of_mul_le_mul_left tot hLpos, fun hle => ?_⟩
  have tot2 : #L * (#P + #L + #Q) ≤ #L * N := Nat.mul_le_mul_left _ hle
  have t1 : ∑ b ∈ L, #{a ∈ P | r a b} = ∑ b ∈ L, #P := by
    simp only [sum_const, smul_eq_mul]; omega
  have t2 : ∑ a ∈ L, (#{b ∈ X | r a b} + 1) = ∑ a ∈ L, (#L + #Q) := by
    simp only [sum_const, smul_eq_mul]; omega
  have t3 : ∑ a ∈ X \ L, #{b ∈ Xᶜ | r a b} = 0 := by omega
  have t1' := (sum_eq_sum_iff_of_le i1).1 t1
  have t2' := (sum_eq_sum_iff_of_le (fun a ha => by
      have := i2 a ha; have := i2' a ha; omega)).1 t2
  have full : ∀ a ∈ L, ∀ b ∈ (L ∪ Q).erase a, r a b := by
    intro a ha b hb
    have hs : ({b ∈ X | r a b} : Finset V) ⊆ (L ∪ Q).erase a := by
      intro b hb
      rw [mem_filter] at hb
      rw [mem_erase, mem_union]
      exact ⟨fun e => h.irr a (e ▸ hb.2), hout a b ha hb.1 hb.2⟩
    have := eq_of_subset_of_card_le hs (by have := i2' a ha; have := t2' a ha; omega)
    rw [← this] at hb
    exact (mem_filter.1 hb).2
  refine ⟨fun a ha b hb ne => full a ha b (mem_erase.2 ⟨ne.symm, mem_union_left _ hb⟩), ?_,
    fun a ha b hb ne => full a ha b (mem_erase.2 ⟨ne.symm, mem_union_right _ hb⟩), ?_⟩
  · intro a ha b hb
    have := filter_eq_self.1 (eq_of_subset_of_card_le (filter_subset _ _) (t1' b hb).ge)
    exact this a ha
  · intro a b ha hb hr
    by_contra hn
    have := sum_eq_zero_iff.1 t3 a (mem_sdiff.2 ⟨ha, hn⟩)
    rw [card_eq_zero, filter_eq_empty_iff] at this
    exact this (by simpa using hb) hr

/-- Level `t` from `w` inside `Z`. -/
noncomputable def lev (d : V → V → ℕ) (w : V) (Z : Finset V) (t : ℕ) : Finset V :=
  {x ∈ Z | d w x = t}

lemma mem_lev {w x : V} {Z : Finset V} {t : ℕ} : x ∈ lev d w Z t ↔ x ∈ Z ∧ d w x = t := by
  simp [lev]

/-- `U` is the part of the outside of `Z` that hangs above level `s`. -/
def Above (r : V → V → Prop) (d : V → V → ℕ) (w : V) (Z U : Finset V) (s : ℕ) : Prop :=
  (∀ x ∈ U, x ∉ Z) ∧
  (∀ x y, x ∈ U → y ∈ Z → (r x y ∨ r y x) → s < d w y) ∧
  (∀ x y, x ∉ U → x ∉ Z → y ∈ Z → (r x y ∨ r y x) → d w y < s) ∧
  (∀ x y, x ∈ U → y ∉ Z → y ∉ U → ¬ (r x y ∨ r y x))

/-- The set beyond level `s`. -/
noncomputable def bey (d : V → V → ℕ) (w : V) (Z U : Finset V) (s : ℕ) : Finset V :=
  {x ∈ Z | s ≤ d w x} ∪ U

lemma DD.triple (h : DD r d N) {w : V} {Z U : Finset V} {s : ℕ} (hs : 1 ≤ s)
    (hU : Above r d w Z U s) (hne : (lev d w Z s).Nonempty) :
    N ≤ #(lev d w Z (s-1)) + #(lev d w Z s) + #(lev d w Z (s+1)) ∧
    (#(lev d w Z (s-1)) + #(lev d w Z s) + #(lev d w Z (s+1)) ≤ N →
      (∀ a ∈ lev d w Z s, ∀ b ∈ lev d w Z s, a ≠ b → r a b) ∧
      (∀ a ∈ lev d w Z (s-1), ∀ b ∈ lev d w Z s, r a b) ∧
      (∀ a ∈ lev d w Z s, ∀ b ∈ lev d w Z (s+1), r a b) ∧
      (∀ a b, a ∈ bey d w Z U s → b ∉ bey d w Z U s → r a b → a ∈ lev d w Z s)) ∧
    (∀ a b, a ∉ bey d w Z U s → b ∈ bey d w Z U s → r a b →
      a ∈ lev d w Z (s-1) ∧ b ∈ lev d w Z s) ∧
    (∀ a b, a ∈ lev d w Z s → b ∈ bey d w Z U s → r a b →
      b ∈ lev d w Z s ∨ b ∈ lev d w Z (s+1)) := by
  obtain ⟨u1, u2, u3, u4⟩ := hU
  have st : ∀ a b, r a b → d w b ≤ d w a + 1 := fun a b hr => by
    have := h.tri w a b; have := h.step a b hr; omega
  have hin : ∀ a b, a ∉ bey d w Z U s → b ∈ bey d w Z U s → r a b →
      a ∈ lev d w Z (s-1) ∧ b ∈ lev d w Z s := by
    intro a b ha hb hr
    simp only [bey, mem_union, mem_filter, not_or, not_and, not_le] at ha hb
    simp only [mem_lev]
    have := st a b hr
    rcases hb with ⟨hb, hb'⟩ | hb
    · by_cases haZ : a ∈ Z
      · have := ha.1 haZ
        exact ⟨⟨haZ, by omega⟩, hb, by omega⟩
      · have := u3 a b ha.2 haZ hb (Or.inl hr); omega
    · by_cases haZ : a ∈ Z
      · have := u2 b a hb haZ (Or.inr hr); have := ha.1 haZ; omega
      · exact absurd (Or.inr hr) (u4 b a hb haZ ha.2)
  have hout : ∀ a b, a ∈ lev d w Z s → b ∈ bey d w Z U s → r a b →
      b ∈ lev d w Z s ∨ b ∈ lev d w Z (s+1) := by
    intro a b ha hb hr
    simp only [bey, mem_union, mem_filter] at hb
    simp only [mem_lev] at ha ⊢
    have := st a b hr
    rcases hb with ⟨hb, hb'⟩ | hb
    · rcases (show d w b = s ∨ d w b = s + 1 by omega) with e | e
      · exact Or.inl ⟨hb, e⟩
      · exact Or.inr ⟨hb, e⟩
    · have := u2 b a hb ha.1 (Or.inr hr); omega
  have hP : ∀ p ∈ lev d w Z (s-1), p ∉ bey d w Z U s := by
    intro p hp hb
    simp only [bey, mem_union, mem_filter, mem_lev] at hb hp
    rcases hb with hb | hb
    · omega
    · exact u1 p hb hp.1
  have key := h.layer (bey d w Z U s) (lev d w Z s) (lev d w Z (s-1)) (lev d w Z (s+1))
    (by intro x hx; rw [mem_lev] at hx; simp only [bey, mem_union, mem_filter]; left
        exact ⟨hx.1, hx.2.ge⟩) hne hin hout hP
  refine ⟨key.1, fun hle => ?_, hin, hout⟩
  obtain ⟨a1, a2, a3, a4⟩ := key.2 hle
  refine ⟨a1, a2, fun a ha b hb => a3 a ha b hb ?_, a4⟩
  rintro rfl
  rw [mem_lev] at ha hb; omega

lemma sum_lev_le (w : V) (W : Finset V) (S : Finset ℕ) (g : ℕ → ℕ)
    (hg : Set.InjOn g S) : ∑ s ∈ S, #(lev d w W (g s)) ≤ #W := by
  rw [← card_biUnion]
  · apply card_le_card
    intro x hx
    simp only [mem_biUnion, mem_lev] at hx
    obtain ⟨_, _, h, _⟩ := hx; exact h
  · intro a ha b hb ne
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    rw [mem_lev] at hx hy
    exact ne (hg ha hb (by omega))

lemma mass_sum (w : V) (W : Finset V) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ N ≤ #(lev d w W (s-1)) + #(lev d w W s) + #(lev d w W (s+1))) :
    #S * N ≤ 3 * #W := by
  have h1 := sum_lev_le (d := d) w W S (fun s => s - 1) (by
    intro a ha b hb e; have := (hS a ha).1; have := (hS b hb).1; simp only at e; omega)
  have h2 := sum_lev_le (d := d) w W S (fun s => s) (by intro a _ b _ e; exact e)
  have h3 := sum_lev_le (d := d) w W S (fun s => s + 1) (by intro a _ b _ e; simpa using e)
  have : #S * N ≤ ∑ s ∈ S, (#(lev d w W (s-1)) + #(lev d w W s) + #(lev d w W (s+1))) := by
    simpa using sum_le_sum (fun s hs => (hS s hs).2)
  simp only [sum_add_distrib] at this
  omega

/-! ### Clique cuts -/

/-- `x` and `y` are joined by an undirected path avoiding `K`. -/
def C (r : V → V → Prop) (K : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => (r a b ∨ r b a) ∧ a ∉ K ∧ b ∉ K)

lemma C.symm {K : Finset V} {x y : V} (h : C r K x y) : C r K y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.1.symm, h.2.2, h.2.1⟩ ih

lemma C.trans {K : Finset V} {x y z : V} (h : C r K x y) (h' : C r K y z) : C r K x z :=
  Relation.ReflTransGen.trans h h'

lemma C.one {K : Finset V} {x y : V} (h : r x y ∨ r y x) (hx : x ∉ K) (hy : y ∉ K) : C r K x y :=
  .single ⟨h, hx, hy⟩

lemma C.notMem {K : Finset V} {x y : V} (h : C r K x y) (hx : x ∉ K) : y ∉ K := by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2.2

lemma C.inv {K X : Finset V} {x y : V} (h : C r K x y) (hx : x ∈ X)
    (hc : ∀ a b, a ∈ X → a ∉ K → b ∉ K → (r a b ∨ r b a) → b ∈ X) : y ∈ X := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact hc _ _ ih h.2.1 h.2.2 h.1

/-- A clique all of whose vertices have a neighbour in each component of the complement. -/
def IsCut (r : V → V → Prop) (K : Finset V) : Prop :=
  (∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') ∧
  ∀ x, x ∉ K → ∀ u ∈ K, ∃ y, C r K x y ∧ y ∉ K ∧ (r y u ∨ r u y)

lemma IsCut.conn {K K' : Finset V} (hK : IsCut r K) {a b : V} (ha : a ∈ K) (hb : b ∈ K)
    (ha' : a ∉ K') (hb' : b ∉ K') : C r K' a b := by
  by_cases e : a = b
  · subst e; exact .refl
  · exact C.one (Or.inl (hK.1 a ha b hb e)) ha' hb'

/-- Components of `V - K` missing `K' \ K` stay connected in `V - K'`. -/
lemma par1 {K K' : Finset V} (hK' : IsCut r K') {u' y z : V}
    (hu' : u' ∈ K') (hu'K : u' ∉ K) (hy : y ∉ K) (hn : ¬ C r K y u') (hz : C r K y z) :
    C r K' y z ∧ z ∉ K' := by
  have av : ∀ z, C r K y z → z ∉ K' := fun z hz hzK =>
    hn (hz.trans (hK'.conn hzK hu' (hz.notMem hy) hu'K))
  induction hz with
  | refl => exact ⟨.refl, av _ .refl⟩
  | tail h1 h ih => exact ⟨ih.1.tail ⟨h.1, ih.2, av _ (h1.tail h)⟩, av _ (h1.tail h)⟩

lemma par2 {K K' : Finset V} (hK : IsCut r K) (hK' : IsCut r K') {u u' y : V}
    (hu' : u' ∈ K') (hu'K : u' ∉ K) (hy : y ∉ K) (hn : ¬ C r K y u')
    (hu : u ∈ K) (huK' : u ∉ K') : C r K' y u := by
  obtain ⟨z, h1, h2, h3⟩ := hK.2 y hy u hu
  have := par1 hK' hu' hu'K hy hn h1
  exact this.1.trans (C.one h3 this.2 huK')

lemma par3 {K K' : Finset V} (hK' : IsCut r K') {u' y : V}
    (hu' : u' ∈ K') (hu'K : u' ∉ K) (hy : y ∉ K) (hn : ¬ C r K y u') : ∃ u ∈ K, u ∉ K' := by
  by_contra hc
  push Not at hc
  have hyK' : y ∉ K' := (par1 hK' hu' hu'K hy hn .refl).2
  obtain ⟨z, h1, h2, h3⟩ := hK'.2 y hyK' u' hu'
  have h4 : C r K y z :=
    Relation.ReflTransGen.mono (fun a b h => ⟨h.1, fun k => h.2.1 (hc _ k), fun k => h.2.2 (hc _ k)⟩) _ _ h1
  exact hn (h4.trans (C.one h3 (fun k => h2 (hc _ k)) hu'K))

/-- An uncrossed bad pair. -/
def Unc (r Bad : V → V → Prop) (K : Finset V) (w z : V) : Prop :=
  w ∉ K ∧ z ∉ K ∧ C r K w z ∧ Bad w z

/-- `x` lies in a component containing an uncrossed bad pair. -/
def Bg (r Bad : V → V → Prop) (K : Finset V) (x : V) : Prop :=
  ∃ w z, Unc r Bad K w z ∧ C r K x w

/-- The small side of a cut. -/
noncomputable def Sm (r Bad : V → V → Prop) (K : Finset V) : Finset V :=
  {x | x ∉ K ∧ ¬ Bg r Bad K x}

lemma mem_Sm {Bad : V → V → Prop} {K : Finset V} {x : V} :
    x ∈ Sm r Bad K ↔ x ∉ K ∧ ¬ Bg r Bad K x := by simp [Sm]

lemma Bg.conn {Bad : V → V → Prop} {K : Finset V} {x y : V} (h : Bg r Bad K x) (hc : C r K y x) :
    Bg r Bad K y := by
  obtain ⟨w, z, a, b⟩ := h; exact ⟨w, z, a, hc.trans b⟩

/-- Every cut has exactly one big component. -/
def Ori (r Bad : V → V → Prop) : Prop :=
  ∀ K, IsCut r K → (∃ w z, Unc r Bad K w z) ∧
    ∀ w z w' z', Unc r Bad K w z → Unc r Bad K w' z' → C r K w w'

lemma nest_aux {Bad : V → V → Prop} (ho : Ori r Bad) {K K' : Finset V} (hK : IsCut r K)
    (hK' : IsCut r K') {u u' : V} (hu : u ∈ K) (huK' : u ∉ K') (hu' : u' ∈ K') (hu'K : u' ∉ K)
    (hs : u' ∈ Sm r Bad K) : Sm r Bad K' ⊂ Sm r Bad K := by
  rw [mem_Sm] at hs
  obtain ⟨⟨w, z, hw⟩, -⟩ := ho K hK
  have hwu : ¬ C r K w u' := fun h => hs.2 ⟨w, z, hw, h.symm⟩
  have p1 := par1 hK' hu' hu'K hw.1 hwu hw.2.2.1
  have p0 := par1 hK' hu' hu'K hw.1 hwu .refl
  have p2 := par2 hK hK' hu' hu'K hw.1 hwu hu huK'
  have hB : Bg r Bad K' u := ⟨w, z, ⟨p0.2, p1.2, p1.1, hw.2.2.2⟩, p2.symm⟩
  refine ⟨fun y hy => ?_, fun h => ?_⟩
  · rw [mem_Sm] at hy
    have hyu : ¬ C r K' y u := fun h => hy.2 (hB.conn h)
    have q0 := par1 hK hu huK' hy.1 hyu .refl
    have q2 := par2 hK' hK hu huK' hy.1 hyu hu' hu'K
    rw [mem_Sm]
    exact ⟨q0.2, fun h => hs.2 (h.conn q2.symm)⟩
  · have := h (mem_Sm.2 hs)
    rw [mem_Sm] at this
    exact this.1 hu'

lemma disj_aux {Bad : V → V → Prop} {K K' : Finset V}
    (hK' : IsCut r K') {u' : V} (hu' : u' ∈ K') (hu'K : u' ∉ K)
    (hb : Bg r Bad K u') : ∀ x ∈ K', x ∉ Sm r Bad K := by
  intro x hx hs
  rw [mem_Sm] at hs
  exact hs.2 (hb.conn (hK'.conn hx hu' hs.1 hu'K))

lemma nest {Bad : V → V → Prop} (ho : Ori r Bad) {K K' : Finset V} (hK : IsCut r K)
    (hK' : IsCut r K') (hne : K ≠ K') (h1 : (Sm r Bad K).Nonempty) (h2 : (Sm r Bad K').Nonempty) :
    Sm r Bad K' ⊂ Sm r Bad K ∨ Sm r Bad K ⊂ Sm r Bad K' ∨
    ((∀ x ∈ Sm r Bad K, x ∉ Sm r Bad K') ∧ (∀ x ∈ K', x ∉ Sm r Bad K) ∧
      (∀ x ∈ K, x ∉ Sm r Bad K')) := by
  -- a vertex not joined to a given one
  have other : ∀ K, IsCut r K → (Sm r Bad K).Nonempty → ∀ u, u ∉ K → ∃ y, y ∉ K ∧ ¬ C r K y u := by
    intro K hK ⟨s, hs⟩ u hu
    rw [mem_Sm] at hs
    obtain ⟨⟨w, z, hw⟩, -⟩ := ho K hK
    by_cases h : C r K s u
    · exact ⟨w, hw.1, fun h' => hs.2 ⟨w, z, hw, h.trans h'.symm⟩⟩
    · exact ⟨s, hs.1, h⟩
  have key : ∃ u ∈ K, u ∉ K' := by
    by_contra hc
    push Not at hc
    obtain ⟨u', hu', hu'K⟩ : ∃ u' ∈ K', u' ∉ K := by
      by_contra hc'
      push Not at hc'
      exact hne (Subset.antisymm hc hc')
    obtain ⟨y, hy, hyn⟩ := other K hK h1 u' hu'K
    obtain ⟨u, a, b⟩ := par3 hK' hu' hu'K hy hyn
    exact b (hc u a)
  have key' : ∃ u' ∈ K', u' ∉ K := by
    obtain ⟨u, hu, huK⟩ := key
    obtain ⟨y, hy, hyn⟩ := other K' hK' h2 u huK
    exact par3 hK hu huK hy hyn
  obtain ⟨u, hu, huK'⟩ := key
  obtain ⟨u', hu', hu'K⟩ := key'
  by_cases c1 : u' ∈ Sm r Bad K
  · exact Or.inl (nest_aux ho hK hK' hu huK' hu' hu'K c1)
  by_cases c2 : u ∈ Sm r Bad K'
  · exact Or.inr (Or.inl (nest_aux ho hK' hK hu' hu'K hu huK' c2))
  have b1 : Bg r Bad K u' := by
    by_contra h; exact c1 (mem_Sm.2 ⟨hu'K, h⟩)
  have b2 : Bg r Bad K' u := by
    by_contra h; exact c2 (mem_Sm.2 ⟨huK', h⟩)
  refine Or.inr (Or.inr ⟨fun x hx hx' => ?_, disj_aux hK' hu' hu'K b1, disj_aux hK hu huK' b2⟩)
  rw [mem_Sm] at hx hx'
  have hn : ¬ C r K x u' := fun h => hx.2 (b1.conn h)
  exact hx'.2 (b2.conn (par2 hK hK' hu' hu'K hx.1 hn hu huK'))

/-- Cuts with inclusion-maximal nonempty small side. -/
def MaxCut (r Bad : V → V → Prop) (K : Finset V) : Prop :=
  IsCut r K ∧ (Sm r Bad K).Nonempty ∧ ∀ K', IsCut r K' → ¬ Sm r Bad K ⊂ Sm r Bad K'

lemma exists_max {Bad : V → V → Prop} {K : Finset V} (hK : IsCut r K) {x : V}
    (hx : x ∈ Sm r Bad K) : ∃ K', MaxCut r Bad K' ∧ x ∈ Sm r Bad K' := by
  obtain ⟨K', hK', hmax⟩ := exists_max_image
    ({K' : Finset V | IsCut r K' ∧ x ∈ Sm r Bad K'} : Finset (Finset V))
    (fun K' => #(Sm r Bad K')) ⟨K, by simp [hK, hx]⟩
  simp only [mem_filter, mem_univ, true_and] at hK' hmax
  refine ⟨K', ⟨hK'.1, ⟨x, hK'.2⟩, fun K2 h2 hs => ?_⟩, hK'.2⟩
  have := hmax K2 ⟨h2, hs.1 hK'.2⟩
  have := card_lt_card hs
  omega

/-- Vertices in no small side. -/
def Mid (r Bad : V → V → Prop) (x : V) : Prop := ∀ K, IsCut r K → x ∉ Sm r Bad K

lemma MaxCut.sub_mid {Bad : V → V → Prop} (ho : Ori r Bad) {K : Finset V} (h : MaxCut r Bad K)
    {u : V} (hu : u ∈ K) : Mid r Bad u := by
  intro K1 h1 hs
  obtain ⟨K', h', hs'⟩ := exists_max h1 hs
  by_cases e : K = K'
  · subst e; rw [mem_Sm] at hs'; exact hs'.1 hu
  · rcases nest ho h.1 h'.1 e h.2.1 h'.2.1 with a | a | a
    · exact h'.2.2 K h.1 a
    · exact h.2.2 K' h'.1 a
    · exact a.2.2 u hu hs'

lemma MaxCut.uniq {Bad : V → V → Prop} (ho : Ori r Bad) {K K' : Finset V} (h : MaxCut r Bad K)
    (h' : MaxCut r Bad K') {x : V} (hx : x ∈ Sm r Bad K) (hx' : x ∈ Sm r Bad K') : K = K' := by
  by_contra e
  rcases nest ho h.1 h'.1 e h.2.1 h'.2.1 with a | a | a
  · exact h'.2.2 K h.1 a
  · exact h.2.2 K' h'.1 a
  · exact a.1 x hx hx'

/-- The component of `x` in `V - K`. -/
noncomputable def comp (r : V → V → Prop) (K : Finset V) (x : V) : Finset V := {y | C r K x y}

lemma mem_comp {K : Finset V} {x y : V} : y ∈ comp r K x ↔ C r K x y := by simp [comp]

/-- A branch: gate `K` and hanging set `X` (possibly both empty). -/
structure Br (r Bad : V → V → Prop) (K X : Finset V) : Prop where
  cl : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u'
  mid : ∀ u ∈ K, Mid r Bad u
  nmid : ∀ x ∈ X, ¬ Mid r Bad x
  dis : ∀ x ∈ X, x ∉ K
  clo : ∀ x y, x ∈ X → y ∉ X → (r x y ∨ r y x) → y ∈ K

lemma br_empty (Bad : V → V → Prop) : Br r Bad ∅ ∅ := ⟨by simp, by simp, by simp, by simp, by simp⟩

lemma br_comp {Bad : V → V → Prop} (ho : Ori r Bad) {K : Finset V} (h : MaxCut r Bad K) {x : V}
    (hx : x ∈ Sm r Bad K) : Br r Bad K (comp r K x) := by
  have hx' := mem_Sm.1 hx
  refine ⟨h.1.1, fun u hu => h.sub_mid ho hu, fun y hy hm => ?_, fun y hy => ?_, fun y z hy hz hr => ?_⟩
  · rw [mem_comp] at hy
    exact hm K h.1 (mem_Sm.2 ⟨hy.notMem hx'.1, fun hb => hx'.2 (hb.conn hy)⟩)
  · rw [mem_comp] at hy; exact hy.notMem hx'.1
  · rw [mem_comp] at hy hz
    by_contra hzK
    exact hz (hy.trans (C.one hr (hy.notMem hx'.1) hzK))

/-! ### Mass estimates -/

lemma nmc {S : Finset V} {x : V} : x ∉ Sᶜ ↔ x ∈ S := by rw [mem_compl, not_not]

/-- `X` is attached to the rest of the digraph only through the clique `K`. -/
def Piece (r : V → V → Prop) (K X : Finset V) : Prop :=
  (∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') ∧ (∀ x ∈ X, x ∉ K) ∧
  ∀ x y, x ∈ X → y ∉ X → (r x y ∨ r y x) → y ∈ K

lemma Piece.co {K X : Finset V} (h : Piece r K X) : Piece r K (X ∪ K)ᶜ := by
  refine ⟨h.1, fun x hx hK => ?_, fun x y hx hy hr => ?_⟩
  · simp only [mem_compl, mem_union, not_or] at hx; exact hx.2 hK
  · simp only [mem_compl, mem_union, not_or, not_and, not_not] at hx hy
    by_cases hyX : y ∈ X
    · exact absurd (h.2.2 y x hyX hx.1 hr.symm) hx.2
    · exact hy hyX

lemma Piece.flip {K X : Finset V} (h : Piece r K X) : Piece (fun x y => r y x) K X :=
  ⟨fun u hu u' hu' ne => h.1 u' hu' u hu ne.symm, h.2.1, fun x y hx hy hr => h.2.2 x y hx hy hr.symm⟩

lemma DD.gate (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {w : V} (hw : w ∉ X) :
    ∀ n x, x ∈ X → d w x = n → ∃ u ∈ K, d w x = d w u + d u x := by
  intro n
  induction n with
  | zero => intro x hx e; exact absurd ((h.eq0 _ _ e) ▸ hx) hw
  | succ n ih =>
    intro x hx e
    obtain ⟨z, h1, h2⟩ := h.pred _ _ _ e
    have hzx := h.step _ _ h2
    by_cases hz : z ∈ X
    · obtain ⟨u, hu, e'⟩ := ih z hz h1
      refine ⟨u, hu, ?_⟩
      have := h.tri w u x; have := h.tri u z x; omega
    · refine ⟨z, hp.2.2 x z hx hz (Or.inr h2), ?_⟩
      have := h.tri w z x; omega

lemma DD.cl1 (h : DD r d N) {K : Finset V} (hc : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') {u u' : V}
    (hu : u ∈ K) (hu' : u' ∈ K) : d u u' ≤ 1 := by
  by_cases e : u = u'
  · subst e; rw [h.self]; omega
  · exact h.step _ _ (hc u hu u' hu' e)

lemma DD.pos (h : DD r d N) {x y : V} (e : x ≠ y) : 1 ≤ d x y := by
  by_contra hc
  exact e (h.eq0 _ _ (by omega))

/-- Geodesics between outside vertices avoid a piece. -/
lemma DD.stay (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {w z x : V} (hw : w ∉ X)
    (hz : z ∉ X) (e : d w x + d x z = d w z) : x ∉ X := by
  intro hx
  obtain ⟨u, hu, e1⟩ := h.gate hp hw _ x hx rfl
  obtain ⟨u', hu', e2⟩ := h.flip.gate hp.flip hz _ x hx rfl
  have h1 := h.pos (x := u) (y := x) (fun e => hp.2.1 x hx (e ▸ hu))
  have h2 := h.pos (x := x) (y := u') (fun e => hp.2.1 x hx (e ▸ hu'))
  have h3 := h.cl1 hp.1 hu hu'
  have := h.tri w u z; have := h.tri u u' z
  omega

lemma DD.onpath (h : DD r d N) (w : V) : ∀ n z, d w z = n → ∀ s ≤ n, ∃ x, d w x = s ∧
    d w x + d x z = d w z := by
  intro n
  induction n with
  | zero => intro z e s hs; exact ⟨w, by rw [h.self]; omega, by rw [h.self]; omega⟩
  | succ n ih =>
    intro z e s hs
    rcases Nat.lt_or_ge n s with hl | hl
    · exact ⟨z, by omega, by rw [h.self]; omega⟩
    · obtain ⟨y, h1, h2⟩ := h.pred _ _ _ e
      obtain ⟨x, a, b⟩ := ih y h1 s hl
      have := h.step _ _ h2; have := h.tri x y z; have := h.tri w x z
      exact ⟨x, a, by omega⟩

lemma DD.lev_ne (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {w z : V} {s : ℕ}
    (hw : w ∈ X ∪ K) (hz : z ∈ X ∪ K) (hs : s ≤ d w z) : (lev d w (X ∪ K) s).Nonempty := by
  obtain ⟨x, a, b⟩ := h.onpath w _ z rfl s hs
  have := h.stay hp.co (w := w) (z := z) (nmc.2 hw) (nmc.2 hz) b
  exact ⟨x, mem_lev.2 ⟨nmc.1 this, a⟩⟩

lemma above_piece {K X : Finset V} (hp : Piece r K X) {w : V} {s : ℕ}
    (hK : (∀ u ∈ K, d w u < s) ∨ (∀ u ∈ K, s < d w u)) :
    ∃ U, Above r d w (X ∪ K) U s := by
  have cl : ∀ x y, x ∉ X ∪ K → y ∈ X ∪ K → (r x y ∨ r y x) → y ∈ K := by
    intro x y hx hy hr
    rw [mem_union, not_or] at hx
    rcases mem_union.1 hy with hy | hy
    · exact absurd (hp.2.2 y x hy hx.1 hr.symm) hx.2
    · exact hy
  rcases hK with hK | hK
  · refine ⟨∅, by simp, by simp, fun x y _ hx hy hr => hK y (cl x y hx hy hr), by simp⟩
  · refine ⟨(X ∪ K)ᶜ, by simp, fun x y hx hy hr => hK y (cl x y (mem_compl.1 hx) hy hr),
      fun x y hx hx' => absurd (nmc.1 hx) hx', fun x y hx hy hy' => absurd (nmc.1 hy') hy⟩

/-- A side of depth at least `g` seen from its gate has at least about `N g / 3` vertices up to depth `g`. -/
lemma DD.mass_side (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {u w : V} {g : ℕ}
    (hu : u ∈ K) (hw : w ∈ X) (hg : g ≤ d u w) :
    (g - 3) * N ≤ 3 * #{x ∈ X | d u x ≤ g} := by
  have hK : ∀ x ∈ K, d u x ≤ 1 := fun x hx => h.cl1 hp.1 hu hx
  have hl : ∀ t, 2 ≤ t → t ≤ g → lev d u (X ∪ K) t = lev d u {x ∈ X | d u x ≤ g} t := by
    intro t h1 h2
    ext x
    simp only [mem_lev, mem_union, mem_filter]
    constructor
    · rintro ⟨hx | hx, e⟩
      · exact ⟨⟨hx, by omega⟩, e⟩
      · have := hK x hx; omega
    · rintro ⟨⟨hx, _⟩, e⟩; exact ⟨Or.inl hx, e⟩
  have := mass_sum (d := d) u {x ∈ X | d u x ≤ g} (Icc 3 (g-1)) N (by
    intro s hs
    rw [mem_Icc] at hs
    refine ⟨by omega, ?_⟩
    obtain ⟨U, hU⟩ := above_piece (d := d) hp (w := u) (s := s)
      (Or.inl fun x hx => by have := hK x hx; omega)
    have := (h.triple (by omega) hU (h.lev_ne hp (mem_union_right _ hu) (mem_union_left _ hw)
      (by omega))).1
    rwa [hl _ (by omega) (by omega), hl _ (by omega) (by omega), hl _ (by omega) (by omega)] at this)
  rw [Nat.card_Icc] at this
  rwa [show g - 1 + 1 - 3 = g - 3 by omega] at this

/-- A piece containing two vertices at distance at least `g`. -/
lemma DD.mass_chain (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {w z : V} {g : ℕ}
    (hw : w ∈ X) (hz : z ∈ X) (hg : g ≤ d w z) : (g - 5) * N ≤ 3 * #X := by
  obtain ⟨S, hS, hc⟩ : ∃ S ⊆ Icc 1 (g-1), g - 5 ≤ #S ∧
      ∀ s ∈ S, (∀ u ∈ K, d w u + 1 < s) ∨ (∀ u ∈ K, s + 1 < d w u) := by
    rcases K.eq_empty_or_nonempty with e | hne
    · exact ⟨Icc 1 (g-1), Subset.refl _, by rw [Nat.card_Icc]; omega, by simp [e]⟩
    · obtain ⟨u, hu, hmin⟩ := exists_min_image K (fun x => d w x) hne
      refine ⟨Icc 1 (g-1) \ Icc (d w u - 1) (d w u + 2), sdiff_subset, ?_, ?_⟩
      · have := le_card_sdiff (Icc (d w u - 1) (d w u + 2)) (Icc 1 (g-1))
        simp only [Nat.card_Icc] at this
        omega
      · intro s hs
        simp only [mem_sdiff, mem_Icc, not_and, not_le] at hs
        by_cases c : d w u - 1 ≤ s
        · left; intro x hx
          have := hs.2 c
          have := h.cl1 hp.1 hu hx; have := h.tri w u x; omega
        · right; intro x hx
          have := hmin x hx; omega
  have hl : ∀ s ∈ S, ∀ t, (t = s - 1 ∨ t = s ∨ t = s + 1) → lev d w (X ∪ K) t = lev d w X t := by
    intro s hs t ht
    have h1 := mem_Icc.1 (hS hs)
    ext x
    simp only [mem_lev, mem_union]
    constructor
    · rintro ⟨hx | hx, e⟩
      · exact ⟨hx, e⟩
      · rcases hc.2 s hs with a | a <;> have := a x hx <;> omega
    · rintro ⟨hx, e⟩; exact ⟨Or.inl hx, e⟩
  have := mass_sum (d := d) w X S N (by
    intro s hs
    have h1 := mem_Icc.1 (hS hs)
    refine ⟨h1.1, ?_⟩
    obtain ⟨U, hU⟩ := above_piece (d := d) hp (w := w) (s := s) (by
      rcases hc.2 s hs with a | a
      · left; intro x hx; have := a x hx; omega
      · right; intro x hx; have := a x hx; omega)
    have := (h.triple h1.1 hU (h.lev_ne hp (mem_union_left _ hw) (mem_union_left _ hz)
      (by omega))).1
    rwa [hl s hs _ (by simp), hl s hs _ (by simp), hl s hs _ (by simp)] at this)
  have := Nat.mul_le_mul_right N hc.1
  omega

lemma DD.exitL (h : DD r d N) {L : Finset V} {b : V} (hb : b ∈ L) : ∀ n y, y ∉ L → d b y = n →
    ∃ b0 ∈ L, ∃ a, a ∉ L ∧ r b0 a ∧ C r L y a := by
  intro n
  induction n with
  | zero => intro y hy e; exact absurd ((h.eq0 _ _ e) ▸ hb) hy
  | succ n ih =>
    intro y hy e
    obtain ⟨z, h1, h2⟩ := h.pred _ _ _ e
    by_cases hz : z ∈ L
    · exact ⟨z, hz, y, hy, h2, .refl⟩
    · obtain ⟨b0, hb0, a, ha, hr, hc⟩ := ih z hz h1
      exact ⟨b0, hb0, a, ha, hr, (C.one (Or.inr h2) hy hz).trans hc⟩

lemma DD.enterL (h : DD r d N) {L : Finset V} {b : V} (hb : b ∈ L) : ∀ n y, y ∉ L → d y b = n →
    ∃ b0 ∈ L, ∃ a, a ∉ L ∧ r a b0 ∧ C r L y a := by
  intro n
  induction n with
  | zero => intro y hy e; exact absurd ((h.eq0 _ _ e) ▸ hb) hy
  | succ n ih =>
    intro y hy e
    obtain ⟨z, h1, h2⟩ := h.succ _ _ _ e
    by_cases hz : z ∈ L
    · exact ⟨z, hz, y, hy, h1, .refl⟩
    · obtain ⟨b0, hb0, a, ha, hr, hc⟩ := ih z hz h2
      exact ⟨b0, hb0, a, ha, hr, (C.one (Or.inl h1) hy hz).trans hc⟩

/-- A tight level is a cut separating what is before from what is after. -/
lemma DD.tight (h : DD r d N) {w : V} {Z U : Finset V} {s : ℕ} (hs : 1 ≤ s)
    (hU : Above r d w Z U s) (hne : (lev d w Z s).Nonempty)
    (ht : #(lev d w Z (s-1)) + #(lev d w Z s) + #(lev d w Z (s+1)) ≤ N) :
    IsCut r (lev d w Z s) ∧ ∀ x y, x ∉ bey d w Z U s → y ∈ bey d w Z U s →
      ¬ C r (lev d w Z s) x y := by
  obtain ⟨-, t1, hin, hout⟩ := h.triple hs hU hne
  obtain ⟨a1, a2, a3, a4⟩ := t1 ht
  have hLX : lev d w Z s ⊆ bey d w Z U s := by
    intro x hx; rw [mem_lev] at hx
    simp only [bey, mem_union, mem_filter]; exact Or.inl ⟨hx.1, hx.2.ge⟩
  have inv1 : ∀ x y, C r (lev d w Z s) x y → x ∈ bey d w Z U s → y ∈ bey d w Z U s := by
    intro x y hc hx
    refine hc.inv hx fun a b ha haL hbL hr => ?_
    by_contra hb
    rcases hr with hr | hr
    · exact haL (a4 a b ha hb hr)
    · exact haL (hin b a hb ha hr).2
  refine ⟨⟨a1, fun y hy b hb => ?_⟩, fun x y hx hy hc => hx (inv1 y x hc.symm hy)⟩
  by_cases hyX : y ∈ bey d w Z U s
  · obtain ⟨b0, hb0, a, ha, hr, hc⟩ := h.exitL hb _ y hy rfl
    have haX := inv1 _ _ hc hyX
    rcases hout b0 a hb0 haX hr with e | e
    · exact absurd e ha
    · exact ⟨a, hc, ha, Or.inr (a3 b hb a e)⟩
  · obtain ⟨b0, hb0, a, ha, hr, hc⟩ := h.enterL hb _ y hy rfl
    have haX : a ∉ bey d w Z U s := fun e => hyX (inv1 _ _ hc.symm e)
    exact ⟨a, hc, ha, Or.inl (a2 a (hin a b0 haX (hLX hb0) hr).1 b hb)⟩

lemma Br.piece {Bad : V → V → Prop} {K X : Finset V} (h : Br r Bad K X) : Piece r K X :=
  ⟨h.cl, h.dis, h.clo⟩

lemma DD.im2 (h : DD r d N) {K : Finset V} (hc : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') (w : V) :
    #(K.image (d w)) ≤ 2 := by
  rcases K.eq_empty_or_nonempty with e | hne
  · simp [e]
  · obtain ⟨u, hu, hmin⟩ := exists_min_image K (fun x => d w x) hne
    calc #(K.image (d w)) ≤ #({d w u, d w u + 1} : Finset ℕ) := by
          apply card_le_card
          intro t ht
          obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
          have := hmin x hx; have := h.cl1 hc hu hx; have := h.tri w u x
          simp only [mem_insert, mem_singleton]; omega
      _ ≤ 2 := card_le_two

/-- The middle region has no tight level. -/
lemma DD.mass_mid (h : DD r d N) {Bad : V → V → Prop} (ho : Ori r Bad)
    {K1 X1 K2 X2 K3 X3 : Finset V} (b1 : Br r Bad K1 X1) (b2 : Br r Bad K2 X2)
    (b3 : Br r Bad K3 X3) {x x' : V} (hx : Mid r Bad x) (hx' : Mid r Bad x') :
    (d x x' - 7) * (N + 1) ≤ 3 * #(X1 ∪ X2 ∪ X3)ᶜ := by
  set Z := (X1 ∪ X2 ∪ X3)ᶜ with hZ
  set BB : Finset (Finset V × Finset V) := {(K1, X1), (K2, X2), (K3, X3)} with hBB
  have hBr : ∀ p ∈ BB, Br r Bad p.1 p.2 := by
    intro p hp
    simp only [hBB, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hnZ : ∀ y, y ∉ Z ↔ ∃ p ∈ BB, y ∈ p.2 := by
    intro y; rw [hZ, nmc]; simp [hBB]
  have midZ : ∀ y, Mid r Bad y → y ∈ Z := by
    intro y hy; by_contra hc
    obtain ⟨p, hp, hyp⟩ := (hnZ y).1 hc
    exact (hBr p hp).nmid y hyp hy
  set S := Icc 1 (d x x' - 1) \ (K1.image (d x) ∪ K2.image (d x) ∪ K3.image (d x)) with hS
  have hScard : d x x' - 7 ≤ #S := by
    have := le_card_sdiff (K1.image (d x) ∪ K2.image (d x) ∪ K3.image (d x)) (Icc 1 (d x x' - 1))
    have := card_union_le (K1.image (d x) ∪ K2.image (d x)) (K3.image (d x))
    have := card_union_le (K1.image (d x)) (K2.image (d x))
    have := h.im2 b1.cl x; have := h.im2 b2.cl x; have := h.im2 b3.cl x
    rw [← hS] at *
    rw [Nat.card_Icc] at *
    omega
  have hSK : ∀ s ∈ S, ∀ p ∈ BB, ∀ u ∈ p.1, d x u ≠ s := by
    intro s hs p hp u hu e
    simp only [hS, mem_sdiff, mem_union, mem_image, not_or, not_exists, not_and] at hs
    simp only [hBB, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hs.2.1.1 u hu e
    · exact hs.2.1.2 u hu e
    · exact hs.2.2 u hu e
  have := mass_sum (d := d) x Z S (N+1) (by
    intro s hs
    have hs1 := mem_Icc.1 (mem_sdiff.1 hs).1
    refine ⟨hs1.1, ?_⟩
    have hU : Above r d x Z {y | ∃ p ∈ BB, y ∈ p.2 ∧ ∀ u ∈ p.1, s < d x u} s := by
      refine ⟨fun y hy => ?_, fun y z hy hz hr => ?_, fun y z hy hyZ hz hr => ?_,
        fun y z hy hz hz' hr => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hy
        obtain ⟨p, hp, hyp, _⟩ := hy
        exact (hnZ y).2 ⟨p, hp, hyp⟩
      · simp only [mem_filter, mem_univ, true_and] at hy
        obtain ⟨p, hp, hyp, hl⟩ := hy
        exact hl z ((hBr p hp).clo y z hyp (fun e => (hnZ z).2 ⟨p, hp, e⟩ hz) hr)
      · simp only [mem_filter, mem_univ, true_and, not_exists, not_and, not_forall, not_lt] at hy
        obtain ⟨p, hp, hyp⟩ := (hnZ y).1 hyZ
        obtain ⟨u, hu, hus⟩ := hy p hp hyp
        have hzK := (hBr p hp).clo y z hyp (fun e => (hnZ z).2 ⟨p, hp, e⟩ hz) hr
        have := hSK s hs p hp u hu
        have := hSK s hs p hp z hzK
        have := h.cl1 (hBr p hp).cl hu hzK; have := h.tri x u z
        omega
      · simp only [mem_filter, mem_univ, true_and] at hy hz'
        obtain ⟨p, hp, hyp, hl⟩ := hy
        have hzp : z ∉ p.2 := fun e => hz' ⟨p, hp, e, hl⟩
        have := (hBr p hp).clo y z hyp hzp hr
        exact hz (midZ z ((hBr p hp).mid z this))
    have hne : (lev d x Z s).Nonempty := by
      obtain ⟨y, a, b⟩ := h.onpath x _ x' rfl s (by omega)
      refine ⟨y, mem_lev.2 ⟨?_, a⟩⟩
      by_contra hc
      obtain ⟨p, hp, hyp⟩ := (hnZ y).1 hc
      exact h.stay (hBr p hp).piece (fun e => (hBr p hp).nmid x e hx)
        (fun e => (hBr p hp).nmid x' e hx') b hyp
    by_contra hlt
    obtain ⟨hcut, hsep⟩ := h.tight hs1.1 hU hne (by omega)
    have hxL : x ∉ lev d x Z s := by rw [mem_lev, h.self]; omega
    have hx'L : x' ∉ lev d x Z s := by rw [mem_lev]; omega
    have hxb : x ∉ bey d x Z {y | ∃ p ∈ BB, y ∈ p.2 ∧ ∀ u ∈ p.1, s < d x u} s := by
      intro e
      rcases mem_union.1 e with e | e
      · have := (mem_filter.1 e).2; rw [h.self] at this; omega
      · exact hU.1 x e (midZ x hx)
    have hx'b : x' ∈ bey d x Z {y | ∃ p ∈ BB, y ∈ p.2 ∧ ∀ u ∈ p.1, s < d x u} s :=
      mem_union_left _ (mem_filter.2 ⟨midZ x' hx', by omega⟩)
    have g1 : Bg r Bad (lev d x Z s) x := by
      by_contra hc; exact hx _ hcut (mem_Sm.2 ⟨hxL, hc⟩)
    have g2 : Bg r Bad (lev d x Z s) x' := by
      by_contra hc; exact hx' _ hcut (mem_Sm.2 ⟨hx'L, hc⟩)
    obtain ⟨w1, z1, q1, c1⟩ := g1
    obtain ⟨w2, z2, q2, c2⟩ := g2
    exact hsep x x' hxb hx'b ((c1.trans ((ho _ hcut).2 _ _ _ _ q1 q2)).trans c2.symm))
  have := Nat.mul_le_mul_right (N+1) hScard
  omega

/-! ### A common cut exists -/

lemma DD.connEmpty (h : DD r d N) : ∀ n x y, d x y = n → C r ∅ x y := by
  intro n
  induction n with
  | zero => intro x y e; rw [h.eq0 _ _ e]; exact .refl
  | succ n ih =>
    intro x y e
    obtain ⟨z, h1, h2⟩ := h.pred _ _ _ e
    exact (ih x z h1).trans (C.one (Or.inl h2) (by simp) (by simp))

lemma piece_comp {K : Finset V} (hc : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') {x : V} (hx : x ∉ K) :
    Piece r K (comp r K x) := by
  refine ⟨hc, fun y hy => (mem_comp.1 hy).notMem hx, fun y z hy hz hr => ?_⟩
  rw [mem_comp] at hy hz
  by_contra hzK
  exact hz (hy.trans (C.one hr (hy.notMem hx) hzK))

/-- Branches used in the argument. -/
def IsB (r Bad : V → V → Prop) (p : Finset V × Finset V) : Prop :=
  p = (∅, ∅) ∨ ∃ K x, MaxCut r Bad K ∧ x ∈ Sm r Bad K ∧ p = (K, comp r K x)

/-- Depth of a branch. -/
noncomputable def al (d : V → V → ℕ) (p : Finset V × Finset V) : ℕ :=
  (p.1 ×ˢ p.2).sup (fun q => max (d q.1 q.2) (d q.2 q.1))

lemma IsB.br {Bad : V → V → Prop} (ho : Ori r Bad) {p : Finset V × Finset V} (h : IsB r Bad p) :
    Br r Bad p.1 p.2 := by
  rcases h with rfl | ⟨K, x, h1, h2, rfl⟩
  · exact br_empty Bad
  · exact br_comp ho h1 h2

lemma IsB.disj {Bad : V → V → Prop} (ho : Ori r Bad) {p q : Finset V × Finset V} (h : IsB r Bad p)
    (h' : IsB r Bad q) (hne : p ≠ q ∨ p = (∅, ∅) ∨ q = (∅, ∅)) : Disjoint p.2 q.2 := by
  rcases h with rfl | ⟨K, x, h1, h2, rfl⟩
  · simp
  rcases h' with rfl | ⟨K', x', h1', h2', rfl⟩
  · simp
  have aux : ∀ K x, x ∈ Sm r Bad K → ∀ y, C r K x y → y ∈ Sm r Bad K := by
    intro K x hx y hy
    rw [mem_Sm] at hx ⊢
    exact ⟨hy.notMem hx.1, fun hb => hx.2 (hb.conn hy)⟩
  rw [disjoint_left]
  intro y hy hy'
  rw [mem_comp] at hy hy'
  have e := h1.uniq ho h1' (aux _ _ h2 _ hy) (aux _ _ h2' _ hy')
  subst e
  have hc : comp r K x = comp r K x' := by
    ext z; rw [mem_comp, mem_comp]
    exact ⟨fun h => (hy'.trans hy.symm).trans h, fun h => (hy.trans hy'.symm).trans h⟩
  rcases hne with hne | hne | hne
  · exact hne (by rw [hc])
  · have : y ∈ comp r K x := mem_comp.2 hy
    rw [(Prod.mk.inj hne).2] at this; simp at this
  · have : y ∈ comp r K x' := mem_comp.2 hy'
    rw [(Prod.mk.inj hne).2] at this; simp at this

lemma DD.mass_al (h : DD r d N) {p : Finset V × Finset V} (hp : Piece r p.1 p.2) :
    (al d p - 3) * N ≤ 3 * #p.2 := by
  rcases (p.1 ×ˢ p.2).eq_empty_or_nonempty with e | hne
  · simp [al, e]
  · obtain ⟨q, hq, e⟩ := exists_mem_eq_sup (p.1 ×ˢ p.2) hne (fun q => max (d q.1 q.2) (d q.2 q.1))
    rw [mem_product] at hq
    unfold al
    rw [e]
    rcases le_total (d q.1 q.2) (d q.2 q.1) with c | c
    · rw [max_eq_right c]
      have := h.flip.mass_side hp.flip hq.1 hq.2 (le_refl _)
      have := card_filter_le p.2 (fun x => d x q.1 ≤ d q.2 q.1)
      omega
    · rw [max_eq_left c]
      have := h.mass_side hp hq.1 hq.2 (le_refl _)
      have := card_filter_le p.2 (fun x => d q.1 x ≤ d q.1 q.2)
      omega

lemma le_al {p : Finset V × Finset V} {u x : V} (hu : u ∈ p.1) (hx : x ∈ p.2) :
    d u x ≤ al d p ∧ d x u ≤ al d p := by
  have : max (d u x) (d x u) ≤ al d p :=
    le_sup (f := fun q : V × V => max (d q.1 q.2) (d q.2 q.1)) (mem_product.2 ⟨hu, hx⟩ : (u, x) ∈ _)
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

lemma DD.decomp (h : DD r d N) {Bad : V → V → Prop} (ho : Ori r Bad) (w : V) :
    ∃ p, IsB r Bad p ∧ (∃ u, Mid r Bad u ∧ d w u ≤ al d p ∧ d u w ≤ al d p) ∧
      (p = (∅, ∅) ∨ w ∈ p.2) := by
  by_cases hw : Mid r Bad w
  · exact ⟨(∅, ∅), Or.inl rfl, ⟨w, hw, by simp [h.self], by simp [h.self]⟩, Or.inl rfl⟩
  · unfold Mid at hw
    push Not at hw
    obtain ⟨K1, h1, h2⟩ := hw
    obtain ⟨K, h3, h4⟩ := exists_max h1 h2
    have hwc : w ∈ comp r K w := mem_comp.2 .refl
    have hK : K.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      obtain ⟨⟨a, b, hab⟩, -⟩ := ho _ h3.1
      exact (mem_Sm.1 h4).2 ⟨a, b, hab, h.connEmpty _ _ _ rfl⟩
    obtain ⟨u, hu⟩ := hK
    have := le_al (d := d) (p := (K, comp r K w)) hu hwc
    exact ⟨(K, comp r K w), Or.inr ⟨K, w, h3, h4, rfl⟩, ⟨u, h3.sub_mid ho hu, this.2, this.1⟩,
      Or.inr hwc⟩

lemma DD.basic (h : DD r d N) {k : ℕ} {v y : V} (hv : d v y = k) :
    (k - 5) * N ≤ 3 * Fintype.card V := by
  have := h.mass_chain (K := ∅) (X := univ) ⟨by simp, by simp, by simp⟩ (mem_univ v) (mem_univ y) hv.ge
  rwa [card_univ] at this

/-- Some clique crosses all pairs at distance more than `k - t`. -/
lemma DD.common (h : DD r d N) (hN : 2 ≤ N) {k t : ℕ} {v y : V} (hv : d v y = k)
    (ht : 1 ≤ t) (hD : (2 * t : ℤ) ≤ (k * (N + 1) - 3 * Fintype.card V) - 24 * N) :
    ∃ K, IsCut r K ∧ ∀ w z, ¬ Unc r (fun w z => k < d w z + t) K w z := by
  set Bad : V → V → Prop := fun w z => k < d w z + t with hBad
  by_contra hcon
  push Not at hcon
  have hbas := h.basic hv
  have hbas' : ((k:ℤ) - 5) * N ≤ 3 * Fintype.card V := by
    rcases Nat.lt_or_ge k 5 with c | c
    · have : ((k:ℤ) - 5) * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · zify [c] at hbas; exact hbas
  have hN' : (2:ℤ) ≤ N := by exact_mod_cast hN
  have ho : Ori r Bad := by
    intro K hK
    refine ⟨hcon K hK, fun w z w' z' h1 h2 => ?_⟩
    by_contra hn
    have m1 := h.mass_chain (piece_comp hK.1 h1.1) (mem_comp.2 .refl) (mem_comp.2 h1.2.2.1) (le_refl _)
    have m2 := h.mass_chain (piece_comp hK.1 h2.1) (mem_comp.2 .refl) (mem_comp.2 h2.2.2.1) (le_refl _)
    have hd : Disjoint (comp r K w) (comp r K w') := by
      rw [disjoint_left]; intro x hx hx'
      rw [mem_comp] at hx hx'
      exact hn (hx.trans hx'.symm)
    have hc := card_union_of_disjoint hd
    have hc' := card_le_univ (comp r K w ∪ comp r K w')
    have b1 : k < d w z + t := h1.2.2.2
    have b2 : k < d w' z' + t := h2.2.2.2
    have g : ∀ a X : ℕ, (a - 5) * N ≤ 3 * X → k < a + t → ((k:ℤ) - t - 4) * N ≤ 3 * X := by
      intro a X ha hk
      have : ((k:ℤ) - t - 4) * N ≤ ((a - 5 : ℕ):ℤ) * N :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have : ((a - 5 : ℕ):ℤ) * N ≤ 3 * X := by exact_mod_cast ha
      omega
    have g1 := g _ _ m1 b1
    have g2 := g _ _ m2 b2
    have hn3 : (3 * #(comp r K w) + 3 * #(comp r K w') : ℤ) ≤ 3 * Fintype.card V := by
      rw [hc] at hc'; omega
    nlinarith
  -- the branches
  have he : IsB r Bad (∅, ∅) := Or.inl rfl
  have a0 : al d ((∅, ∅) : Finset V × Finset V) = 0 := by simp [al]
  obtain ⟨p1, hp1, hm1⟩ := exists_max_image ({p | IsB r Bad p} : Finset (Finset V × Finset V))
    (al d) ⟨_, by simpa using he⟩
  obtain ⟨p2, hp2, hm2⟩ := exists_max_image
    ({p | IsB r Bad p ∧ (p ≠ p1 ∨ p = (∅, ∅))} : Finset (Finset V × Finset V))
    (al d) ⟨(∅, ∅), by simpa using he⟩
  obtain ⟨p3, hp3, hm3⟩ := exists_max_image
    ({p | IsB r Bad p ∧ (p ≠ p1 ∨ p = (∅, ∅)) ∧ (p ≠ p2 ∨ p = (∅, ∅))} :
      Finset (Finset V × Finset V)) (al d) ⟨(∅, ∅), by simpa using he⟩
  simp only [mem_filter, mem_univ, true_and] at hp1 hm1 hp2 hm2 hp3 hm3
  have hsum1 : ∀ p q, IsB r Bad p → IsB r Bad q → (p ≠ q ∨ p = (∅, ∅)) →
      al d p + al d q ≤ al d p1 + al d p2 := by
    intro p q hp hq hpq
    by_cases c : p = (∅, ∅)
    · rw [c, a0]; have := hm1 q hq; omega
    by_cases c1 : p = p1
    · have := hm2 q ⟨hq, Or.inl (fun e => (hpq.resolve_right c) (c1.trans e.symm))⟩
      rw [c1]; omega
    · have := hm2 p ⟨hp, Or.inl c1⟩; have := hm1 q hq; omega
  have hsum2 : ∀ p q, IsB r Bad p → IsB r Bad q → (p ≠ q ∨ p = (∅, ∅)) →
      (p ≠ p1 ∨ p = (∅, ∅)) → (q ≠ p1 ∨ q = (∅, ∅)) →
      al d p + al d q ≤ al d p2 + al d p3 := by
    intro p q hp hq hpq h1 h2
    by_cases c : p = (∅, ∅)
    · rw [c, a0]; have := hm2 q ⟨hq, h2⟩; omega
    by_cases c1 : p = p2
    · have := hm3 q ⟨hq, h2, Or.inl (fun e => (hpq.resolve_right c) (c1.trans e.symm))⟩
      rw [c1]; omega
    · have := hm3 p ⟨hp, h1, Or.inl c1⟩; have := hm2 q ⟨hq, h2⟩; omega
  -- bad pairs are not inside one branch
  have sep : ∀ p w z, IsB r Bad p → Bad w z → (p = (∅, ∅) ∨ w ∈ p.2) →
      (p = (∅, ∅) ∨ z ∈ p.2) → p = (∅, ∅) := by
    intro p w z hp hb hw hz
    by_contra c
    replace hw := hw.resolve_left c
    replace hz := hz.resolve_left c
    rcases hp with hp | ⟨K, x, h1, h2, rfl⟩
    · exact c hp
    · rw [mem_comp] at hw hz
      have h2' := mem_Sm.1 h2
      exact h2'.2 ⟨w, z, ⟨hw.notMem h2'.1, hz.notMem h2'.1, hw.symm.trans hz, hb⟩, hw⟩
  -- the middle
  obtain ⟨-, -, ⟨u0, hu0, -, -⟩, -⟩ := h.decomp ho v
  obtain ⟨⟨x, x'⟩, hxx, hmu⟩ := exists_max_image
    ({q | Mid r Bad q.1 ∧ Mid r Bad q.2} : Finset (V × V)) (fun q => d q.1 q.2)
    ⟨(u0, u0), by simpa using hu0⟩
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hxx hmu
  have dist : ∀ w z, Bad w z → ∃ p q, IsB r Bad p ∧ IsB r Bad q ∧ (p ≠ q ∨ p = (∅, ∅)) ∧
      d w z ≤ al d p + al d q + d x x' ∧ (p = (∅, ∅) ∨ w ∈ p.2) ∧ (q = (∅, ∅) ∨ z ∈ q.2) := by
    intro w z hb
    obtain ⟨p, hp, ⟨u, hu, hu1, hu2⟩, hwp⟩ := h.decomp ho w
    obtain ⟨q, hq, ⟨u', hu', hu1', hu2'⟩, hzq⟩ := h.decomp ho z
    refine ⟨p, q, hp, hq, ?_, ?_, hwp, hzq⟩
    · by_cases e : p = q
      · subst e; exact Or.inr (sep p w z hp hb hwp hzq)
      · exact Or.inl e
    · have := hmu u u' ⟨hu, hu'⟩
      have := h.tri w u z; have := h.tri u u' z; omega
  have hvb : Bad v y := by show k < d v y + t; omega
  have ineq1 : k ≤ al d p1 + al d p2 + d x x' := by
    obtain ⟨p, q, hp, hq, hpq, hd, -, -⟩ := dist v y hvb
    have := hsum1 p q hp hq hpq; omega
  have ineq2 : k + 1 ≤ t + al d p2 + al d p3 + d x x' := by
    have : ∃ w z, Bad w z ∧ (p1 = (∅, ∅) ∨ (w ∉ p1.2 ∧ z ∉ p1.2)) := by
      rcases hp1 with hp1 | ⟨K, x, h1, h2, e⟩
      · exact ⟨v, y, hvb, Or.inl hp1⟩
      · obtain ⟨⟨w, z, hw⟩, -⟩ := ho K h1.1
        have h2' := mem_Sm.1 h2
        refine ⟨w, z, hw.2.2.2, Or.inr ?_⟩
        rw [e]
        simp only [mem_comp]
        exact ⟨fun c => h2'.2 ⟨w, z, hw, c⟩, fun c => h2'.2 ⟨w, z, hw, c.trans hw.2.2.1.symm⟩⟩
    obtain ⟨w, z, hb, hav⟩ := this
    obtain ⟨p, q, hp, hq, hpq, hd, hwp, hzq⟩ := dist w z hb
    have q1 : p ≠ p1 ∨ p = (∅, ∅) := by
      by_cases e : p = p1
      · right; rcases hwp with a | a
        · exact a
        · rcases hav with b | b
          · exact e.trans b
          · exact absurd (e ▸ a) b.1
      · exact Or.inl e
    have q2 : q ≠ p1 ∨ q = (∅, ∅) := by
      by_cases e : q = p1
      · right; rcases hzq with a | a
        · exact a
        · rcases hav with b | b
          · exact e.trans b
          · exact absurd (e ▸ a) b.2
      · exact Or.inl e
    have := hsum2 p q hp hq hpq q1 q2
    have hb' : k < d w z + t := hb
    omega
  have a21 : al d p2 ≤ al d p1 := hm1 p2 hp2.1
  -- masses
  have b1 := hp1.br ho
  have b2 := hp2.1.br ho
  have b3 := hp3.1.br ho
  have mm := h.mass_mid ho b1 b2 b3 hxx.1 hxx.2
  have m1 := h.mass_al b1.piece
  have m2 := h.mass_al b2.piece
  have m3 := h.mass_al b3.piece
  have d12 := hp1.disj ho hp2.1 (by rcases hp2.2 with a | a; exacts [Or.inl a.symm, Or.inr (Or.inr a)])
  have d13 := hp1.disj ho hp3.1 (by rcases hp3.2.1 with a | a; exacts [Or.inl a.symm, Or.inr (Or.inr a)])
  have d23 := hp2.1.disj ho hp3.1 (by rcases hp3.2.2 with a | a; exacts [Or.inl a.symm, Or.inr (Or.inr a)])
  have c1 := card_union_of_disjoint (disjoint_union_left.2 ⟨d13, d23⟩)
  rw [card_union_of_disjoint d12] at c1
  have c2 := card_add_card_compl (p1.2 ∪ p2.2 ∪ p3.2)
  rw [c1] at c2
  have g : ∀ a c M X : ℕ, (a - c) * M ≤ 3 * X → ((a:ℤ) - c) * M ≤ 3 * X := by
    intro a c M X ha
    have : ((a:ℤ) - c) * M ≤ ((a - c : ℕ):ℤ) * M :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have : ((a - c : ℕ):ℤ) * M ≤ 3 * X := by exact_mod_cast ha
    omega
  have g1 := g _ _ _ _ m1
  have g2 := g _ _ _ _ m2
  have g3 := g _ _ _ _ m3
  have g4 := g _ _ _ _ mm
  push_cast at g1 g2 g3 g4
  zify at c2 ineq1 ineq2 a21
  generalize (#(p1.2 ∪ p2.2 ∪ p3.2)ᶜ : ℤ) = zz at *
  generalize (al d p1 : ℤ) = A1 at *
  generalize (al d p2 : ℤ) = A2 at *
  have a3 : (0:ℤ) ≤ al d p3 := by omega
  generalize (al d p3 : ℤ) = A3 at *
  generalize (d x x' : ℤ) = μ at *
  have k1 := mul_le_mul_of_nonneg_left ineq1 (show (0:ℤ) ≤ N - 1 by omega)
  have k2 := mul_nonneg (show (0:ℤ) ≤ N - 2 by omega) a3
  nlinarith

/-! ### Many vertices of small eccentricity -/

lemma DD.good (h : DD r d N) (hN : 2 ≤ N) {k t : ℕ} {v y : V} (hv : d v y = k)
    (ht : 1 ≤ t) (hD : (2 * t : ℤ) ≤ (k * (N + 1) - 3 * Fintype.card V) - 24 * N) :
    (k:ℤ) * (N - 1) + (k * (N + 1) - 3 * Fintype.card V) - 2 * t * N - 13 * N ≤
      3 * #{w | ∀ z, d w z + t ≤ k} := by
  obtain ⟨K, hK, hun⟩ := h.common hN hv ht hD
  have hN' : (2:ℤ) ≤ N := by exact_mod_cast hN
  have g : ∀ a c M X : ℕ, (a - c) * M ≤ 3 * X → ((a:ℤ) - c) * M ≤ 3 * X := by
    intro a c M X ha
    have : ((a:ℤ) - c) * M ≤ ((a - c : ℕ):ℤ) * M :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have : ((a - c : ℕ):ℤ) * M ≤ 3 * X := by exact_mod_cast ha
    omega
  have hbas := g _ _ _ _ (h.basic hv)
  push_cast at hbas
  have hkbig : (k:ℤ) ≥ 2 := by nlinarith
  have hKne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hun v y ⟨by simp, by simp, h.connEmpty _ _ _ rfl, by show k < d v y + t; omega⟩
  obtain ⟨u0, hu0⟩ := hKne
  have hK1 : ∀ x ∈ K, d u0 x ≤ 1 := fun x hx => h.cl1 hK.1 hu0 hx
  have hK2 : ∀ x ∈ K, d x u0 ≤ 1 := fun x hx => h.cl1 hK.1 hx hu0
  have hout : ∃ x, x ∉ K := by
    by_contra hc
    push Not at hc
    have := h.cl1 hK.1 (hc v) (hc y); omega
  obtain ⟨y1, hy1, hmax⟩ := exists_max_image (Kᶜ) (fun x => d u0 x) (by
    obtain ⟨x, hx⟩ := hout; exact ⟨x, by simpa using hx⟩)
  rw [mem_compl] at hy1
  have hmax' : ∀ x, x ∉ K → d u0 x ≤ d u0 y1 := fun x hx => hmax x (by simpa using hx)
  have hq1 : 1 ≤ d u0 y1 := h.pos (fun e => hy1 (e ▸ hu0))
  set A := comp r K y1 with hA
  have pA : Piece r K A := piece_comp hK.1 hy1
  have pB : Piece r K (A ∪ K)ᶜ := pA.co
  set B := (A ∪ K)ᶜ with hB
  have hy1A : y1 ∈ A := mem_comp.2 .refl
  set q1 := d u0 y1 with hq1d
  set qB := B.sup (fun x => d u0 x) with hqB
  have hqB' : ∀ x ∈ B, d u0 x ≤ qB := fun x hx => le_sup (f := fun x => d u0 x) hx
  set G : Finset V := {w | ∀ z, d w z + t ≤ k} with hG
  have goodA : ∀ w ∈ A, d w u0 + max qB 1 + t ≤ k → w ∈ G := by
    intro w hw hle
    rw [hG, mem_filter]
    refine ⟨mem_univ _, fun z => ?_⟩
    have tr := h.tri w u0 z
    by_cases hzK : z ∈ K
    · have := hK1 z hzK; omega
    by_cases hzA : z ∈ A
    · by_contra hc
      rw [hA, mem_comp] at hw hzA
      exact hun w z ⟨hw.notMem hy1, hzK, hw.symm.trans hzA, by show k < d w z + t; omega⟩
    · have := hqB' z (by rw [hB, mem_compl, mem_union]; tauto); omega
  have goodB : ∀ w, d w u0 + q1 + t ≤ k → w ∈ G := by
    intro w hle
    rw [hG, mem_filter]
    refine ⟨mem_univ _, fun z => ?_⟩
    have tr := h.tri w u0 z
    by_cases hzK : z ∈ K
    · have := hK1 z hzK; omega
    · have := hmax' z hzK; omega
  have dAB : Disjoint A B := by
    rw [hB, disjoint_left]; intro x hx hx'
    rw [mem_compl, mem_union] at hx'; exact hx' (Or.inl hx)
  have cAB : #A + #B ≤ Fintype.card V := by
    rw [← card_union_of_disjoint dAB]; exact card_le_univ _
  have cG : #{x ∈ A | x ∈ G} + #{x ∈ B | x ∈ G} ≤ #G := by
    rw [← card_union_of_disjoint (disjoint_filter_filter dAB)]
    apply card_le_card
    intro x hx
    rcases mem_union.1 hx with hx | hx <;> exact (mem_filter.1 hx).2
  have mA := g _ _ _ _ (h.mass_side pA hu0 hy1A (le_refl _))
  have mA' : ((q1:ℤ) - 3) * N ≤ 3 * #A := by
    have := card_filter_le A (fun x => d u0 x ≤ d u0 y1)
    push_cast at mA; simp only [← hq1d] at mA this; omega
  have mB' : ((qB:ℤ) - 3) * N ≤ 3 * #B := by
    rcases B.eq_empty_or_nonempty with e | hne
    · have e' : qB = 0 := by rw [hqB, e]; simp
      rw [e']; push_cast; nlinarith
    · obtain ⟨y2, hy2, e2⟩ := exists_mem_eq_sup B hne (fun x => d u0 x)
      have := g _ _ _ _ (h.mass_side pB hu0 hy2 (le_refl _))
      have := card_filter_le B (fun x => d u0 x ≤ d u0 y2)
      have e3 : qB = d u0 y2 := e2
      rw [e3]; push_cast at *; omega
  -- side A
  have sideA : ((k:ℤ) - t - max qB 1 - 3) * N ≤ 3 * #{x ∈ A | x ∈ G} ∨ (∀ x ∈ A, x ∈ G) := by
    by_cases c : ∃ w ∈ A, k ≤ d w u0 + max qB 1 + t
    · left
      obtain ⟨w, hw, hle⟩ := c
      by_cases c2 : max qB 1 + t ≤ k
      · have m := g _ _ _ _ (h.flip.mass_side pA.flip hu0 hw
          (show k - (max qB 1 + t) ≤ d w u0 by omega))
        have : #{x ∈ A | d x u0 ≤ k - (max qB 1 + t)} ≤ #{x ∈ A | x ∈ G} := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx ⊢
          exact ⟨hx.1, goodA x hx.1 (by omega)⟩
        push_cast [c2] at m ⊢
        have e : ((k:ℤ) - (max (qB:ℤ) 1 + t) - 3) = (k - t - max (qB:ℤ) 1 - 3) := by ring
        rw [e] at m
        omega
      · have : ((k:ℤ) - t - max qB 1 - 3) * N ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by push_cast; omega) (by omega)
        omega
    · right
      push Not at c
      exact fun x hx => goodA x hx (c x hx).le
  have sideB : ((k:ℤ) - t - q1 - 3) * N ≤ 3 * #{x ∈ B | x ∈ G} ∨ (∀ x ∈ B, x ∈ G) := by
    by_cases c : ∃ w ∈ B, k ≤ d w u0 + q1 + t
    · left
      obtain ⟨w, hw, hle⟩ := c
      by_cases c2 : q1 + t ≤ k
      · have m := g _ _ _ _ (h.flip.mass_side pB.flip hu0 hw
          (show k - (q1 + t) ≤ d w u0 by omega))
        have : #{x ∈ B | d x u0 ≤ k - (q1 + t)} ≤ #{x ∈ B | x ∈ G} := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx ⊢
          exact ⟨hx.1, goodB x (by omega)⟩
        push_cast [c2] at m ⊢
        have e : ((k:ℤ) - (q1 + t) - 3) = (k - t - q1 - 3) := by ring
        rw [e] at m
        omega
      · have : ((k:ℤ) - t - q1 - 3) * N ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    · right
      push Not at c
      exact fun x hx => goodB x (c x hx).le
  have hmx : ((max qB 1 : ℕ):ℤ) ≤ qB + 1 := by omega
  have hmx' := mul_le_mul_of_nonneg_right hmx (show (0:ℤ) ≤ N by omega)
  have htN : (0:ℤ) ≤ t * N := by positivity
  have hkt : (t:ℤ) * N ≥ 0 := htN
  have cAB' : (3 * #A + 3 * #B : ℤ) ≤ 3 * Fintype.card V := by omega
  have cG' : (3 * #{x ∈ A | x ∈ G} + 3 * #{x ∈ B | x ∈ G} : ℤ) ≤ 3 * #G := by omega
  rcases sideA with a | a
  · rcases sideB with b | b
    · push_cast at a hmx' ⊢
      nlinarith
    · rw [filter_true_of_mem b] at cG'
      push_cast at a hmx' ⊢
      nlinarith
  · rw [filter_true_of_mem a] at cG'
    rcases sideB with b | b
    · push_cast at hmx' ⊢
      nlinarith
    · -- everything outside `K` is good, so `v ∈ K`
      have hvG : v ∉ G := by
        rw [hG, mem_filter]; intro c
        have := c.2 y; omega
      have hvK : v ∈ K := by
        by_contra c
        by_cases hvA : v ∈ A
        · exact hvG (a v hvA)
        · exact hvG (b v (by rw [hB, mem_compl, mem_union]; tauto))
      have hk1 : k ≤ 1 + q1 := by
        have := h.tri v u0 y; have := hK2 v hvK
        by_cases hyK : y ∈ K
        · have := hK1 y hyK; omega
        · have := hmax' y hyK; omega
      have hk1' : (k:ℤ) ≤ 1 + q1 := by exact_mod_cast hk1
      have := mul_le_mul_of_nonneg_right hk1' (show (0:ℤ) ≤ N by omega)
      push_cast at hmx' ⊢
      nlinarith

/-! ### Summation -/

lemma sum_lin (a N : ℝ) (H : ℕ) : ∑ t ∈ Icc 1 H, (a - 2 * t * N) = H * a - N * (H * (H + 1)) := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

lemma arith3 {k D : ℝ} (hD2 : D ≤ 2 * k) (hk : 0 ≤ k) :
    (k * (3 + 1) - D) * (D - 1000 * (3 + 1)) ≤
      (D / 2 * (k * (3 - 1) + D - 3 * D / 2) - 30 * 3 ^ 2 * k) * (3 + 1) := by
  have e : (D / 2 * (k * (3 - 1) + D - 3 * D / 2) - 30 * 3 ^ 2 * k) * (3 + 1) -
      (k * (3 + 1) - D) * (D - 1000 * (3 + 1)) = 14920 * k - 4000 * D := by ring
  linarith

lemma arith4 {N k D : ℝ} (h : 4 ≤ N) (hD : 1000 * N ≤ D) (hDk : D ≤ k + 5 * N) :
    (k * (N + 1) - D) * (D - 1000 * (N + 1)) ≤
      (D / 2 * (k * (N - 1) + D - N * D / 2) - 30 * N ^ 2 * k) * (N + 1) := by
  have hk : 995 * N ≤ k := by linarith
  have hN1 : 0 ≤ N + 1 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hD0 : 0 ≤ D := by linarith
  have key : 0 ≤ D * ((k * (N + 1) * (N - 3) / 2 - D * ((N - 2) * (N + 1) / 4 - 1)) -
      (k * N * (N + 1) / 20 - 5 / 4 * N ^ 2 * (N + 1))) := by
    apply mul_nonneg hD0
    have c0 : 0 ≤ (N - 2) * (N + 1) / 4 - 1 := by nlinarith
    have c1 := mul_nonneg (sub_nonneg.2 hDk) c0
    have c2 : 0 ≤ k * (N * (N - 4)) := mul_nonneg hk0 (mul_nonneg hN0 (by linarith))
    have c3 : 0 ≤ N * (N + 1) := mul_nonneg hN0 hN1
    have e : (k * (N + 1) * (N - 3) / 2 - D * ((N - 2) * (N + 1) / 4 - 1)) -
      (k * N * (N + 1) / 20 - 5 / 4 * N ^ 2 * (N + 1)) =
      (k + 5 * N - D) * ((N - 2) * (N + 1) / 4 - 1) + k * (N * (N - 4)) / 5 +
        5 / 2 * (N * (N + 1)) + 5 * N := by ring
    rw [e]; linarith
  have k2 : 0 ≤ (D - 1000 * N) * (N * (N + 1) * (k / 20 - 5 / 4 * N)) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hN0 hN1) (by linarith))
  have k3 : 0 ≤ N ^ 2 * (N + 1) * (20 * k - 1250 * N) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hN1) (by linarith)
  have k4 : 0 ≤ (k * (N + 1) - D) * (1000 * (N + 1)) := by
    apply mul_nonneg _ (by linarith)
    have := mul_nonneg hk0 (show 0 ≤ N - 1 by linarith)
    linarith
  linarith

lemma arith {N k D H S : ℝ} (hN : N = 3 ∨ 4 ≤ N) (hD : 1000 * N ≤ D) (hDk : D ≤ k + 5 * N)
    (h1 : H ≤ (D - 24 * N) / 2) (h2 : (D - 24 * N) / 2 ≤ H + 1)
    (hS : H * (k * (N - 1) + D - 13 * N) - N * (H * (H + 1)) ≤ 3 * S) :
    (k * (N + 1) - D) * (D - 1000 * (N + 1)) ≤ 3 * S * (N + 1) := by
  have hN3 : 3 ≤ N := by rcases hN with h | h <;> linarith
  have hk : 995 * N ≤ k := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hk0 : 0 ≤ k := by linarith
  set Q := k * (N - 1) + D - 13 * N - N * D / 2 with hQ
  have hQ0 : 0 ≤ Q := by
    have := mul_le_mul_of_nonneg_right (show D - 5 * N ≤ k by linarith) (show 0 ≤ N - 1 by linarith)
    have := mul_nonneg hN0 (show 0 ≤ D - 1000 * N by linarith)
    nlinarith
  have hD2 : D ≤ 2 * k := by linarith
  have hNk : 0 ≤ N * k := mul_nonneg hN0 hk0
  have hQ1 : Q ≤ 2 * k * N := by
    have := mul_nonneg hN0 (show 0 ≤ D by linarith)
    nlinarith
  have hH0 : 0 ≤ H := by linarith
  have s1 : H * Q ≤ 3 * S := by
    have : N * (H * (H + 1)) ≤ N * (H * (D / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hN0
      apply mul_le_mul_of_nonneg_left _ hH0
      linarith
    have e : H * Q = H * (k * (N - 1) + D - 13 * N) - N * (H * (D / 2)) := by rw [hQ]; ring
    linarith
  have s2 : D / 2 * Q - 25 * N ^ 2 * k ≤ 3 * S := by
    have a1 : (D / 2 - 25 / 2 * N) * Q ≤ H * Q := mul_le_mul_of_nonneg_right (by linarith) hQ0
    have a2 : 25 / 2 * N * Q ≤ 25 / 2 * N * (2 * k * N) := mul_le_mul_of_nonneg_left hQ1 (by linarith)
    linarith
  have s3 : D / 2 * (k * (N - 1) + D - N * D / 2) - 30 * N ^ 2 * k ≤ 3 * S := by
    have e : D / 2 * Q = D / 2 * (k * (N - 1) + D - N * D / 2) - 13 / 2 * N * D := by rw [hQ]; ring
    have : 13 / 2 * N * D ≤ 13 / 2 * N * (2 * k) := mul_le_mul_of_nonneg_left hD2 (by linarith)
    have := mul_le_mul_of_nonneg_right hN3 hNk
    linarith
  have s4 := mul_le_mul_of_nonneg_right s3 (show 0 ≤ N + 1 by linarith)
  refine le_trans ?_ s4
  rcases hN with h | h
  · rw [h]; exact arith3 hD2 hk0
  · exact arith4 h hD hDk

theorem DD.main (h : DD r d N) (hN : 3 ≤ N) {k : ℕ} {v y : V} (hv : d v y = k) (e : V → ℕ)
    (hek : ∀ w, e w ≤ k)
    (hex : ∀ w, ∃ z, e w ≤ d w z) :
    (∑ w, (e w : ℝ)) ≤ Fintype.card V * (3 * Fintype.card V / (N + 1) + 1000) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 ≤ n := by positivity
  set D : ℝ := k * (N + 1) - 3 * n with hD
  by_cases hc : D < 1000 * N
  · have hk : (k:ℝ) ≤ 3 * n / (N + 1) + 1000 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith)]
      nlinarith
    calc (∑ w, (e w : ℝ)) ≤ ∑ w : V, (3 * n / (N + 1) + 1000) :=
          sum_le_sum fun w _ => (show (e w : ℝ) ≤ k by exact_mod_cast hek w).trans hk
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  push Not at hc
  have hbas : ((k:ℝ) - 5) * N ≤ 3 * n := by
    have b := h.basic hv
    have b' : (((k - 5 : ℕ):ℝ)) * N ≤ 3 * n := by rw [hn]; exact_mod_cast b
    have : (k:ℝ) - 5 ≤ ((k - 5 : ℕ):ℝ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast (by omega : k ≤ k - 5 + 5)
    nlinarith
  have hDk : D ≤ k + 5 * N := by rw [hD]; nlinarith
  set H : ℕ := ⌊(D - 24 * N) / 2⌋₊ with hH
  have hpos : 0 ≤ (D - 24 * N) / 2 := by linarith
  have h1 : (H:ℝ) ≤ (D - 24 * N) / 2 := Nat.floor_le hpos
  have h2 : (D - 24 * N) / 2 ≤ H + 1 := (Nat.lt_floor_add_one _).le
  have hG : ∀ t ∈ Icc 1 H, ((k:ℝ) * (N - 1) + D - 13 * N) - 2 * t * N ≤
      3 * (#{w | ∀ z, d w z + t ≤ k} : ℝ) := by
    intro t ht
    rw [mem_Icc] at ht
    have ht2 : (t:ℝ) ≤ H := by exact_mod_cast ht.2
    have hz : (2 * t : ℤ) ≤ (k * (N + 1) - 3 * Fintype.card V) - 24 * N := by
      have : (2 * t : ℝ) ≤ (k * (N + 1) - 3 * Fintype.card V) - 24 * N := by
        rw [← hn, ← hD]; linarith
      exact_mod_cast this
    have := h.good (by omega) hv ht.1 hz
    have : ((k:ℝ) * (N - 1) + (k * (N + 1) - 3 * Fintype.card V) - 2 * t * N - 13 * N) ≤
      3 * (#{w | ∀ z, d w z + t ≤ k} : ℝ) := by exact_mod_cast this
    rw [← hn, ← hD] at this
    linarith
  have hcount : ∑ t ∈ Icc 1 H, #{w | ∀ z, d w z + t ≤ k} ≤ ∑ w, (k - e w) := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    rw [← card_filter]
    calc _ ≤ #(Icc 1 (k - e w)) := by
          apply card_le_card
          intro t ht
          rw [mem_filter, mem_Icc] at ht
          rw [mem_Icc]
          refine ⟨ht.1.1, ?_⟩
          obtain ⟨z, hz⟩ : ∃ z, e w ≤ d w z := hex w
          have := ht.2 z; omega
      _ = _ := by rw [Nat.card_Icc]; omega
  have hS : H * (k * (N - 1) + D - 13 * N) - N * (H * (H + 1)) ≤ 3 * ∑ w, ((k:ℝ) - e w) := by
    rw [← sum_lin]
    calc _ ≤ ∑ t ∈ Icc 1 H, 3 * (#{w | ∀ z, d w z + t ≤ k} : ℝ) := sum_le_sum hG
      _ = 3 * ((∑ t ∈ Icc 1 H, #{w | ∀ z, d w z + t ≤ k} : ℕ) : ℝ) := by
          rw [← mul_sum]; push_cast; rfl
      _ ≤ 3 * ((∑ w, (k - e w) : ℕ) : ℝ) := by
          have : ((∑ t ∈ Icc 1 H, #{w | ∀ z, d w z + t ≤ k} : ℕ) : ℝ) ≤ ((∑ w, (k - e w) : ℕ) : ℝ) := by
            exact_mod_cast hcount
          linarith
      _ = _ := by
          push_cast
          congr 1
          exact sum_congr rfl fun w _ => by rw [Nat.cast_sub (hek w)]
  have hNN : (N:ℝ) = 3 ∨ (4:ℝ) ≤ N := by
    rcases Nat.lt_or_ge N 4 with c | c
    · left; exact_mod_cast (by omega : N = 3)
    · right; exact_mod_cast c
  have fin := arith hNN hc hDk h1 h2 hS
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hn] at fin
  have e3 : (k:ℝ) * (N + 1) - D = 3 * n := by rw [hD]; ring
  rw [e3] at fin
  have hp : (0:ℝ) < N + 1 := by linarith
  have e4 : n * (3 * n / (N + 1) + 1000) = (3 * n * n + 1000 * n * (N + 1)) / (N + 1) := by
    field_simp
  rw [e4, le_div_iff₀ hp]
  nlinarith

/-! ### From the abstract data to digraphs -/

lemma ddist_spec {D : Digraph V} (hs : Strong D) (u v : V) : HasWalk D (ddist D u v) u v :=
  Nat.sInf_mem (s := {l | HasWalk D l u v}) (hs u v)

lemma ddist_le {D : Digraph V} {u v : V} {l : ℕ} (h : HasWalk D l u v) : ddist D u v ≤ l :=
  Nat.sInf_le (s := {l | HasWalk D l u v}) h

lemma HasWalk.trans {D : Digraph V} {u v : V} {a : ℕ} (h : HasWalk D a u v) :
    ∀ (b : ℕ) (w : V), HasWalk D b v w → HasWalk D (a + b) u w := by
  intro b
  induction b with
  | zero => intro w h'; have e : v = w := h'; subst e; exact h
  | succ b ih => intro w ⟨z, h1, h2⟩; exact ⟨z, ih z h1, h2⟩

lemma HasWalk.head {D : Digraph V} {u : V} : ∀ (b : ℕ) (w : V), HasWalk D (b + 1) u w →
    ∃ z, D.Adj u z ∧ HasWalk D b z w := by
  intro b
  induction b with
  | zero => rintro w ⟨z, h1, h2⟩; have e : u = z := h1; subst e; exact ⟨w, h2, rfl⟩
  | succ b ih =>
    rintro w ⟨z, h1, h2⟩
    obtain ⟨y, h3, h4⟩ := ih z h1
    exact ⟨y, h3, z, h4, h2⟩

lemma ddist_tri {D : Digraph V} (hs : Strong D) (x y z : V) :
    ddist D x z ≤ ddist D x y + ddist D y z :=
  ddist_le ((ddist_spec hs x y).trans _ _ (ddist_spec hs y z))

lemma ddist_step {D : Digraph V} {x y : V} (h : D.Adj x y) : ddist D x y ≤ 1 :=
  ddist_le ⟨x, rfl, h⟩

lemma dd_of {D : Digraph V} (hE : Eulerian D) :
    DD D.Adj (ddist D) (minDeg D + 1) := by
  obtain ⟨hl, hs, hb⟩ := hE
  have o : ∀ x, outDeg D x = #{y | D.Adj x y} := fun x => by
    unfold outDeg; rw [← Set.ncard_coe_finset]; congr 1; ext y; simp
  have i : ∀ x, inDeg D x = #{y | D.Adj y x} := fun x => by
    unfold inDeg; rw [← Set.ncard_coe_finset]; congr 1; ext y; simp
  refine ⟨hl, fun x => Nat.le_zero.1 (ddist_le (l := 0) rfl), ddist_tri hs,
    fun _ _ => ddist_step, fun x y s e => ?_, fun x y s e => ?_, fun x y e => ?_, fun x => ?_,
    fun x => ?_⟩
  · have := ddist_spec hs x y
    rw [e] at this
    obtain ⟨z, h1, h2⟩ := this
    refine ⟨z, ?_, h2⟩
    have := ddist_le h1; have := ddist_tri hs x z y; have := ddist_step h2; omega
  · have := ddist_spec hs x y
    rw [e] at this
    obtain ⟨z, h1, h2⟩ := this.head
    refine ⟨z, h1, ?_⟩
    have := ddist_le h2; have := ddist_tri hs x z y; have := ddist_step h1; omega
  · have := ddist_spec hs x y
    rw [e] at this; exact this
  · rw [← o]
    have : minDeg D ≤ min (outDeg D x) (inDeg D x) := ciInf_le (OrderBot.bddBelow _) x
    omega
  · rw [← o, ← i]; exact hb x

theorem solution : Statement := by
  refine ⟨1000, ?_⟩
  intro V _ _ D hE
  have h := dd_of hE
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset V) (ecc D) univ_nonempty
  have hex : ∀ w, ∃ z, ecc D w = ddist D w z := fun w => by
    obtain ⟨z, -, hz⟩ := exists_mem_eq_sup univ univ_nonempty (fun x => ddist D w x)
    exact ⟨z, hz⟩
  unfold avec
  rw [div_le_iff₀ hn]
  by_cases hd : 2 ≤ minDeg D
  · obtain ⟨y, hy⟩ := hex v
    have := h.main (by omega) hy.symm (ecc D) (fun w => hv w (mem_univ w))
      (fun w => by obtain ⟨z, hz⟩ := hex w; exact ⟨z, hz.le⟩)
    push_cast at this
    rw [show (minDeg D : ℝ) + 1 + 1 = minDeg D + 2 by ring] at this
    linarith
  · have hb : ∀ w, (ecc D w : ℝ) ≤ Fintype.card V := by
      intro w
      obtain ⟨z, hz⟩ := hex w
      have : #(range (ecc D w + 1)) ≤ #((univ : Finset V).image (ddist D w)) := by
        apply card_le_card
        intro s hs
        rw [mem_range] at hs
        obtain ⟨x, hx, -⟩ := h.onpath w _ z rfl s (by omega)
        exact mem_image.2 ⟨x, mem_univ x, hx⟩
      have h2 := card_image_le (s := (univ : Finset V)) (f := ddist D w)
      rw [card_range] at this
      rw [card_univ] at h2
      exact_mod_cast (by omega : ecc D w ≤ Fintype.card V)
    have hd' : (minDeg D : ℝ) ≤ 1 := by exact_mod_cast (by omega : minDeg D ≤ 1)
    have hd0 : (0:ℝ) ≤ minDeg D := by positivity
    have h3 : (Fintype.card V : ℝ) ≤ 3 * Fintype.card V / (minDeg D + 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    calc (∑ w, (ecc D w : ℝ)) ≤ ∑ w : V, (Fintype.card V : ℝ) := sum_le_sum fun w _ => hb w
      _ = Fintype.card V * Fintype.card V := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hn.le; linarith

end Swarm
