import Mathlib
namespace Swarm
open Finset Classical

set_option linter.unusedSectionVars false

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
