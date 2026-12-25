import Mathlib
namespace Swarm
open Finset

/-- An `m`-fold cover (DP-cover, correspondence cover) of a graph `G` with vertex set `W` of the
cover graph: `H` is a graph on `W`, the sets `L v` partition `W`, the edges of `H` between
`L u` and `L v` form a matching for every pair of adjacent vertices `u, v` of `G`,
and every edge of `H` arises in this way. -/
structure DPCover {V : Type} (G : SimpleGraph V) (W : Type) where
  /-- the cover graph -/
  H : SimpleGraph W
  /-- the list of a vertex -/
  L : V → Set W
  /-- the lists partition the vertex set of the cover graph -/
  partition : ∀ w, ∃! v, w ∈ L v
  /-- between the lists of adjacent vertices the edges form a matching -/
  matching : ∀ u v, G.Adj u v → ∀ a ∈ L u, ∀ b ∈ L v, ∀ b' ∈ L v, H.Adj a b → H.Adj a b' → b = b'
  /-- there are no other edges -/
  edges : ∀ a b, H.Adj a b → ∃ u v, G.Adj u v ∧ a ∈ L u ∧ b ∈ L v

namespace DPCover
variable {V W : Type} {G : SimpleGraph V}

/-- The set `E_H(L(u), L(v))` of edges of the cover graph between two lists. -/
def edgesBetween (K : DPCover G W) (u v : V) : Set (Sym2 W) :=
  {e | e ∈ K.H.edgeSet ∧ ∃ a ∈ K.L u, ∃ b ∈ K.L v, e = s(a, b)}

/-- The cover is `m`-fold: every list has exactly `m` elements. -/
def IsFold (K : DPCover G W) (m : ℕ) : Prop := ∀ v, (K.L v).ncard = m

/-- An `m`-fold cover is full if there are exactly `m` edges between the lists
of any two adjacent vertices. -/
def IsFull (K : DPCover G W) (m : ℕ) : Prop := ∀ u v, G.Adj u v → (K.edgesBetween u v).ncard = m

/-- A proper colouring of `G` from the cover: an independent transversal, that is, an independent set
of the cover graph containing exactly one element of every list. -/
def IsColoring (K : DPCover G W) (T : Set W) : Prop :=
  (∀ v, ∃! w, w ∈ T ∧ w ∈ K.L v) ∧ K.H.IsIndepSet T

/-- The number `P_DP(G, H)` of proper colourings of `G` from the cover. -/
noncomputable def numColorings (K : DPCover G W) : ℕ := {T : Set W | K.IsColoring T}.ncard

end DPCover

/-- The dual DP color function `P*_DP(G, m)`: the maximum number of proper colourings over all
full `m`-fold covers of `G`. -/
noncomputable def dualDP {V : Type} (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sSup {k | ∃ (W : Type) (_ : Finite W) (K : DPCover G W),
    K.IsFold m ∧ K.IsFull m ∧ k = K.numColorings}

/-- The colour set `K` of a `lam`-colouring of a signed graph: `{-t, ..., -1, 0, 1, ..., t}` when
`lam = 2t + 1`, and `{-t, ..., -1, 1, ..., t}` when `lam = 2t`. -/
def signedColors (lam : ℕ) : Set ℤ :=
  {z | |z| ≤ ((lam / 2 : ℕ) : ℤ) ∧ (Even lam → z ≠ 0)}

/-- The number `P_SG(lam)` of proper `lam`-colourings of the signed graph `SG = (G, σ)`: maps `f`
from the vertices to the colour set `K` with `f u ≠ σ(uv) f v` for every edge `uv` of `G`. -/
noncomputable def signedCount {V : Type} (G : SimpleGraph V) (σ : G.edgeSet → ℤˣ) (lam : ℕ) : ℕ :=
  {f : V → ℤ | (∀ v, f v ∈ signedColors lam) ∧
    ∀ (u v : V) (h : G.Adj u v), f u ≠ ((σ ⟨s(u, v), h⟩ : ℤˣ) : ℤ) * f v}.ncard

/-- Question 4 of J. A. Mudrock and G. Sharbel, "On Polynomial Representations of Dual DP Color
Functions" (arXiv:2407.04807), in the affirmative: let `n ≥ 1`, `G = K_n`, let `σ` be identically
`-1` on the edges and `SG = (G, σ)`; then `P*_DP(K_n, 2l) = P_SG(2l)` for each `l ≥ 1`. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ l : ℕ, 1 ≤ l →
    dualDP (⊤ : SimpleGraph (Fin n)) (2 * l) =
      signedCount (⊤ : SimpleGraph (Fin n)) (fun _ => -1) (2 * l)

section core
open scoped Classical
noncomputable section

/-- one coordinate of the threshold shift: the entry `x` is increased by one if `x ≤ s` -/
def bump (s x : ℕ) : ℕ := x + if x ≤ s then 1 else 0

lemma bump_mono (s : ℕ) : Monotone (bump s) := by
  intro x y h; unfold bump; split_ifs <;> omega

/-- The recursive upper bound: `Psi m n a` bounds the number of colourings when `a i` of the `m`
colours have been deleted at vertex `i`. -/
def Psi (m : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℤ
  | 0, _ => 1
  | n + 1, a => ∑ s ∈ range (m - a 0), Psi m n (fun j => bump s (a j.succ))

lemma Psi_nonneg (m : ℕ) : ∀ n a, 0 ≤ Psi m n a
  | 0, _ => by simp [Psi]
  | n + 1, a => by unfold Psi; exact sum_nonneg fun _ _ => Psi_nonneg m n _

lemma Psi_anti (m : ℕ) : ∀ n, Antitone (Psi m n)
  | 0 => fun _ _ _ => by simp [Psi]
  | n + 1 => by
    intro a b h
    unfold Psi
    refine (sum_le_sum fun s _ => Psi_anti m n
      (show (fun j : Fin n => bump s (a j.succ)) ≤ fun j => bump s (b j.succ) from
        fun j => bump_mono s (h j.succ))).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Psi_nonneg m n _
    have h0 : a 0 ≤ b 0 := h 0
    exact range_mono (by omega)

/-- `Psi` is supermodular. -/
lemma Psi_super (m : ℕ) : ∀ n (a b : Fin n → ℕ),
    Psi m n a + Psi m n b ≤ Psi m n (a ⊔ b) + Psi m n (a ⊓ b)
  | 0, _, _ => by simp [Psi]
  | n + 1, a, b => by
    wlog hab : a 0 ≤ b 0 generalizing a b with H
    · have := H b a (by omega)
      rw [sup_comm, inf_comm] at this
      linarith
    have e1 : (a ⊔ b) 0 = b 0 := by simp [hab]
    have e2 : (a ⊓ b) 0 = a 0 := by simp [hab]
    have hs : ∀ s, (fun j : Fin n => bump s ((a ⊔ b) j.succ))
        = (fun j : Fin n => bump s (a j.succ)) ⊔ fun j => bump s (b j.succ) := by
      intro s; funext j; exact (bump_mono s).map_sup _ _
    have hi : ∀ s, (fun j : Fin n => bump s ((a ⊓ b) j.succ))
        = (fun j : Fin n => bump s (a j.succ)) ⊓ fun j => bump s (b j.succ) := by
      intro s; funext j; exact (bump_mono s).map_inf _ _
    simp only [Psi, e1, e2, hs, hi]
    have hsub : range (m - b 0) ⊆ range (m - a 0) := range_mono (by omega)
    rw [← sum_sdiff hsub, ← sum_sdiff hsub, add_assoc, ← sum_add_distrib]
    have h1 := sum_le_sum fun s (_ : s ∈ range (m - b 0)) => Psi_super m n
      (fun j : Fin n => bump s (a j.succ)) (fun j => bump s (b j.succ))
    have h2 := sum_le_sum fun s (_ : s ∈ range (m - a 0) \ range (m - b 0)) => Psi_anti m n
      (inf_le_left : (fun j : Fin n => bump s (a j.succ)) ⊓ (fun j => bump s (b j.succ)) ≤ _)
    rw [sum_add_distrib] at h1 ⊢
    rw [sum_add_distrib] at h1
    linarith

/-- A supermodular antitone set function lies below a modular function which agrees with it on
the chain of the sets `{j ∈ T | a j ≤ s}`. -/
lemma greedy {ι : Type} (h : Finset ι → ℤ) (a : ι → ℕ)
    (hsm : ∀ J K, h J + h K ≤ h (J ∪ K) + h (J ∩ K)) (hanti : ∀ J K, J ⊆ K → h K ≤ h J)
    (T : Finset ι) : ∃ w : ι → ℤ, (∀ i, w i ≤ 0) ∧
      (∀ J ⊆ T, h J ≤ h ∅ + ∑ i ∈ J, w i) ∧
      ∀ s, h (T.filter (a · ≤ s)) = h ∅ + ∑ i ∈ T.filter (a · ≤ s), w i := by
  induction T using Finset.induction_on_max_value a with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert j T hj hmax ih =>
    obtain ⟨w, h0, h1, h2⟩ := ih
    have hw : ∀ J ⊆ T, ∑ i ∈ J, Function.update w j (h (insert j T) - h T) i = ∑ i ∈ J, w i := by
      intro J hJ
      refine sum_congr rfl fun i hi => Function.update_of_ne ?_ _ _
      rintro rfl; exact hj (hJ hi)
    have hT : h T = h ∅ + ∑ i ∈ T, w i := by
      have := h2 (a j)
      rwa [filter_true_of_mem hmax] at this
    refine ⟨Function.update w j (h (insert j T) - h T), ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst hi; simpa using hanti _ _ (subset_insert _ T)
      · simpa [Function.update_of_ne hi] using h0 i
    · intro J hJ
      by_cases hjJ : j ∈ J
      · have hs : J.erase j ⊆ T := by
          intro i hi
          exact (mem_insert.1 (hJ (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
        have e1 : J ∪ T = insert j T := by
          ext i
          have := @hJ i
          by_cases hi : i = j
          · subst hi; simp [hjJ]
          · simp only [mem_union, mem_insert, hi, false_or] at this ⊢; tauto
        have e2 : J ∩ T = J.erase j := by
          ext i
          have := @hs i
          by_cases hi : i = j
          · subst hi; simp [hj]
          · simp only [mem_inter, mem_erase, hi, ne_eq, not_false_eq_true, true_and] at this ⊢
            tauto
        have := hsm J T
        rw [e1, e2] at this
        have h3 := h1 _ hs
        rw [← add_sum_erase _ _ hjJ, hw _ hs, Function.update_self]
        linarith
      · have hs : J ⊆ T := fun i hi =>
          (mem_insert.1 (hJ hi)).resolve_left (by rintro rfl; exact hjJ hi)
        rw [hw _ hs]; exact h1 _ hs
    · intro s
      by_cases hs : a j ≤ s
      · rw [filter_true_of_mem, sum_insert hj, hw _ subset_rfl, Function.update_self]
        · linarith
        · intro i hi
          rcases mem_insert.1 hi with rfl | hi
          · exact hs
          · exact (hmax i hi).trans hs
      · rw [filter_insert, ite_eq_right hs, hw _ (filter_subset _ _)]; exact h2 s

/-- The rearrangement inequality: among all families of sets `J x` with prescribed lower bounds
for the number of `x` with `j ∈ J x`, the nested family maximises the sum. -/
lemma rearrange {ι X : Type} [Fintype ι] (h : Finset ι → ℤ) (a : ι → ℕ)
    (hsm : ∀ J K, h J + h K ≤ h (J ∪ K) + h (J ∩ K)) (hanti : ∀ J K, J ⊆ K → h K ≤ h J)
    (S : Finset X) (J : X → Finset ι) (hJ : ∀ j, #S - a j ≤ #{x ∈ S | j ∈ J x}) :
    ∑ x ∈ S, h (J x) ≤ ∑ s ∈ range #S, h (univ.filter (a · ≤ s)) := by
  obtain ⟨w, h0, h1, h2⟩ := greedy h a hsm hanti univ
  have e1 : ∀ x, ∑ i ∈ J x, w i = ∑ i, if i ∈ J x then w i else 0 := by intro x; simp
  have e2 : ∀ s, ∑ i ∈ univ.filter (a · ≤ s), w i = ∑ i, if a i ≤ s then w i else 0 := by
    intro s; rw [sum_filter]
  calc ∑ x ∈ S, h (J x) ≤ ∑ x ∈ S, (h ∅ + ∑ i ∈ J x, w i) :=
        sum_le_sum fun x _ => h1 _ (subset_univ _)
    _ = #S * h ∅ + ∑ i, (#{x ∈ S | i ∈ J x} : ℤ) * w i := by
        simp only [e1]
        rw [sum_add_distrib, sum_comm]
        simp [← sum_filter]
    _ ≤ #S * h ∅ + ∑ i, (#{s ∈ range #S | a i ≤ s} : ℤ) * w i := by
        refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
        have hc : #{s ∈ range #S | a i ≤ s} = #S - a i := by
          rw [← Nat.card_Ico]; congr 1; ext s; simp; tauto
        rw [hc]
        have h3 : ((#S - a i : ℕ) : ℤ) ≤ #{x ∈ S | i ∈ J x} := by exact_mod_cast hJ i
        exact mul_le_mul_of_nonpos_right h3 (h0 i)
    _ = ∑ s ∈ range #S, (h ∅ + ∑ i ∈ univ.filter (a · ≤ s), w i) := by
        simp only [e2]
        rw [sum_add_distrib, sum_comm]
        simp [← sum_filter]
    _ = _ := sum_congr rfl fun s _ => (h2 s).symm

variable {C : Type} [Fintype C]

/-- The colourings that avoid the deleted sets `D i` and the conflicts `s i j`, `i < j`. -/
def QQ {n : ℕ} (s : Fin n → Fin n → Equiv.Perm C) (D : Fin n → Finset C) : ℕ :=
  #{f : Fin n → C | (∀ i, f i ∉ D i) ∧ ∀ i j, i < j → f j ≠ s i j (f i)}

/-- Deleting the first vertex. -/
lemma QQ_succ {n : ℕ} (s : Fin (n + 1) → Fin (n + 1) → Equiv.Perm C) (D : Fin (n + 1) → Finset C) :
    QQ s D = ∑ x ∈ (D 0)ᶜ, QQ (fun i j => s i.succ j.succ)
      (fun j => insert (s 0 j.succ x) (D j.succ)) := by
  unfold QQ
  rw [← card_sigma]
  refine card_bij' (fun f _ => ⟨f 0, fun j => f j.succ⟩) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    simp only [mem_sigma, mem_compl, mem_filter, mem_univ, true_and, mem_insert, not_or]
    exact ⟨hf.1 0, fun i => ⟨hf.2 0 i.succ (Fin.succ_pos i), hf.1 _⟩,
      fun i j hij => hf.2 _ _ (Fin.succ_lt_succ_iff.2 hij)⟩
  · rintro ⟨x, f⟩ hf
    simp only [mem_sigma, mem_compl, mem_filter, mem_univ, true_and, mem_insert, not_or] at hf
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hf.1
      · simpa using (hf.2.1 i).2
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro _; simpa using (hf.2.1 j).1
      · intro h; exact absurd h (by simp)
      · intro h; simpa using hf.2.2 i j (Fin.succ_lt_succ_iff.1 h)
  · intro f _
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · rintro ⟨x, f⟩ _
    simp

/-- The upper bound for all covers. -/
lemma QQ_le : ∀ (n : ℕ) (s : Fin n → Fin n → Equiv.Perm C) (D : Fin n → Finset C),
    (QQ s D : ℤ) ≤ Psi (Fintype.card C) n (fun i => #(D i))
  | 0, s, D => by
    have : QQ s D ≤ 1 := by
      unfold QQ; exact (card_le_univ _).trans (by simp)
    simpa [Psi] using this
  | n + 1, s, D => by
    rw [QQ_succ]
    push_cast
    refine (sum_le_sum fun x _ => QQ_le n _ _).trans ?_
    let a : Fin n → ℕ := fun j => #(D j.succ)
    let g : Finset (Fin n) → ℤ := fun J =>
      Psi (Fintype.card C) n (fun j => a j + if j ∈ J then 1 else 0)
    let J : C → Finset (Fin n) := fun x => univ.filter fun j => s 0 j.succ x ∉ D j.succ
    have e1 : ∀ x, Psi (Fintype.card C) n (fun j => #(insert (s 0 j.succ x) (D j.succ)))
        = g (J x) := by
      intro x
      simp only [g, J]
      congr 1
      funext j
      by_cases hx : s 0 j.succ x ∈ D j.succ
      · simp [hx, a]
      · simp [hx, a]
    simp only [e1]
    have hr := rearrange g a ?_ ?_ (D 0)ᶜ J ?_
    · refine hr.trans (le_of_eq ?_)
      rw [Psi, card_compl]
      refine sum_congr rfl fun t _ => ?_
      simp [g, a, bump]
    · intro K L
      refine (Psi_super _ n _ _).trans (le_of_eq ?_)
      simp only [g]
      congr 2 <;> funext j <;> by_cases h1 : j ∈ K <;> by_cases h2 : j ∈ L <;> simp [h1, h2]
    · intro K L hKL
      refine Psi_anti _ n fun j => ?_
      have := @hKL j
      by_cases h1 : j ∈ K <;> by_cases h2 : j ∈ L <;> simp_all
    · intro j
      have h1 : ((D 0)ᶜ).filter (fun x => j ∈ J x)
          = (D 0)ᶜ \ (D j.succ).map (s 0 j.succ).symm.toEmbedding := by
        ext x
        simp only [J, mem_filter, mem_univ, true_and, mem_sdiff, mem_map_equiv, Equiv.symm_symm]
      have h2 : #(D 0)ᶜ - a j ≤ #(((D 0)ᶜ).filter (fun x => j ∈ J x)) := by
        rw [h1]
        refine le_trans ?_ (le_card_sdiff _ _)
        simp [a]
      convert h2

/-- The involution cover attains the bound. -/
lemma QQ_eq (τ : Equiv.Perm C) (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, τ x ≠ x) :
    ∀ (n : ℕ) (E : Finset C), (∀ x ∈ E, τ x ∉ E) →
      (QQ (fun _ _ : Fin n => τ) (fun _ => E) : ℤ) = Psi (Fintype.card C) n (fun _ => #E)
  | 0, E, _ => by
    have : QQ (fun _ _ : Fin 0 => τ) (fun _ => E) = 1 := by
      unfold QQ
      rw [filter_true_of_mem]
      · simp
      · intro f _; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    simp [this, Psi]
  | n + 1, E, hE => by
    rw [QQ_succ]
    push_cast
    have hmem : ∀ x ∈ Eᶜ, (QQ (fun _ _ : Fin n => τ) (fun _ => insert (τ x) E) : ℤ)
        = if x ∈ E.map τ.toEmbedding then Psi (Fintype.card C) n (fun _ => #E)
          else Psi (Fintype.card C) n (fun _ => #E + 1) := by
      intro x hx
      have hx : x ∉ E := by simpa using hx
      have hiff : x ∈ E.map τ.toEmbedding ↔ τ x ∈ E := by
        rw [mem_map_equiv, show τ.symm x = τ x from τ.symm_apply_eq.2 (hτ x).symm]
      by_cases h : τ x ∈ E
      · rw [ite_eq_left (hiff.2 h), insert_eq_of_mem h, QQ_eq τ hτ hf n E hE]
      · rw [ite_eq_right (by rwa [hiff]), QQ_eq τ hτ hf n, card_insert_of_notMem h]
        intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · rw [hτ, mem_insert, not_or]; exact ⟨(hf x).symm, hx⟩
        · rw [mem_insert, not_or]
          exact ⟨fun h => hx (τ.injective h ▸ hy), hE y hy⟩
    rw [sum_congr rfl hmem, Psi]
    have hsub : E.map τ.toEmbedding ⊆ Eᶜ := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      simpa using hE y hy
    have hk : 2 * #E ≤ Fintype.card C := by
      have := card_le_card hsub
      rw [card_map, card_compl] at this
      have := card_le_univ E
      omega
    have hR : ∀ t ∈ range (Fintype.card C - #E),
        Psi (Fintype.card C) n (fun _ => bump t #E)
        = if t ∈ range #E then Psi (Fintype.card C) n (fun _ => #E)
          else Psi (Fintype.card C) n (fun _ => #E + 1) := by
      intro t _
      by_cases h : t < #E
      · simp [bump, h, Nat.not_le.2 h]
      · simp [bump, h, Nat.not_lt.1 h]
    rw [sum_congr rfl hR]
    have hsub2 : range #E ⊆ range (Fintype.card C - #E) := range_mono (by omega)
    rw [← sum_sdiff hsub, ← sum_sdiff hsub2,
      sum_congr rfl (fun x hx => ite_eq_right (mem_sdiff.1 hx).2),
      sum_congr rfl (fun x hx => ite_eq_left hx),
      sum_congr (s₁ := range (Fintype.card C - #E) \ range #E) rfl
        (fun x hx => ite_eq_right (mem_sdiff.1 hx).2),
      sum_congr (s₁ := range #E) rfl (fun x hx => ite_eq_left hx)]
    simp only [sum_const, card_sdiff_of_subset hsub, card_sdiff_of_subset hsub2, card_map,
      card_compl, card_range]

variable {V : Type} [Fintype V]

/-- number of proper colourings of the cover of the complete graph given by the matchings `s` -/
def PP (s : V → V → Equiv.Perm C) : ℕ := #{f : V → C | ∀ i j, i ≠ j → f j ≠ s i j (f i)}

lemma PP_le (s : V → V → Equiv.Perm C) : PP s ≤ Fintype.card C ^ Fintype.card V := by
  rw [← Fintype.card_fun]; exact Finset.card_le_univ _

lemma PP_eq_QQ {n : ℕ} (s : Fin n → Fin n → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) :
    PP s = QQ s (fun _ => ∅) := by
  unfold PP QQ
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true, implies_true]
  constructor
  · intro h i j hij; exact h i j hij.ne
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact h i j h1
    · intro h2
      refine h j i h1 ?_
      rw [h2, hs j i]; simp

/-- Among all permutation covers of `K_n`, a fixed-point-free involution maximises the number of
colourings. -/
lemma PP_max {n : ℕ} (τ : Equiv.Perm C) (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, τ x ≠ x)
    (s : Fin n → Fin n → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) :
    PP s ≤ PP (fun _ _ : Fin n => τ) := by
  have h1 : τ = τ⁻¹ := by ext x; rw [Equiv.Perm.eq_inv_iff_eq]; exact hτ x
  rw [PP_eq_QQ s hs, PP_eq_QQ _ (fun _ _ => h1)]
  have h2 := QQ_le n s (fun _ => ∅)
  have h3 := QQ_eq τ hτ hf n ∅ (by simp)
  have : (QQ s (fun _ => ∅) : ℤ) ≤ QQ (fun _ _ : Fin n => τ) (fun _ => ∅) := by
    rw [h3]; exact h2
  exact_mod_cast this

end
end core

open scoped Classical in
lemma count_eq {n m : ℕ} {W : Type} (K : DPCover (⊤ : SimpleGraph (Fin n)) W)
    (e : ∀ v, Fin m ≃ K.L v) (s : Fin n → Fin n → Equiv.Perm (Fin m))
    (h : ∀ i j, i ≠ j → ∀ x y, K.H.Adj (e i x).1 (e j y).1 ↔ y = s i j x) :
    K.numColorings = PP s := by
  have huniq : ∀ i j x y, (e i x).1 = (e j y).1 → i = j := by
    intro i j x y hxy
    exact (K.partition (e i x).1).unique (e i x).2 (hxy ▸ (e j y).2)
  let Φ : (Fin n → Fin m) → Set W := fun f => Set.range (fun v => (e v (f v)).1)
  have hΦ : Function.Injective Φ := by
    intro f g hfg
    funext v
    have h1 : (e v (f v)).1 ∈ Φ g := by rw [← hfg]; exact ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := h1
    have := huniq _ _ _ _ hu
    subst this
    exact ((e u).injective (Subtype.ext hu)).symm
  have hset : {T : Set W | K.IsColoring T}
      = Φ '' ↑(univ.filter (fun f : Fin n → Fin m => ∀ i j, i ≠ j → f j ≠ s i j (f i))) := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      choose t ht htu using h1
      have hT : Φ (fun v => (e v).symm ⟨t v, (ht v).2⟩) = T := by
        ext w
        simp only [Φ, Equiv.apply_symm_apply, Set.mem_range]
        constructor
        · rintro ⟨v, rfl⟩; exact (ht v).1
        · intro hw
          obtain ⟨v, hv, -⟩ := K.partition w
          exact ⟨v, (htu v w ⟨hw, hv⟩).symm⟩
      refine ⟨_, ?_, hT⟩
      intro i j hij hcon
      have hadj := (h i j hij _ _).2 hcon
      simp only [Equiv.apply_symm_apply] at hadj
      exact h2 (ht i).1 (ht j).1 hadj.ne hadj
    · rintro ⟨f, hf, rfl⟩
      constructor
      · intro v
        refine ⟨(e v (f v)).1, ⟨⟨v, rfl⟩, (e v (f v)).2⟩, ?_⟩
        rintro w ⟨⟨u, rfl⟩, hw⟩
        have : u = v := (K.partition _).unique (e u (f u)).2 hw
        subst this; rfl
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
        by_cases hij : i = j
        · subst hij; exact hne rfl
        · exact hf i j hij ((h i j hij _ _).1 hadj)
  rw [DPCover.numColorings, hset, Set.ncard_image_of_injective _ hΦ, Set.ncard_coe_finset, PP]
  congr!

lemma exists_adj {n m : ℕ} {W : Type} [Finite W] (K : DPCover (⊤ : SimpleGraph (Fin n)) W)
    (hf : K.IsFold m) (hF : K.IsFull m) (i j : Fin n) (hij : i ≠ j) :
    ∀ a ∈ K.L i, ∃ b ∈ K.L j, K.H.Adj a b := by
  classical
  let P : Set W := {a | a ∈ K.L i ∧ ∃ b ∈ K.L j, K.H.Adj a b}
  have hsub : P ⊆ K.L i := fun a ha => ha.1
  let φ : W → Sym2 W := fun a => if h : ∃ b ∈ K.L j, K.H.Adj a b then s(a, h.choose) else s(a, a)
  have h1 : K.edgesBetween i j ⊆ φ '' P := by
    rintro e ⟨he, a, ha, b, hb, rfl⟩
    have hadj : K.H.Adj a b := he
    have hex : ∃ b ∈ K.L j, K.H.Adj a b := ⟨b, hb, hadj⟩
    refine ⟨a, ⟨ha, hex⟩, ?_⟩
    simp only [φ, hex, dite_true]
    rw [K.matching i j (by simpa using hij) a ha b hb _ hex.choose_spec.1 hadj hex.choose_spec.2]
  have h2 : m ≤ P.ncard := by
    rw [← hF i j (by simpa using hij)]
    exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have h3 : P = K.L i := Set.eq_of_subset_of_ncard_le hsub (by rw [hf i]; exact h2) (Set.toFinite _)
  intro a ha
  rw [← h3] at ha
  exact ha.2

lemma cover_perm {n m : ℕ} {W : Type} [Finite W] (K : DPCover (⊤ : SimpleGraph (Fin n)) W)
    (hf : K.IsFold m) (hF : K.IsFull m) :
    ∃ s : Fin n → Fin n → Equiv.Perm (Fin m), (∀ i j, s j i = (s i j)⁻¹) ∧
      K.numColorings = PP s := by
  classical
  have he : ∀ v, Nonempty (Fin m ≃ K.L v) := fun v =>
    ⟨(Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; exact hf v)).symm⟩
  let e : ∀ v, Fin m ≃ K.L v := fun v => (he v).some
  have hex : ∀ i j, i ≠ j → ∀ x, ∃ y, K.H.Adj (e i x).1 (e j y).1 := by
    intro i j hij x
    obtain ⟨b, hb, hadj⟩ := exists_adj K hf hF i j hij (e i x).1 (e i x).2
    exact ⟨(e j).symm ⟨b, hb⟩, by simpa using hadj⟩
  have hun : ∀ i j, i ≠ j → ∀ x y y', K.H.Adj (e i x).1 (e j y).1 → K.H.Adj (e i x).1 (e j y').1 →
      y = y' := by
    intro i j hij x y y' h1 h2
    exact (e j).injective (Subtype.ext
      (K.matching i j (by simpa using hij) _ (e i x).2 _ (e j y).2 _ (e j y').2 h1 h2))
  choose φ hφ using hex
  let s : Fin n → Fin n → Equiv.Perm (Fin m) := fun i j =>
    if hij : i = j then 1 else
      ⟨φ i j hij, φ j i (Ne.symm hij),
        fun x => hun j i (Ne.symm hij) _ _ _ (hφ j i (Ne.symm hij) _) (hφ i j hij x).symm,
        fun x => hun i j hij _ _ _ (hφ i j hij _) (hφ j i (Ne.symm hij) x).symm⟩
  refine ⟨s, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; simp [s]
    · simp only [s, hij, Ne.symm hij, dite_false]; rfl
  · refine count_eq K e s ?_
    intro i j hij x y
    have hs : s i j x = φ i j hij x := by simp only [s, hij, dite_false]; rfl
    rw [hs]
    constructor
    · intro h; exact hun i j hij _ _ _ h (hφ i j hij x)
    · rintro rfl; exact hφ i j hij x

/-- the cover of `K_n` in which every matching is the involution `τ` -/
def model (n m : ℕ) (τ : Equiv.Perm (Fin m)) (hτ : ∀ x, τ (τ x) = x) :
    DPCover (⊤ : SimpleGraph (Fin n)) (Fin n × Fin m) where
  H := { Adj := fun a b => a.1 ≠ b.1 ∧ b.2 = τ a.2
         symm := ⟨fun a b h => ⟨h.1.symm, by rw [h.2, hτ]⟩⟩
         loopless := ⟨fun a h => h.1 rfl⟩ }
  L := fun v => {p | p.1 = v}
  partition := fun w => ⟨w.1, rfl, fun _ h => h.symm⟩
  matching := by
    rintro u v _ a _ b hb b' hb' h1 h2
    exact Prod.ext (hb.trans hb'.symm) (h1.2.trans h2.2.symm)
  edges := fun a b h => ⟨a.1, b.1, by simpa using h.1, rfl, rfl⟩

lemma model_fold (n m : ℕ) (τ : Equiv.Perm (Fin m)) (hτ : ∀ x, τ (τ x) = x) :
    (model n m τ hτ).IsFold m := by
  intro v
  have : (model n m τ hτ).L v = (fun x : Fin m => (v, x)) '' Set.univ := by
    ext ⟨a, b⟩
    simp [model, eq_comm]
  rw [this, Set.ncard_image_of_injective _ (fun x y h => (Prod.ext_iff.1 h).2), Set.ncard_univ]
  simp

lemma model_full (n m : ℕ) (τ : Equiv.Perm (Fin m)) (hτ : ∀ x, τ (τ x) = x) :
    (model n m τ hτ).IsFull m := by
  intro u v huv
  have huv : u ≠ v := by simpa using huv
  have : (model n m τ hτ).edgesBetween u v = (fun x : Fin m => s((u, x), (v, τ x))) '' Set.univ := by
    ext e
    constructor
    · rintro ⟨he, ⟨a1, a2⟩, ha, ⟨b1, b2⟩, hb, rfl⟩
      have ha : a1 = u := ha
      have hb : b1 = v := hb
      have hadj : (model n m τ hτ).H.Adj (a1, a2) (b1, b2) := he
      have h2 : b2 = τ a2 := hadj.2
      subst ha hb h2
      exact ⟨a2, trivial, rfl⟩
    · rintro ⟨x, -, rfl⟩
      refine ⟨?_, (u, x), rfl, (v, τ x), rfl, rfl⟩
      change (model n m τ hτ).H.Adj (u, x) (v, τ x)
      exact ⟨huv, rfl⟩
  rw [this, Set.ncard_image_of_injective _ ?_, Set.ncard_univ]
  · simp
  · intro x y h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (Prod.ext_iff.1 h1).2
    · exact absurd (Prod.ext_iff.1 h1).1 huv

lemma model_count (n m : ℕ) (τ : Equiv.Perm (Fin m)) (hτ : ∀ x, τ (τ x) = x) :
    (model n m τ hτ).numColorings = PP (fun _ _ : Fin n => τ) := by
  refine count_eq _ (fun v => ⟨fun x => ⟨(v, x), rfl⟩, fun p => p.1.2, fun _ => rfl, ?_⟩) _ ?_
  · rintro ⟨⟨a, b⟩, h⟩
    have h : a = v := h
    subst h; rfl
  · intro i j hij x y
    exact ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩

lemma dual_bdd (n m : ℕ) : BddAbove {k | ∃ (W : Type) (_ : Finite W)
    (K : DPCover (⊤ : SimpleGraph (Fin n)) W), K.IsFold m ∧ K.IsFull m ∧ k = K.numColorings} := by
  refine ⟨m ^ n, ?_⟩
  rintro k ⟨W, hW, K, h1, h2, rfl⟩
  obtain ⟨s, -, hs⟩ := cover_perm K h1 h2
  rw [hs]
  simpa using PP_le s

/-- the order-preserving bijection from `{0, ..., 2l-1}` to `{-l, ..., -1, 1, ..., l}` -/
def lab (l : ℕ) (x : Fin (2 * l)) : ℤ := if (x : ℕ) < l then (x : ℤ) - l else (x : ℤ) - l + 1

lemma lab_inj (l : ℕ) : Function.Injective (lab l) := by
  intro x y h
  unfold lab at h
  ext
  split_ifs at h <;> omega

lemma lab_rev (l : ℕ) (x : Fin (2 * l)) : lab l (Fin.revPerm x) = - lab l x := by
  have := x.2
  unfold lab
  simp only [Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> omega

lemma lab_mem (l : ℕ) (z : ℤ) : z ∈ signedColors (2 * l) ↔ ∃ x, lab l x = z := by
  have h0 : 2 * l / 2 = l := by omega
  simp only [signedColors, Set.mem_ofPred_eq, h0, even_two_mul, true_implies, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hz : z < 0
    · refine ⟨⟨(z + l).toNat, by omega⟩, ?_⟩
      unfold lab; simp only; split_ifs <;> omega
    · refine ⟨⟨(z + l - 1).toNat, by omega⟩, ?_⟩
      unfold lab; simp only; split_ifs <;> omega
  · rintro ⟨x, rfl⟩
    have := x.2
    unfold lab
    split_ifs <;> omega

lemma signed_eq (n l : ℕ) : signedCount (⊤ : SimpleGraph (Fin n)) (fun _ => -1) (2 * l)
    = PP (fun _ _ : Fin n => (Fin.revPerm : Equiv.Perm (Fin (2 * l)))) := by
  classical
  have hinj : Function.Injective (fun (f : Fin n → Fin (2 * l)) v => lab l (f v)) :=
    fun f g h => funext fun v => lab_inj l (congrFun h v)
  have hset : {f : Fin n → ℤ | (∀ v, f v ∈ signedColors (2 * l)) ∧
      ∀ (u v : Fin n) (_ : (⊤ : SimpleGraph (Fin n)).Adj u v), f u ≠ (((-1 : ℤˣ)) : ℤ) * f v}
      = (fun (f : Fin n → Fin (2 * l)) v => lab l (f v)) '' ↑(univ.filter
        (fun f : Fin n → Fin (2 * l) => ∀ i j, i ≠ j → f j ≠ Fin.revPerm (f i))) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      choose g hg using fun v => (lab_mem l _).1 (h1 v)
      refine ⟨g, fun i j hij hc => ?_, funext hg⟩
      refine h2 j i (by simpa using hij.symm) ?_
      rw [← hg, ← hg, hc, lab_rev]; simp
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fun v => (lab_mem l _).2 ⟨_, rfl⟩, fun u v huv hc => ?_⟩
      refine hg v u (by simpa using huv.symm) (lab_inj l ?_)
      rw [lab_rev]; simpa using hc
  rw [signedCount, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, PP]
  congr!

theorem solution : Statement := by
  intro n _ l _
  have h1 : ∀ x : Fin (2 * l), Fin.revPerm (Fin.revPerm x) = x := fun x => by simp
  have h2 : ∀ x : Fin (2 * l), Fin.revPerm x ≠ x := by
    intro x h
    have := congrArg Fin.val h
    simp only [Fin.revPerm_apply, Fin.val_rev] at this
    omega
  rw [signed_eq]
  have hmem : PP (fun _ _ : Fin n => (Fin.revPerm : Equiv.Perm (Fin (2 * l)))) ∈
      {k | ∃ (W : Type) (_ : Finite W) (K : DPCover (⊤ : SimpleGraph (Fin n)) W),
        K.IsFold (2 * l) ∧ K.IsFull (2 * l) ∧ k = K.numColorings} :=
    ⟨_, inferInstance, model n (2 * l) _ h1, model_fold n _ _ h1, model_full n _ _ h1,
      (model_count n _ _ h1).symm⟩
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup (dual_bdd n _) hmem)
  rintro k ⟨W, hW, K, hK1, hK2, rfl⟩
  obtain ⟨s, hs, hc⟩ := cover_perm K hK1 hK2
  rw [hc]
  exact PP_max _ h1 h2 s hs
end Swarm
