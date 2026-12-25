import Mathlib

namespace Swarm

open Set

/-- The unique union `C_S` (Definition 2.13): the set of elements that lie in exactly one of the
sets `C i` with `i ∈ S`. -/
def uniqueUnion {α ι : Type*} (C : ι → Set α) (S : Set ι) : Set α :=
  {e | ∃! i, i ∈ S ∧ e ∈ C i}

/-- A cycle of a matroid is a union of circuits. -/
def IsCycle {α : Type*} (M : Matroid α) (X : Set α) : Prop :=
  ∃ F : Set (Set α), (∀ D ∈ F, M.IsCircuit D) ∧ X = ⋃₀ F

/-- A cycle system of a matroid `M` of corank `g = |E| - rk(M)` (Definition 2.14): a set
`{C_1, ..., C_g}` of `g` cycles, listed without repetition, such that the unique union `C_S` is
dependent for every nonempty `S ⊆ [g]`. -/
structure IsCycleSystem {α : Type*} (M : Matroid α) {g : ℕ} (C : Fin g → Set α) : Prop where
  corank : M.eRank + g = M.E.encard
  injective : Function.Injective C
  isCycle : ∀ i, IsCycle M (C i)
  dep : ∀ S : Set (Fin g), S.Nonempty → M.Dep (uniqueUnion C S)

/-- A circuit system is a cycle system all of whose members are circuits. -/
def IsCircuitSystem {α : Type*} (M : Matroid α) {g : ℕ} (C : Fin g → Set α) : Prop :=
  IsCycleSystem M C ∧ ∀ i, M.IsCircuit (C i)

/-- A matroid is connected if every two distinct elements of its ground set lie in a common
circuit. -/
def IsConnected {α : Type*} (M : Matroid α) : Prop :=
  ∀ x ∈ M.E, ∀ y ∈ M.E, x ≠ y → ∃ D, M.IsCircuit D ∧ x ∈ D ∧ y ∈ D

/-- Question 7.6 of Dochtermann, Huang, Mawhinney, Oh and Xu, "Matroids with cycle systems are
regular" (arXiv:2609.13361), read as the assertion that the answer is yes: if `M` is a connected
matroid on a finite ground set, with circuit system `C = {C_1, ..., C_g}`, then the unique union
operator `P([g]) → P(E)`, `S ↦ C_S`, is injective. -/
def Statement : Prop :=
  ∀ (α : Type) (M : Matroid α), M.E.Finite → IsConnected M →
    ∀ (g : ℕ) (C : Fin g → Set α), IsCircuitSystem M C →
      Function.Injective (uniqueUnion C)

/-- The uniform matroid `U_{1,6}` on `{0, ..., 5}`: six pairwise parallel non-loops. -/
def U : Matroid (Fin 6) := (Matroid.freeOn (univ : Set Unit)).comap (fun _ => ())

lemma U_E : U.E = univ := by simp [U]

lemma U_indep (I : Set (Fin 6)) : U.Indep I ↔ I.Subsingleton := by
  simp only [U, Matroid.comap_indep_iff, Matroid.freeOn_indep_iff, subset_univ, true_and]
  exact ⟨fun h x hx y hy => h hx hy rfl, fun h x hx y hy _ => h hx hy⟩

lemma U_dep {X : Set (Fin 6)} {x y : Fin 6} (hx : x ∈ X) (hy : y ∈ X) (h : x ≠ y) :
    U.Dep X := by
  rw [← Matroid.not_indep_iff (by simp [U_E]), U_indep]
  exact fun hs => h (hs hx hy)

lemma U_pair {x y : Fin 6} (h : x ≠ y) : U.IsCircuit {x, y} := by
  rw [Matroid.isCircuit_iff]
  refine ⟨U_dep (x := x) (y := y) (by simp) (by simp) h, fun D hD hs => ?_⟩
  refine hs.antisymm ?_
  have hn : ¬ D.Subsingleton := fun hh => hD.not_indep ((U_indep D).2 hh)
  rw [not_subsingleton_iff] at hn
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  have h1 := hs ha
  have h2 := hs hb
  simp only [mem_insert_iff, mem_singleton_iff] at h1 h2
  rintro z (rfl | rfl) <;> grind

lemma U_rank : U.eRank = 1 := by
  have hb : U.IsBase {0} := by
    rw [Matroid.isBase_iff_maximal_indep, maximal_iff]
    refine ⟨(U_indep _).2 subsingleton_singleton, fun J hJ hs => ?_⟩
    exact hs.antisymm fun z hz => (U_indep J).1 hJ hz (hs rfl)
  rw [← hb.encard_eq_eRank, encard_singleton]

/-- First ends of the five edges of the tree with edges `01, 02, 03, 14, 15`. -/
def p : Fin 5 → Fin 6 := ![0, 0, 0, 1, 1]
/-- Second ends of these edges. -/
def q : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]

/-- The circuit system: `{0,1}, {0,2}, {0,3}, {1,4}, {1,5}`. -/
def C (i : Fin 5) : Set (Fin 6) := {p i, q i}

lemma pq (i : Fin 5) : p i ≠ q i := by revert i; decide

lemma mem_uu (S : Set (Fin 5)) (T : Finset (Fin 5)) (h : ∀ i, i ∈ T ↔ i ∈ S) (e : Fin 6) :
    e ∈ uniqueUnion C S ↔ ∃ i, (i ∈ T ∧ (e = p i ∨ e = q i)) ∧
      ∀ j, (j ∈ T ∧ (e = p j ∨ e = q j)) → j = i := by
  simp [uniqueUnion, C, ExistsUnique, h]

lemma leaves : ∀ T : Finset (Fin 5), T.Nonempty → ∃ x y : Fin 6, x ≠ y ∧
    (∃ i, (i ∈ T ∧ (x = p i ∨ x = q i)) ∧ ∀ j, (j ∈ T ∧ (x = p j ∨ x = q j)) → j = i) ∧
    (∃ i, (i ∈ T ∧ (y = p i ∨ y = q i)) ∧ ∀ j, (j ∈ T ∧ (y = p j ∨ y = q j)) → j = i) := by
  decide +kernel

lemma C_inj : Function.Injective C := by
  have key : ∀ i j : Fin 5, (∀ e : Fin 6, (e = p i ∨ e = q i) ↔ (e = p j ∨ e = q j)) → i = j := by
    decide +kernel
  intro i j h
  refine key i j fun e => ?_
  have := Set.ext_iff.1 h e
  simpa [C] using this

lemma C_system : IsCircuitSystem U C := by
  refine ⟨⟨?_, C_inj, fun i => ⟨{C i}, ?_, by simp⟩, fun S hS => ?_⟩, fun i => U_pair (pq i)⟩
  · rw [U_rank, U_E, encard_univ]
    simp
    norm_num
  · rintro D rfl
    exact U_pair (pq i)
  · classical
    have hT : ∀ i, i ∈ S.toFinset ↔ i ∈ S := fun i => mem_toFinset
    obtain ⟨x, y, hxy, hx, hy⟩ := leaves S.toFinset (by simpa using hS)
    exact U_dep ((mem_uu S _ hT x).2 hx) ((mem_uu S _ hT y).2 hy) hxy

lemma collision : uniqueUnion C univ = uniqueUnion C {i | i ≠ 0} := by
  ext e
  rw [mem_uu univ Finset.univ (by simp), mem_uu {i | i ≠ 0} (Finset.univ.erase 0) (by simp)]
  revert e
  decide +kernel

/-- The answer to Question 7.6 is no: in `U_{1,6}` the circuit system
`{0,1}, {0,2}, {0,3}, {1,4}, {1,5}` has the same unique union, `{2,3,4,5}`, with and without its
first member. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := h (Fin 6) U (toFinite _)
    (fun x _ y _ hxy => ⟨{x, y}, U_pair hxy, by simp, by simp⟩) 5 C C_system collision
  have h2 : (0 : Fin 5) ∈ {i : Fin 5 | i ≠ 0} := h1 ▸ mem_univ 0
  exact h2 rfl

end Swarm
