import Mathlib

namespace Swarm

/-- A proper conflict-free `L`-colouring of `G`: a map `φ` with `φ v ∈ L v` for every vertex `v`,
adjacent vertices getting different colours, and such that for every non-isolated vertex `v`
(one with a neighbour) some colour appears exactly once on the open neighbourhood of `v`, i.e.
some neighbour `u` of `v` has a colour different from that of every other neighbour `w` of `v`. -/
def IsProperConflictFreeListColoring {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ)
    (φ : V → ℕ) : Prop :=
  (∀ v, φ v ∈ L v) ∧
  (∀ u v, G.Adj u v → φ u ≠ φ v) ∧
  (∀ v, (∃ u, G.Adj v u) → ∃ u, G.Adj v u ∧ ∀ w, G.Adj v w → w ≠ u → φ w ≠ φ u)

/-- `G` is proper conflict-free `(ℓ · degree + k)`-choosable: for every assignment `L` of finite
lists of colours (natural numbers) with `|L v| ≥ ℓ · d(v) + k` for every vertex `v`, there is a
proper conflict-free `L`-colouring of `G`. -/
def ProperConflictFreeDegreeChoosable {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, l * G.degree v + k ≤ (L v).card) →
    ∃ φ : V → ℕ, IsProperConflictFreeListColoring G L φ

/-- Wang and Zhang, "Proper conflict-free choosability of planar graphs", arXiv:2512.22805,
Problem 5.5 (affirmative answer): every finite simple graph is proper conflict-free
`(2 · degree + 1)`-choosable. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ProperConflictFreeDegreeChoosable G 2 1

/-- Greedy colouring: the vertices of `S` are coloured, and every vertex `v` with a neighbour in
`S` has a distinguished neighbour `c v` in `S` whose colour is unique among the neighbours of `v`
in `S`. -/
lemma greedy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (hL : ∀ v, 2 * G.degree v + 1 ≤ (L v).card) (S : Finset V) :
    ∃ (φ : V → ℕ) (c : V → V), (∀ v ∈ S, φ v ∈ L v) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → φ u ≠ φ v) ∧
      (∀ v, (∃ u ∈ S, G.Adj v u) → c v ∈ S ∧ G.Adj v (c v) ∧
        ∀ w ∈ S, G.Adj v w → w ≠ c v → φ w ≠ φ (c v)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, id, by simp, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨φ, c, h1, h2, h3⟩ := ih
    -- colours to avoid at `a`
    let F : Finset ℕ :=
      (G.neighborFinset a).image φ ∪ (G.neighborFinset a).image (fun u => φ (c u))
    have hF : F.card < (L a).card := by
      have e1 := Finset.card_union_le ((G.neighborFinset a).image φ)
        ((G.neighborFinset a).image (fun u => φ (c u)))
      have e2 : ((G.neighborFinset a).image φ).card ≤ G.degree a := Finset.card_image_le
      have e3 : ((G.neighborFinset a).image (fun u => φ (c u))).card ≤ G.degree a :=
        Finset.card_image_le
      have e4 := hL a
      change ((G.neighborFinset a).image φ ∪
        (G.neighborFinset a).image (fun u => φ (c u))).card < _
      omega
    obtain ⟨x, hxL, hxF⟩ := Finset.exists_mem_notMem_of_card_lt_card hF
    have hx1 : ∀ u, G.Adj a u → φ u ≠ x := fun u hu e =>
      hxF (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, by simpa using hu, e⟩))
    have hx2 : ∀ u, G.Adj a u → φ (c u) ≠ x := fun u hu e =>
      hxF (Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, by simpa using hu, e⟩))
    have hne : ∀ v ∈ S, v ≠ a := fun v hv e => ha (e ▸ hv)
    classical
    refine ⟨Function.update φ a x, fun v => if ∃ u ∈ S, G.Adj v u then c v else a, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simpa using hxL
      · simpa [Function.update_of_ne (hne v hv)] using h1 v hv
    · intro u hu v hv huv
      rcases Finset.mem_insert.1 hu with hua | huS <;>
        rcases Finset.mem_insert.1 hv with hva | hvS
      · subst hua; subst hva; exact absurd huv G.irrefl
      · subst hua
        rw [Function.update_self, Function.update_of_ne (hne v hvS)]
        exact (hx1 v huv).symm
      · subst hva
        rw [Function.update_self, Function.update_of_ne (hne u huS)]
        exact hx1 u huv.symm
      · rw [Function.update_of_ne (hne u huS), Function.update_of_ne (hne v hvS)]
        exact h2 u huS v hvS huv
    · rintro v ⟨u, hu, hvu⟩
      by_cases hv : ∃ u ∈ S, G.Adj v u
      · obtain ⟨g1, g2, g3⟩ := h3 v hv
        simp only [ite_eq_left hv]
        refine ⟨Finset.mem_insert_of_mem g1, g2, ?_⟩
        intro w hw hvw hwc
        rw [Function.update_of_ne (hne _ g1)]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [Function.update_self]
          exact (hx2 v hvw.symm).symm
        · rw [Function.update_of_ne (hne w hw)]
          exact g3 w hw hvw hwc
      · simp only [ite_eq_right hv]
        have hua : u = a := (Finset.mem_insert.1 hu).resolve_right fun h => hv ⟨u, h, hvu⟩
        refine ⟨Finset.mem_insert_self _ _, hua ▸ hvu, ?_⟩
        intro w hw hvw hwa
        exact absurd ⟨w, (Finset.mem_insert.1 hw).resolve_left hwa, hvw⟩ hv

theorem solution : Statement := by
  intro V _ G _ L hL
  classical
  obtain ⟨φ, c, h1, h2, h3⟩ := greedy G L hL Finset.univ
  refine ⟨φ, fun v => h1 v (Finset.mem_univ v),
    fun u v h => h2 u (Finset.mem_univ u) v (Finset.mem_univ v) h, ?_⟩
  rintro v ⟨u, hu⟩
  obtain ⟨-, g2, g3⟩ := h3 v ⟨u, Finset.mem_univ u, hu⟩
  exact ⟨c v, g2, fun w hw hne => g3 w (Finset.mem_univ w) hw hne⟩

end Swarm
