import Swarm.Cown_arXiv_2610_17846_Open_Problem_3_10_4fb74fd0
/-! Reviewer's sanity checks of the definitions behind `Swarm.Statement`. -/
namespace SwarmReview
open Swarm
universe u v w

/-- Pairs `(k, y)` with `|y - a| ≤ z k`, preordered by `k`. -/
structure Pt {X : Type u} [Lattice X] [AddCommGroup X] {κ : Type u} (z : κ → X) (a : X) :
    Type u where
  k : κ
  y : X
  h : |y - a| ≤ z k

instance {X : Type u} [Lattice X] [AddCommGroup X] {κ : Type u} [Preorder κ] (z : κ → X) (a : X) :
    Preorder (Pt z a) := Preorder.lift Pt.k

/-- Order continuity for nets indexed in the universe of `X` gives it for nets in every universe. -/
theorem all_universes {X : Type u} {Y : Type v} [Lattice X] [AddCommGroup X]
    [Lattice Y] [AddCommGroup Y] {T : X → Y} (hT : OrderContinuous T)
    {ι : Type w} [Preorder ι] (x : ι → X) (a : X) (h : OrderTendsto x a) :
    OrderTendsto (fun i => T (x i)) (T a) := by
  obtain ⟨κ, _, _, _, z, hz, z0, h⟩ := h
  let J := Pt z a
  have h0 : ∀ k, |a - a| ≤ z k := fun k => by
    have := z0.1 ⟨k, rfl⟩
    simpa [abs] using this
  have : IsDirected J (· ≤ ·) := ⟨fun p q => by
    obtain ⟨k, h1, h2⟩ := exists_ge_ge p.k q.k
    exact ⟨⟨k, a, h0 k⟩, show p.k ≤ k from h1, show q.k ≤ k from h2⟩⟩
  have : Nonempty J := ⟨⟨Classical.arbitrary κ, a, h0 _⟩⟩
  have ht : OrderTendsto (fun p : J => p.y) a :=
    ⟨κ, inferInstance, inferInstance, inferInstance, z, hz, z0, fun k =>
      ⟨⟨k, a, h0 k⟩, fun p hp => p.h.trans (hz hp)⟩⟩
  obtain ⟨κ', i1, i2, i3, z', hz', z0', h'⟩ := hT J _ a ht
  refine ⟨κ', i1, i2, i3, z', hz', z0', fun b => ?_⟩
  obtain ⟨p, hp⟩ := h' b
  obtain ⟨i, hi⟩ := h p.k
  exact ⟨i, fun j hj => hp ⟨p.k, x j, hi j hj⟩ (le_refl p.k)⟩

/-- The Archimedean property agrees with the usual one. -/
theorem arch_iff (X : Type u) [Lattice X] [AddCommGroup X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] :
    RieszArchimedean X ↔ ∀ x y : X, (∀ n : ℕ, n • x ≤ y) → x ≤ 0 := by
  have key : ∀ (n : ℕ) (x e : X), x ≤ (1 / ((n : ℝ) + 1)) • e ↔ (n + 1) • x ≤ e := by
    intro n x e
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e1 : ((n : ℝ) + 1) • x = (n + 1) • x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]; push_cast; rfl
    constructor
    · intro h
      have := smul_le_smul_of_nonneg_left h hn.le
      rwa [smul_smul, mul_one_div_cancel hn.ne', one_smul, e1] at this
    · intro h
      have := smul_le_smul_of_nonneg_left h (one_div_pos.2 hn).le
      rwa [← e1, smul_smul, one_div_mul_cancel hn.ne', one_smul] at this
  constructor
  · intro h x y hxy
    have hy : 0 ≤ y := by simpa using hxy 0
    refine (h y hy).2 ?_
    rintro _ ⟨n, rfl⟩
    exact (key n x y).2 (hxy (n + 1))
  · intro h e he
    refine ⟨?_, fun l hl => h l e fun n => ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact smul_nonneg (by positivity) he
    · cases n with
      | zero => simpa using he
      | succ n => exact (key n l e).1 (hl ⟨n, rfl⟩)

/-- The hypotheses are satisfiable on a nonzero space: `X = Y = ℝ`, `T = id`. -/
theorem nonvacuous : RieszArchimedean ℝ ∧ OrthogonallyAdditive (id : ℝ → ℝ) ∧
    OrderContinuous (id : ℝ → ℝ) := by
  refine ⟨(arch_iff ℝ).2 fun x y h => ?_, fun _ _ _ => rfl, fun _ _ _ _ _ _ h => h⟩
  by_contra hx
  obtain ⟨n, hn⟩ := Archimedean.arch (y + 1) (not_le.1 hx)
  linarith [h n]

#check @Swarm.solution
#print axioms Swarm.solution
#print axioms all_universes
#print axioms arch_iff
#print axioms nonvacuous
end SwarmReview
