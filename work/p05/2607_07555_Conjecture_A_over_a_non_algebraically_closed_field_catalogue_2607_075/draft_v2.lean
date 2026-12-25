import Mathlib

namespace Swarm

open scoped Matrix

/-- A presentation of a finite-dimensional `k`-algebra `L` as a bound path algebra `kQ/I`
with `I` admissible, expressed inside `L`: `V` is the vertex set, `arr i j` the set of arrows
from `i` to `j`, `e i` the image of the trivial path at `i`, `a x` the image of the arrow `x`.
The conditions say that the `e i` are nonzero orthogonal idempotents with sum `1`, that
`L / rad L` has dimension `|V|`, and that the arrows `i ⟶ j` lie in `e j * rad L * e i` and
induce a basis of `e j (rad L / rad² L) e i`. (Paths are composed from right to left.) -/
structure Presentation (k L : Type) [Field k] [Ring L] [Algebra k L] where
  V : Type
  [fintypeV : Fintype V]
  arr : V → V → Type
  [fintypeArr : ∀ i j, Fintype (arr i j)]
  e : V → L
  a : ∀ {i j : V}, arr i j → L
  e_ne : ∀ i, e i ≠ 0
  e_idem : ∀ i, e i * e i = e i
  e_orth : ∀ i j, i ≠ j → e i * e j = 0
  e_sum : ∑ i, e i = 1
  split : Module.finrank k (L ⧸ Ring.jacobson L) = Fintype.card V
  a_mem : ∀ {i j : V} (x : arr i j), a x ∈ Ring.jacobson L ∧ e j * a x * e i = a x
  a_indep : ∀ (i j : V) (c : arr i j → k),
    ∑ x, c x • a x ∈ (Ring.jacobson L) ^ 2 → c = 0
  a_span : ∀ (i j : V) (r : L), r ∈ Ring.jacobson L →
    ∃ c : arr i j → k, e j * r * e i - ∑ x, c x • a x ∈ (Ring.jacobson L) ^ 2

attribute [instance] Presentation.fintypeV Presentation.fintypeArr

/-- The two conditions of BHK, Definition 3.1, for a given presentation: at most two arrows
start and at most two end at each vertex, and every arrow `x` has at most one arrow `y` with
`y x ≠ 0` and at most one arrow `z` with `x z ≠ 0`. -/
def Presentation.IsSpecialBiserial {k L : Type} [Field k] [Ring L] [Algebra k L]
    (P : Presentation k L) : Prop :=
  (∀ i, Fintype.card (Σ j, P.arr i j) ≤ 2) ∧ (∀ j, Fintype.card (Σ i, P.arr i j) ≤ 2) ∧
  (∀ (i j : P.V) (x : P.arr i j) (y y' : Σ l, P.arr j l),
    P.a y.2 * P.a x ≠ 0 → P.a y'.2 * P.a x ≠ 0 → y = y') ∧
  (∀ (i j : P.V) (x : P.arr i j) (z z' : Σ l, P.arr l i),
    P.a x * P.a z.2 ≠ 0 → P.a x * P.a z'.2 ≠ 0 → z = z')

/-- `L` is special biserial if some presentation of `L` satisfies Definition 3.1. -/
def SpecialBiserial (k L : Type) [Field k] [Ring L] [Algebra k L] : Prop :=
  ∃ P : Presentation k L, P.IsSpecialBiserial

/-- A nonzero module that is not an internal direct sum of two nonzero submodules. -/
def Indecomposable (L M : Type) [Ring L] [AddCommGroup M] [Module L M] : Prop :=
  Nontrivial M ∧ ∀ A B : Submodule L M, IsCompl A B → A = ⊥ ∨ B = ⊥

/-- A finite complete irredundant list of the finitely generated indecomposable left
`L`-modules; `L` is representation-finite iff such a list exists. -/
structure IndecList (k L : Type) [Field k] [Ring L] [Algebra k L] where
  I : Type
  [fintypeI : Fintype I]
  [decI : DecidableEq I]
  M : I → Type
  [acg : ∀ i, AddCommGroup (M i)]
  [modk : ∀ i, Module k (M i)]
  [modL : ∀ i, Module L (M i)]
  [tower : ∀ i, IsScalarTower k L (M i)]
  finite : ∀ i, Module.Finite L (M i)
  indec : ∀ i, Indecomposable L (M i)
  irredundant : ∀ i j, Nonempty (M i ≃ₗ[L] M j) → i = j
  complete : ∀ (N : Type) [AddCommGroup N] [Module L N], Module.Finite L N →
    Indecomposable L N → ∃ i, Nonempty (N ≃ₗ[L] M i)

attribute [instance] IndecList.fintypeI IndecList.decI IndecList.acg IndecList.modk
  IndecList.modL IndecList.tower

/-- The similarity matrix `(dim_k Hom_L(M i, M j))` of the category of indecomposables. -/
noncomputable def IndecList.simMatrix {k L : Type} [Field k] [Ring L] [Algebra k L]
    (D : IndecList k L) : Matrix D.I D.I ℚ :=
  fun i j => (Module.finrank k (D.M i →ₗ[L] D.M j) : ℚ)

/-- Conjecture A of Børve, Horiatakis and Kalck, *Magnitude of module categories*,
arXiv:2607.07555, over an arbitrary field `k`: for a representation-finite bound path algebra
`L` of rank `n`, the similarity matrix of the indecomposables is invertible, its magnitude
(sum of the entries of the inverse) is at least `n`, and it equals `n` iff `L` is special
biserial. -/
def Statement : Prop :=
  ∀ (k L : Type) [Field k] [Ring L] [Algebra k L] [Module.Finite k L]
    (P : Presentation k L) (D : IndecList k L),
    IsUnit D.simMatrix ∧
    (Fintype.card P.V : ℚ) ≤ ∑ i, ∑ j, D.simMatrix⁻¹ i j ∧
    (∑ i, ∑ j, D.simMatrix⁻¹ i j = (Fintype.card P.V : ℚ) ↔ SpecialBiserial k L)

/-! ### Proved parts of the written argument

The lemmas below are complete. They do not prove `Statement`: see the comment at the end. -/

/-- End of the proof of Theorem 1: if the Euler form gives `t = t² q` with `q` an integer and
`t` is a positive natural number, then `t = 1`. -/
theorem euler_form_forces_one (t : ℕ) (q : ℤ) (ht : 0 < t) (h : (t : ℤ) = (t : ℤ) ^ 2 * q) :
    t = 1 := by
  have h0 : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1 : (t : ℤ) * q = 1 := by
    apply mul_left_cancel₀ h0
    linear_combination -h
  have h2 : (t : ℤ) ∣ 1 := ⟨q, h1.symm⟩
  have h3 : t ∣ 1 := by exact_mod_cast h2
  exact Nat.dvd_one.mp h3

section Descent

variable {k L : Type} [Field k] [Ring L] [Algebra k L]

/-- Left multiplication of an arrow by `1 - z` with `z` in the radical changes it only
modulo the square of the radical. -/
theorem sub_mul_congr {z a : L} (hz : z ∈ Ring.jacobson L) (ha : a ∈ Ring.jacobson L) :
    a - (1 - z) * a ∈ (Ring.jacobson L) ^ 2 := by
  have : a - (1 - z) * a = z * a := by noncomm_ring
  rw [this, show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
  exact Ideal.mul_mem_mul hz ha

/-- Replacing every arrow `x : i ⟶ j` by `(1 - z x) x`, with `z x` in the radical of
`e j * L * e j`, gives another presentation with the same quiver. -/
def Presentation.modify (P : Presentation k L) (z : ∀ {i j : P.V}, P.arr i j → L)
    (hz : ∀ {i j : P.V} (x : P.arr i j), z x ∈ Ring.jacobson L)
    (hze : ∀ {i j : P.V} (x : P.arr i j), P.e j * z x = z x * P.e j) : Presentation k L where
  V := P.V
  fintypeV := P.fintypeV
  arr := P.arr
  fintypeArr := P.fintypeArr
  e := P.e
  a := fun x => (1 - z x) * P.a x
  e_ne := P.e_ne
  e_idem := P.e_idem
  e_orth := P.e_orth
  e_sum := P.e_sum
  split := P.split
  a_mem := by
    intro i j x
    obtain ⟨h1, h2⟩ := P.a_mem x
    refine ⟨Ideal.mul_mem_left _ _ h1, ?_⟩
    have hc : P.e j * (1 - z x) = (1 - z x) * P.e j := by
      rw [mul_sub, sub_mul, hze x, mul_one, one_mul]
    calc P.e j * ((1 - z x) * P.a x) * P.e i
        = (P.e j * (1 - z x)) * P.a x * P.e i := by simp only [mul_assoc]
      _ = (1 - z x) * (P.e j * P.a x * P.e i) := by rw [hc]; simp only [mul_assoc]
      _ = (1 - z x) * P.a x := by rw [h2]
  a_indep := by
    intro i j c hc
    apply P.a_indep i j c
    have h : ∑ x, c x • P.a x - ∑ x, c x • ((1 - z x) * P.a x) ∈ (Ring.jacobson L) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (sub_mul_congr (hz x) (P.a_mem x).1)
    simpa using Submodule.add_mem _ h hc
  a_span := by
    intro i j r hr
    obtain ⟨c, hc⟩ := P.a_span i j r hr
    refine ⟨c, ?_⟩
    have h : ∑ x, c x • P.a x - ∑ x, c x • ((1 - z x) * P.a x) ∈ (Ring.jacobson L) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (sub_mul_congr (hz x) (P.a_mem x).1)
    simpa using Submodule.add_mem _ hc h

/-- Last part of step (iii) of Theorem 3. `Z x y` says that the arrows `x : i ⟶ j` and
`y : j ⟶ l` compose to zero in the special biserial presentation over the algebraic closure.
Hypotheses: the quiver satisfies the degree bounds; outside `Z` successors and predecessors
are unique; for `Z x y` one has `y x = y w x` with `w` in the radical of `e j * L * e j`; and
for given `x` at most one `y` with `Z x y` has `y s x ≠ 0` for some `s` in `e j * L * e j`.
Then the algebra is special biserial. That these hypotheses hold is parts (i), (ii) of
Theorem 3 of the write-up and is not formalized. -/
theorem specialBiserial_of_corrections (P : Presentation k L)
    (Z : ∀ {i j l : P.V}, P.arr i j → P.arr j l → Prop)
    (hout : ∀ i, Fintype.card (Σ j, P.arr i j) ≤ 2)
    (hin : ∀ j, Fintype.card (Σ i, P.arr i j) ≤ 2)
    (hsucc : ∀ (i j : P.V) (x : P.arr i j) (y y' : Σ l, P.arr j l),
      ¬ Z x y.2 → ¬ Z x y'.2 → y = y')
    (hpred : ∀ (i j : P.V) (x : P.arr i j) (w w' : Σ l, P.arr l i),
      ¬ Z w.2 x → ¬ Z w'.2 x → w = w')
    (hcorr : ∀ (i j l : P.V) (x : P.arr i j) (y : P.arr j l), Z x y →
      ∃ w ∈ Ring.jacobson L, P.e j * w = w * P.e j ∧ P.a y * P.a x = P.a y * w * P.a x)
    (huniq : ∀ (i j : P.V) (x : P.arr i j) (y y' : Σ l, P.arr j l), Z x y.2 → Z x y'.2 →
      (∃ s, P.e j * s = s * P.e j ∧ P.a y.2 * s * P.a x ≠ 0) →
      (∃ s, P.e j * s = s * P.e j ∧ P.a y'.2 * s * P.a x ≠ 0) → y = y') :
    SpecialBiserial k L := by
  classical
  have key : ∀ (i j : P.V) (x : P.arr i j), ∃ w ∈ Ring.jacobson L, P.e j * w = w * P.e j ∧
      ∀ y : Σ l, P.arr j l, Z x y.2 → P.a y.2 * (1 - w) * P.a x = 0 := by
    intro i j x
    by_cases h : ∃ y : Σ l, P.arr j l, Z x y.2 ∧
        ∃ s, P.e j * s = s * P.e j ∧ P.a y.2 * s * P.a x ≠ 0
    · obtain ⟨y, hy, hs⟩ := h
      obtain ⟨w, hw, hwe, hyw⟩ := hcorr _ _ _ x y.2 hy
      refine ⟨w, hw, hwe, fun y' hy' => ?_⟩
      by_contra hne
      have hc : P.e j * (1 - w) = (1 - w) * P.e j := by
        rw [mul_sub, sub_mul, hwe, mul_one, one_mul]
      have : y = y' := huniq i j x y y' hy hy' hs ⟨1 - w, hc, hne⟩
      subst this
      apply hne
      rw [mul_sub, sub_mul, mul_one, hyw, sub_self]
    · refine ⟨0, Submodule.zero_mem _, by simp, fun y hy => ?_⟩
      by_contra hne
      exact h ⟨y, hy, 1 - 0, by simp, hne⟩
  choose w hw hwe hwz using key
  let P' := P.modify (fun {i j} x => w i j x) (fun x => hw _ _ x) (fun x => hwe _ _ x)
  have hzero : ∀ (i j l : P.V) (x : P.arr i j) (y : P.arr j l), Z x y →
      ((1 - w _ _ y) * P.a y) * ((1 - w _ _ x) * P.a x) = 0 := by
    intro i j l x y hxy
    have := hwz i j x ⟨l, y⟩ hxy
    calc _ = (1 - w _ _ y) * (P.a y * (1 - w _ _ x) * P.a x) := by simp only [mul_assoc]
      _ = 0 := by rw [this, mul_zero]
  refine ⟨P', hout, hin, ?_, ?_⟩
  · intro i j x y y' hy hy'
    exact hsucc i j x y y' (fun h => hy (hzero _ _ _ x y.2 h)) (fun h => hy' (hzero _ _ _ x y'.2 h))
  · intro i j x v v' hv hv'
    exact hpred i j x v v' (fun h => hv (hzero _ _ _ v.2 x h)) (fun h => hv' (hzero _ _ _ v'.2 x h))

end Descent

/- DRAFT, NOT A PROOF. Still missing in Lean: Theorem 1 (radical layers, realization, graded
modules, almost split sequences), Theorem 2 (base change of almost split sequences), parts (i)
and (ii) of Theorem 3 (string algebras), and Enomoto's theorem over an algebraically closed
field. -/
theorem solution : Statement := by
  sorry

end Swarm
