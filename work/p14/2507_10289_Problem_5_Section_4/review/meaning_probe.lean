import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Swarm
open Matrix FirstOrder

universe u

/-! ### The three geometries

The dimension of the paper is `d = n + 2` (so `n` ranges over all naturals, i.e. `d ≥ 2`), and the universe of all
three structures is `F ^ d = (Fin (n+2) → F)`. -/

/-- Relation symbols of ordered affine geometry `OAff = ⟨F^d, Bw⟩`. -/
inductive OAffRel : ℕ → Type
  | bw : OAffRel 3
/-- Relation symbols of Euclidean geometry `Eucl = ⟨F^d, ≅, Bw⟩`. -/
inductive EuclRel : ℕ → Type
  | cong : EuclRel 4
  | bw : EuclRel 3
/-- Relation symbols of relativistic spacetime `Rel = ⟨F^d, λ, Bw⟩`. -/
inductive RelRel : ℕ → Type
  | light : RelRel 2
  | bw : RelRel 3
/-- The language of `OAff`: one ternary relation symbol, no functions or constants. -/
def LOAff : FirstOrder.Language.{0,0} := ⟨fun _ => Empty, OAffRel⟩
/-- The language of `Eucl`: a 4-ary and a ternary relation symbol. -/
def LEucl : FirstOrder.Language.{0,0} := ⟨fun _ => Empty, EuclRel⟩
/-- The language of `Rel`: a binary and a ternary relation symbol. -/
def LRel : FirstOrder.Language.{0,0} := ⟨fun _ => Empty, RelRel⟩

section defs
variable {F : Type u} [Field F]

/-- Betweenness: `q = p + t (r - p)` for some `t ∈ [0,1] ⊆ F`. -/
def Bw [LinearOrder F] {d : ℕ} (p q r : Fin d → F) : Prop := ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ q = p + t • (r - p)

/-- Euclidean congruence `(p,q) ≅ (r,s)`: equal squared Euclidean distances. -/
def Cong {d : ℕ} (p q r s : Fin d → F) : Prop := ∑ i, (p i - q i)^2 = ∑ i, (r i - s i)^2

/-- Lightlike relatedness: `(p₁-q₁)² = (p₂-q₂)² + ... + (p_d-q_d)²`. -/
def Lightlike {n : ℕ} (p q : Fin (n+2) → F) : Prop :=
  (p 0 - q 0)^2 = ∑ i : Fin (n+1), (p i.succ - q i.succ)^2

/-- `OAff` over `F`. -/
instance [LinearOrder F] (d : ℕ) : LOAff.Structure (Fin d → F) where
  funMap := fun f => nomatch f
  RelMap := fun r v => match r with
    | .bw => Bw (v 0) (v 1) (v 2)
/-- `Eucl` over `F`. -/
instance [LinearOrder F] (d : ℕ) : LEucl.Structure (Fin d → F) where
  funMap := fun f => nomatch f
  RelMap := fun r v => match r with
    | .cong => Cong (v 0) (v 1) (v 2) (v 3)
    | .bw => Bw (v 0) (v 1) (v 2)
/-- `Rel` over `F`. -/
instance [LinearOrder F] (n : ℕ) : LRel.Structure (Fin (n+2) → F) where
  funMap := fun f => nomatch f
  RelMap := fun r v => match r with
    | .light => Lightlike (v 0) (v 1)
    | .bw => Bw (v 0) (v 1) (v 2)
end defs

/-- `Conc G`: the finitary relations on the universe `M` that are first-order definable in the structure `G` (an
`L`-structure on `M`) without parameters. -/
def Conc (L : FirstOrder.Language.{0,0}) (M : Type u) [L.Structure M] : Set (Σ k : ℕ, Set (Fin k → M)) :=
  {R | (∅ : Set M).Definable L R.2}

/-- The diagonal matrix `diag(1,-1,...,-1)` of the Minkowski product. -/
def minkJ (F : Type u) [Field F] (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) F :=
  Matrix.diagonal (fun i => if i = 0 then 1 else -1)

/-- `m ≠ 0` is a similarity factor of the symmetric matrix `J`: some matrix `A` has `Aᵀ J A = m J`. -/
def SimFactor {F : Type u} [Field F] {n : ℕ} (J : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F) : Prop :=
  m ≠ 0 ∧ ∃ A : Matrix (Fin (n+2)) (Fin (n+2)) F, Aᵀ * J * A = m • J

/-- arXiv:2507.10289, Problem 5 asks, for an ordered field `F` and a dimension `d ≥ 2`: is `Conc OAff` a proper subset
of `Conc Eucl ∩ Conc Rel`? The answer depends on `F` and `d = n + 2`, and this statement determines it.
(1) For all `F` and `d`: it is a proper subset iff some `c > 0` in `F` satisfies `c² ≠ (m₁ m₂)^d` for all similarity
factors `m₁` of the Euclidean and `m₂` of the Minkowski product.
(2) For `d = 2` the answer is "no" over every ordered field.
(3) For odd `d` the answer is "yes" iff some positive element of `F` is not a `d`-th power.
(4) Over the rationals the answer is "yes" for every `d ≥ 3`.
(5) Over the reals the answer is "no" for every `d ≥ 2`. -/
def Statement : Prop :=
  (∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (n : ℕ),
    Conc LOAff (Fin (n+2) → F) ⊂ Conc LEucl (Fin (n+2) → F) ∩ Conc LRel (Fin (n+2) → F) ↔
      ∃ c : F, 0 < c ∧ ∀ m₁ m₂ : F, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ → SimFactor (minkJ F n) m₂ →
        c^2 ≠ (m₁ * m₂)^(n+2)) ∧
  (∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    Conc LOAff (Fin 2 → F) = Conc LEucl (Fin 2 → F) ∩ Conc LRel (Fin 2 → F)) ∧
  (∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (n : ℕ), Odd (n+2) →
    (Conc LOAff (Fin (n+2) → F) ⊂ Conc LEucl (Fin (n+2) → F) ∩ Conc LRel (Fin (n+2) → F) ↔
      ∃ c : F, 0 < c ∧ ∀ x : F, x^(n+2) ≠ c)) ∧
  (∀ n : ℕ, 3 ≤ n+2 →
    Conc LOAff (Fin (n+2) → ℚ) ⊂ Conc LEucl (Fin (n+2) → ℚ) ∩ Conc LRel (Fin (n+2) → ℚ)) ∧
  (∀ n : ℕ, Conc LOAff (Fin (n+2) → ℝ) = Conc LEucl (Fin (n+2) → ℝ) ∩ Conc LRel (Fin (n+2) → ℝ))


/-! Reviewer checks: what membership in `Conc` and the relation symbols unfold to. -/
section review
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Membership in `Conc` is definability by a formula WITHOUT parameters. -/
example (L : FirstOrder.Language.{0,0}) (M : Type u) [L.Structure M] (k : ℕ) (R : Set (Fin k → M)) :
    (⟨k, R⟩ : Σ k : ℕ, Set (Fin k → M)) ∈ Conc L M ↔ ∃ φ : L.Formula (Fin k), ∀ x, x ∈ R ↔ φ.Realize x := by
  show (∅ : Set M).Definable L R ↔ _
  rw [Set.empty_definable_iff]
  simp only [Set.ext_iff, Set.mem_ofPred_eq]

/-- Arity 0 (excluded in the paper) is harmless: every 0-ary relation is in every `Conc`. -/
example (L : FirstOrder.Language.{0,0}) (M : Type u) [L.Structure M] (R : Set (Fin 0 → M)) :
    (⟨0, R⟩ : Σ k : ℕ, Set (Fin k → M)) ∈ Conc L M := by
  show (∅ : Set M).Definable L R
  rcases Set.eq_empty_or_nonempty R with h | ⟨x, hx⟩
  · rw [h]; exact Set.definable_empty
  · have : R = Set.univ := by ext y; simp [Subsingleton.elim y x, hx]
    rw [this]; exact Set.definable_univ

example (d : ℕ) (v : Fin 3 → Fin d → F) :
    Language.Structure.RelMap (L := LOAff) OAffRel.bw v ↔ ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ v 1 = v 0 + t • (v 2 - v 0) := Iff.rfl
example (d : ℕ) (v : Fin 3 → Fin d → F) :
    Language.Structure.RelMap (L := LEucl) EuclRel.bw v ↔ ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ v 1 = v 0 + t • (v 2 - v 0) := Iff.rfl
example (n : ℕ) (v : Fin 3 → Fin (n+2) → F) :
    Language.Structure.RelMap (L := LRel) RelRel.bw v ↔ ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ v 1 = v 0 + t • (v 2 - v 0) := Iff.rfl
example (d : ℕ) (v : Fin 4 → Fin d → F) :
    Language.Structure.RelMap (L := LEucl) EuclRel.cong v ↔
      ∑ i, (v 0 i - v 1 i)^2 = ∑ i, (v 2 i - v 3 i)^2 := Iff.rfl
/-- d = 4: time is coordinate 0. -/
example (v : Fin 2 → Fin (2+2) → ℚ) :
    Language.Structure.RelMap (L := LRel) RelRel.light v ↔
      (v 0 0 - v 1 0)^2 = (v 0 1 - v 1 1)^2 + (v 0 2 - v 1 2)^2 + (v 0 3 - v 1 3)^2 := by
  show Lightlike _ _ ↔ _
  simp [Lightlike, Fin.sum_univ_three]
end review
end Swarm
