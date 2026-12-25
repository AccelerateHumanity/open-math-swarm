import Mathlib

namespace Swarm

open CoxeterSystem

variable {n : ℕ} {W : Type} [Group W]

/-- Right weak order: `v ≤_R w` iff `v` is a prefix of a reduced expression of `w`. -/
def WeakLE (cs : CoxeterSystem (CoxeterMatrix.B n) W) (v w : W) : Prop :=
  ∃ u, v * u = w ∧ cs.length v + cs.length u = cs.length w

/-- Bruhat order, as in the paper: some reduced expression of `v` is a subword of some
reduced expression of `w`. -/
def BruhatLE (cs : CoxeterSystem (CoxeterMatrix.B n) W) (v w : W) : Prop :=
  ∃ a b : List (Fin n), cs.IsReduced a ∧ cs.IsReduced b ∧ cs.wordProd a = v ∧
    cs.wordProd b = w ∧ a.Sublist b

/-- The standard parabolic subgroup `W_J` as a subset of `W`. -/
def Parabolic (cs : CoxeterSystem (CoxeterMatrix.B n) W) (J : Set (Fin n)) : Set W :=
  (Subgroup.closure (cs.simple '' J) : Subgroup W)

/-- The quotient `^J W`: elements with no left descent in `J`, i.e. the minimal
representatives of the cosets in `W_J \ W`. -/
def Quot (cs : CoxeterSystem (CoxeterMatrix.B n) W) (J : Set (Fin n)) : Set W :=
  {w | ∀ j ∈ J, ¬ cs.IsLeftDescent w j}

/-- A middle order on a subset `X` of `W` (used for `W`, `W_J`, `^J W`): the order relation of a
distributive lattice on `X` which refines the right weak order and is refined by the Bruhat
order. -/
def IsMiddleOrder (cs : CoxeterSystem (CoxeterMatrix.B n) W) (X : Set W)
    (r : X → X → Prop) : Prop :=
  (∃ L : DistribLattice X, ∀ x y : X, L.le x y ↔ r x y) ∧
  (∀ x y : X, WeakLE cs x y → r x y) ∧ (∀ x y : X, r x y → BruhatLE cs x y)

/-- `I` is the list of positions of the lexicographically first reduced subword of `ω`
with product `w`. -/
def IsSort (cs : CoxeterSystem (CoxeterMatrix.B n) W) (ω : List (Fin n)) (w : W)
    (I : List (Fin ω.length)) : Prop :=
  I.Pairwise (· < ·) ∧ cs.wordProd (I.map ω.get) = w ∧ I.length = cs.length w ∧
  ∀ K : List (Fin ω.length), K.Pairwise (· < ·) → cs.wordProd (K.map ω.get) = w →
    K.length = cs.length w → I ≤ K

/-- The `ω`-sorting order: inclusion of sorting position sets. -/
def SortLE (cs : CoxeterSystem (CoxeterMatrix.B n) W) (ω : List (Fin n)) (v w : W) : Prop :=
  ∃ I K, IsSort cs ω v I ∧ IsSort cs ω w K ∧ I ⊆ K

/-- `ω` is a reduced word for the longest element `w₀` of `W`. -/
def IsLongestWord (cs : CoxeterSystem (CoxeterMatrix.B n) W) (ω : List (Fin n)) : Prop :=
  cs.IsReduced ω ∧ ∀ w : W, cs.length w ≤ cs.length (cs.wordProd ω)

/-- Definition 8.3: the `^Jω`-sorting order on `^J W` is the restriction of the `ω`-sorting order
for a reduced word `ω` of `w₀` having `^Jω` as a suffix. -/
def QuotSortLE (cs : CoxeterSystem (CoxeterMatrix.B n) W) (J : Set (Fin n)) (Jω : List (Fin n))
    (x y : Quot cs J) : Prop :=
  ∃ α : List (Fin n), IsLongestWord cs (α ++ Jω) ∧ SortLE cs (α ++ Jω) x y

/-- The descending list `j, j-1, ..., i` of natural numbers (`ω_{j,i}` in the paper). -/
def desc (j i : ℕ) : List ℕ := (List.range' i (j + 1 - i)).reverse

/-- `ϖ_{k,i} = k k+1 ... n-1 n n-1 ... i+1 i`. -/
def piWord (n k i : ℕ) : List ℕ := List.range' k (n - k) ++ desc n i

/-- Word (i): `ϖ_{k,1} ϖ_{k,2} ... ϖ_{k,k}` (generators written `1, ..., n`). -/
def wordI (n k : ℕ) : List ℕ := (List.range' 1 k).flatMap (piWord n k)

/-- Word (ii): `ω_{k,1} ω_{k+1,2} ... ω_{n-1,n-k} ω_{n,1} ... ω_{n,k}`. -/
def wordII (n k : ℕ) : List ℕ :=
  (List.range' 1 (n - k)).flatMap (fun i => desc (k + i - 1) i) ++
  (List.range' 1 k).flatMap (fun i => desc n i)

/-- The generators are `s_1, ..., s_n` in the paper and are indexed by `Fin n` in Mathlib;
`letters l u` says that `u` is the word `l` read in `Fin n`. -/
def letters (l : List ℕ) (u : List (Fin n)) : Prop := u.map (fun i => (i : ℕ) + 1) = l

/-- Conjecture 8.4 of arXiv:2606.12129v2 for `W = B_n`: every middle order on `W` is the product of
a middle order on `W_J` and a middle order on `^J W` for a maximal parabolic subgroup `W_J`,
under the factorization `w = w_J * ^Jw`. -/
def Conj84 (n : ℕ) : Prop :=
  ∀ (W : Type) [Group W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
    (r : ↥(Set.univ : Set W) → ↥(Set.univ : Set W) → Prop), IsMiddleOrder cs Set.univ r →
    ∃ k : Fin n, ∃ r₁ : Parabolic cs {k}ᶜ → Parabolic cs {k}ᶜ → Prop,
      ∃ r₂ : Quot cs {k}ᶜ → Quot cs {k}ᶜ → Prop,
      IsMiddleOrder cs _ r₁ ∧ IsMiddleOrder cs _ r₂ ∧
      ∀ (a b : Parabolic cs {k}ᶜ) (c d : Quot cs {k}ᶜ),
        r ⟨a * c, trivial⟩ ⟨b * d, trivial⟩ ↔ r₁ a b ∧ r₂ c d

/-- Conjecture 8.6 of arXiv:2606.12129v2: for `J = S \ {s_k}` the middle orders on `^J W`, `W = B_n`,
are exactly the two sorting orders given by the words (i) and (ii). -/
def Conj86 (n : ℕ) : Prop :=
  ∀ (W : Type) [Group W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (k : Fin n)
    (u v : List (Fin n)), letters (wordI n (k + 1)) u → letters (wordII n (k + 1)) v →
    ∀ r : Quot cs {k}ᶜ → Quot cs {k}ᶜ → Prop, IsMiddleOrder cs _ r ↔
      ((∀ x y, r x y ↔ QuotSortLE cs {k}ᶜ u x y) ∨ (∀ x y, r x y ↔ QuotSortLE cs {k}ᶜ v x y))

/-- Conjectures 8.4 (for `W = B_n`, `n ≥ 3`) and 8.6 (for all `n ≥ 1`) of
L. Schwob, Middle orders: all distributive lattices between weak and Bruhat, arXiv:2606.12129v2. -/
def Statement : Prop := (∀ n, 3 ≤ n → Conj84 n) ∧ (∀ n, 1 ≤ n → Conj86 n)

example : wordI 4 2 = [2,3,4,3,2,1,2,3,4,3,2] := by decide
example : wordII 4 2 = [2,1,3,2,4,3,2,1,4,3,2] := by decide

/-- Order part of the splitting criterion (Lemma 7 of the write-up): if `q` and `y` both cover `x`
and an element `s` is below `q` and `y` but not below `x`, then `q = y`. -/
theorem cover_unique {L : Type*} [Lattice L] {s x q y : L} (hx : ¬ s ≤ x)
    (hq : x ⋖ q) (hsq : s ≤ q) (hy : x ⋖ y) (hsy : s ≤ y) : q = y := by
  have hlt : x < x ⊔ s := lt_of_le_of_ne le_sup_left (fun h => hx (h ▸ le_sup_right))
  have h1 : x ⊔ s = q := (hq.eq_or_eq le_sup_left (sup_le hq.le hsq)).resolve_left hlt.ne'
  have h2 : x ⊔ s = y := (hy.eq_or_eq le_sup_left (sup_le hy.le hsy)).resolve_left hlt.ne'
  exact h1.symm.trans h2

/-- An atom of a distributive lattice is join prime. -/
theorem atom_prime {L : Type*} [DistribLattice L] [OrderBot L] {s a b : L} (hs : IsAtom s)
    (h : s ≤ a ⊔ b) : s ≤ a ∨ s ≤ b := by
  rcases hs.le_iff.mp (inf_le_left : s ⊓ a ≤ s) with h1 | h1
  · right
    have : s = s ⊓ a ⊔ s ⊓ b := by rw [← inf_sup_left, inf_eq_left.mpr h]
    rw [h1, bot_sup_eq] at this
    exact this ▸ inf_le_right
  · left; exact inf_eq_left.mp h1

/-
DRAFT. The definitions and the statement were written in the parallel route C. Remaining: `solution`.
Plan (numbers of writeup.md, route B): signed-permutation model of the Coxeter group; Lemma 1, 2, 3;
class words in {-,0,+}; Prop. 1, Lemma 4, 5, Theorem A; Lemma 6, Prop. 2 (sorting words);
Lemma 7-9; Theorem B by induction from n = 3 (finite check), using the type A classification.
-/
theorem solution : Statement := by
  sorry

end Swarm
