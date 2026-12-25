import Mathlib

/-!
# Conjecture 5.25(b) of Berenstein, Greenstein and Li, "Hecke monoids, their homomorphisms and
parabolicity" (arXiv:2605.09761v3) is false.

The counterexample is the homomorphism from the Hecke monoid of type `B₂` to the one of type `A₄`
with `s₁ ↦ w₀^{2,3}` and `s₂ ↦ w₀^{1,2,4}`.
-/

namespace Swarm

open FreeMonoid

/-! ## Hecke monoids -/

/-- The alternating product `x y x y ⋯` with `n` factors, starting with `x`. -/
def alt {M : Type*} [Monoid M] : ℕ → M → M → M
  | 0, _, _ => 1
  | n + 1, x, y => x * alt n y x

/-- The defining relations of the Hecke monoid `(W(M), ⋆)`: every generator is idempotent, and
the braid relations of `M` hold (the entry `0` of a Mathlib Coxeter matrix stands for `∞`, for which
there is no relation). -/
inductive HeckeRel {B : Type} (M : CoxeterMatrix B) : FreeMonoid B → FreeMonoid B → Prop
  | idem (i : B) : HeckeRel M (of i * of i) (of i)
  | braid (i j : B) (h : M i j ≠ 0) :
      HeckeRel M (alt (M i j) (of i) (of j)) (alt (M i j) (of j) (of i))

/-- The Hecke monoid (0-Hecke monoid) `(W(M), ⋆)` of a Coxeter matrix `M`. -/
abbrev Hecke {B : Type} (M : CoxeterMatrix B) : Type := PresentedMonoid (HeckeRel M)

/-- The generator `s i` of the Hecke monoid. -/
def s {B : Type} (M : CoxeterMatrix B) (i : B) : Hecke M := PresentedMonoid.of (HeckeRel M) i

/-- The support of `x`: the set of all `i` such that `s i` occurs in a word for `x`. (It does not
depend on the word, see `mem_supp_word`.) -/
def supp {B : Type} {M : CoxeterMatrix B} (x : Hecke M) : Set B :=
  {i | ∃ w : List B, (w.map (s M)).prod = x ∧ i ∈ w}

/-- `x` is the element `w₀^J`, the longest element of the parabolic subgroup `W_J`: it has support
`J` and absorbs `s j` on both sides for all `j ∈ J`. There is at most one such element
(`IsLongest.unique`), and it exists exactly when `W_J` is finite. -/
def IsLongest {B : Type} (M : CoxeterMatrix B) (J : Set B) (x : Hecke M) : Prop :=
  supp x = J ∧ ∀ j ∈ J, s M j * x = x ∧ x * s M j = x

/-- `J` and `K` are orthogonal: `m_{jk} = 2` for all `j ∈ J`, `k ∈ K`. -/
def Orth {B : Type} (M : CoxeterMatrix B) (J K : Set B) : Prop := ∀ j ∈ J, ∀ k ∈ K, M j k = 2

/-- The set `[φ](i)`, that is, the support of `φ (s i)`. -/
def bra {B' B : Type} {M' : CoxeterMatrix B'} {M : CoxeterMatrix B} (f : Hecke M' →* Hecke M)
    (i : B') : Set B := supp (f (s M' i))

/-- `φ` is fully supported: the sets `[φ](i)` cover the index set of the codomain. -/
def FullySupported {B' B : Type} {M' : CoxeterMatrix B'} {M : CoxeterMatrix B}
    (f : Hecke M' →* Hecke M) : Prop := ⋃ i, bra f i = Set.univ

/-- `g` is a decoration of `f` in the sense of Lemma 3.23: there are pairwise orthogonal sets `K i`
such that `K i` is contained in `[f](j)` for all `j ≠ i` and orthogonal to `[f](i)`, and `g` sends
`s i` to the longest element of `[f](i) ∪ K i`. -/
def IsDecoration {B' B : Type} {M' : CoxeterMatrix B'} {M : CoxeterMatrix B}
    (f g : Hecke M' →* Hecke M) : Prop :=
  ∃ K : B' → Set B, (∀ i j, i ≠ j → Orth M (K i) (K j)) ∧ (∀ i j, j ≠ i → K i ⊆ bra f j) ∧
    (∀ i, Orth M (K i) (bra f i)) ∧ ∀ i, IsLongest M (bra f i ∪ K i) (g (s M' i))

/-! ## Finite types -/

/-- The Coxeter matrix of type `D_n` (`n ≥ 4`), with vertices `0, …, n-1`, the chain
`0 - 1 - ⋯ - (n-2)` and the vertex `n-1` joined to `n-3`, which is the labelling of the paper shifted
by one. (Mathlib's `CoxeterMatrix.D` also joins `n-1` to `n-2`, so it is not used here.) -/
def matD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦
    if i = j then 1
    else if ((i : ℕ) + 1 = j ∧ (j : ℕ) + 1 ≠ n) ∨ ((j : ℕ) + 1 = i ∧ (i : ℕ) + 1 ≠ n) ∨
        ((i : ℕ) + 2 = j ∧ (j : ℕ) + 1 = n) ∨ ((j : ℕ) + 2 = i ∧ (i : ℕ) + 1 = n) then 3 else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      congr 1
      simp only [eq_iff_iff]
      tauto
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp only [Matrix.of_apply, ite_eq_right h]
    split_ifs <;> decide

/-- Names of the irreducible Coxeter types of finite type. -/
inductive CType
  | A (n : ℕ) | B (n : ℕ) | D (n : ℕ) | E6 | E7 | E8 | F4 | H3 | H4 | I2 (m : ℕ)

namespace CType

/-- The rank (number of generators). -/
@[reducible] def rank : CType → ℕ
  | A n => n | B n => n | D n => n | E6 => 6 | E7 => 7 | E8 => 8 | F4 => 4 | H3 => 3 | H4 => 4
  | I2 _ => 2

/-- The Coxeter matrix. The vertex `i` of the paper is `i - 1` for `A`, `B`, `D`, `F₄`, `H₃`, `H₄`,
`I₂(m)`. For `E₆`, `E₈` Mathlib uses Bourbaki's labelling. Mathlib's `CoxeterMatrix.I m` has the
label `m + 2`. -/
def mat : (T : CType) → CoxeterMatrix (Fin T.rank)
  | A n => CoxeterMatrix.A n
  | B n => CoxeterMatrix.B n
  | D n => matD n
  | E6 => CoxeterMatrix.E₆
  | E7 => CoxeterMatrix.E₇
  | E8 => CoxeterMatrix.E₈
  | F4 => CoxeterMatrix.F₄
  | H3 => CoxeterMatrix.H₃
  | H4 => CoxeterMatrix.H₄
  | I2 m => CoxeterMatrix.I (m - 2)

/-- The ranges of the parameters: `A_n` with `n ≥ 1`, `B_n` with `n ≥ 2`, `D_n` with `n ≥ 4`,
`I₂(m)` with `m ≥ 3`. -/
def Valid : CType → Prop
  | A n => 1 ≤ n | B n => 2 ≤ n | D n => 4 ≤ n | I2 m => 3 ≤ m | _ => True

/-- The classical series `A`, `B`, `D`. -/
def Classical : CType → Prop
  | A _ => True | B _ => True | D _ => True | _ => False

/-- The Coxeter number `h(M)`. -/
def coxeterNumber : CType → ℕ
  | A n => n + 1 | B n => 2 * n | D n => 2 * n - 2 | E6 => 12 | E7 => 18 | E8 => 30 | F4 => 12
  | H3 => 10 | H4 => 30 | I2 m => m

end CType

/-- Homomorphisms of Hecke monoids `Hom_Hec(T', T)`. -/
abbrev Hom (T' T : CType) : Type := Hecke T'.mat →* Hecke T.mat

/-- `f` is given by the assignments `s_i ↦ w₀^{J i}`, where the index `i` and the elements of `J i`
are the labels `1, 2, …` (so the vertex `i : Fin n` has the label `i + 1`). -/
def Assign {T' T : CType} (f : Hom T' T) (J : ℕ → Set ℕ) : Prop :=
  ∀ i : Fin T'.rank, IsLongest T.mat {a | (a : ℕ) + 1 ∈ J ((i : ℕ) + 1)} (f (s T'.mat i))

/-! ## The homomorphisms `ψ`, `θ`, `η` -/

/-- `a_i(λ) = λ_r + ∑_{1 ≤ j ≤ i-1} λ_j` for `i ≥ 1`, and `a_0(λ) = 0`. -/
def aSum (l : ℕ → ℕ) (r i : ℕ) : ℕ := if i = 0 then 0 else l r + ∑ j ∈ Finset.Icc 1 (i - 1), l j

/-- `J_i(λ) = [a_{i-1}(λ) + 1, a_{i+1}(λ) - 1]` for `λ = (λ_1, …, λ_r)`. -/
def Jset (l : ℕ → ℕ) (r i : ℕ) : Set ℕ := Set.Icc (aSum l r (i - 1) + 1) (aSum l r (i + 1) - 1)

/-- `λ ∈ A_r(m)` (for `r ≥ 3`): `λ_1 = ⋯ = λ_{r-2} ≥ λ_{r-1} ≥ λ_r > 0` with sum `m`. -/
def PartA (r m : ℕ) (l : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 r, 0 < l i) ∧ (∀ i ∈ Finset.Icc 1 (r - 2), l i = l 1) ∧
    l (r - 1) ≤ l 1 ∧ l r ≤ l (r - 1) ∧ ∑ j ∈ Finset.Icc 1 r, l j = m

/-- `μ ∈ B_r(m)` (for `r ≥ 3`): `μ_1 ≥ μ_2 = ⋯ = μ_{r-1} ≥ μ_r > 0` with sum `m`. -/
def PartB (r m : ℕ) (l : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 r, 0 < l i) ∧ l 2 ≤ l 1 ∧ (∀ i ∈ Finset.Icc 2 (r - 1), l i = l 2) ∧
    l r ≤ l (r - 1) ∧ ∑ j ∈ Finset.Icc 1 r, l j = m

/-- `λ ∈ D'_r(m)` (for `r ≥ 3`): `λ ∈ A_r(m)`, `λ_1 = ⋯ = λ_{r-1}` is even, and `λ_r > 1`. -/
def PartD' (r m : ℕ) (l : ℕ → ℕ) : Prop :=
  PartA r m l ∧ l (r - 1) = l 1 ∧ Even (l 1) ∧ 1 < l r

/-- The homomorphisms listed in Conjecture 5.25(b): the `ψ_λ`, `θ_μ`, `η_ν` of part (a), the
homogeneous homomorphisms of Theorem 3.46, and those of Propositions 5.8 and 5.18. (For even `n` and
`k = 2` the homomorphism of Proposition 5.18 is not injective; it is kept, which only enlarges the
class.) -/
inductive Listed : ∀ {T' T : CType}, Hom T' T → Prop
  /-- `ψ_λ ∈ Hom(A_r, A_n)`, `λ ∈ A_{r+1}(n+1)`, `n > r ≥ 3`. -/
  | psi (r n : ℕ) (l : ℕ → ℕ) (hr : 3 ≤ r) (hn : r < n) (hl : PartA (r + 1) (n + 1) l)
      (f : Hom (.A r) (.A n)) (hf : Assign f (Jset l (r + 1))) : Listed f
  /-- `θ_μ ∈ Hom(B_r, B_m)`, `μ ∈ B_r(m)`, `m > r ≥ 3`; here `μ' = (μ_2, μ_2, μ_3, …, μ_r)`. -/
  | theta (r m : ℕ) (μ : ℕ → ℕ) (hr : 3 ≤ r) (hm : r < m) (hμ : PartB r m μ)
      (f : Hom (.B r) (.B m))
      (hf : Assign f fun i ↦ if i = r then Set.Icc (m - μ 1 + 1) m
        else Jset (fun j ↦ if j = 1 then μ 2 else μ j) r i) : Listed f
  /-- `η_ν ∈ Hom(B_r, D_{n+1})`, `ν ∈ D'_r(n+1)`, `n > r ≥ 3`. -/
  | eta (r n : ℕ) (ν : ℕ → ℕ) (hr : 3 ≤ r) (hn : r < n) (hν : PartD' r (n + 1) ν)
      (f : Hom (.B r) (.D (n + 1)))
      (hf : Assign f fun i ↦ if i = r then
          (if ν 1 = 2 then {n + 1} else Set.Icc (n + 2 - ν 1) (n + 1))
        else Jset ν r i) : Listed f
  /-- Theorem 3.46(a), (3.12): `B_n → A_{2n-1}`. -/
  | unfoldAodd (n : ℕ) (hn : 2 ≤ n) (f : Hom (.B n) (.A (2 * n - 1)))
      (hf : Assign f fun i ↦ {i, 2 * n - i}) : Listed f
  /-- Theorem 3.46(a), (3.13): `B_n → A_{2n}`. -/
  | unfoldAeven (n : ℕ) (hn : 2 ≤ n) (f : Hom (.B n) (.A (2 * n)))
      (hf : Assign f fun i ↦ {i, 2 * n + 1 - i}) : Listed f
  /-- Theorem 3.46(a), (3.14): `B_n → D_{n+1}` (for `n = 2` the codomain `D₃` is `A₃`). -/
  | unfoldD (n : ℕ) (hn : 2 ≤ n) (f : Hom (.B n) (.D (n + 1)))
      (hf : Assign f fun i ↦ if i = n then {n, n + 1} else {i}) : Listed f
  /-- Theorem 3.46(b): `F₄ → E₆` (the labels of `E₆` are Bourbaki's). -/
  | F4E6 (f : Hom .F4 .E6)
      (hf : Assign f fun i ↦ if i = 1 then {1, 6} else if i = 2 then {3, 5}
        else if i = 3 then {4} else {2}) : Listed f
  /-- Theorem 3.46(c): `I₂(2m+1) → A_{2m}`, `m > 0`. -/
  | I2odd (m : ℕ) (hm : 0 < m) (f : Hom (.I2 (2 * m + 1)) (.A (2 * m)))
      (hf : Assign f fun i ↦ {j | j ∈ Set.Icc 1 (2 * m + 1 - i) ∧ Even (2 * m + 1 - i - j)}) :
      Listed f
  /-- Theorem 3.46(d): `I₂(2m) → M`, `m > 1`, where `h(M) = 2m`, for a partition of the index set
  into two non-empty totally disconnected subsets. -/
  | I2even (m : ℕ) (hm : 1 < m) (T : CType) (hT : T.Valid) (hh : T.coxeterNumber = 2 * m)
      (K : Fin 2 → Set (Fin T.rank)) (hne : ∀ i, (K i).Nonempty) (hdisj : Disjoint (K 0) (K 1))
      (hun : K 0 ∪ K 1 = Set.univ) (htd : ∀ i, ∀ a ∈ K i, ∀ b ∈ K i, T.mat a b ≤ 2)
      (f : Hom (.I2 (2 * m)) T)
      (hf : ∀ i : Fin 2, IsLongest T.mat (K i) (f (s (CType.I2 (2 * m)).mat i))) : Listed f
  /-- Theorem 3.46(e): `I₂(8) → F₄`. -/
  | I2F4 (f : Hom (.I2 8) .F4) (hf : Assign f fun i ↦ if i = 1 then {1, 4} else {2, 3}) : Listed f
  /-- Theorem 3.46(f): `H₃ → D₆`. -/
  | H3D6 (f : Hom .H3 (.D 6))
      (hf : Assign f fun i ↦ if i = 1 then {1, 5} else if i = 2 then {2, 4} else {3, 6}) : Listed f
  /-- Theorem 3.46(g): `H₄ → E₈` (the labels of `E₈` are Bourbaki's). -/
  | H4E8 (f : Hom .H4 .E8)
      (hf : Assign f fun i ↦ if i = 1 then {8, 1} else if i = 2 then {7, 3}
        else if i = 3 then {6, 4} else {5, 2}) : Listed f
  /-- Proposition 5.8: `B₂ → B_n`, `s₁ ↦ w₀^[1,k]`, `s₂ ↦ w₀^[l,n]`, with
  `2 ≤ l ≤ ⌈(n+1)/2⌉` and `2l - 3 ≤ k ≤ n - 1`. -/
  | prop58 (n k l : ℕ) (hn : 2 ≤ n) (hl : 2 ≤ l) (hl' : l ≤ (n + 2) / 2) (hk : 2 * l - 3 ≤ k)
      (hk' : k ≤ n - 1) (f : Hom (.B 2) (.B n))
      (hf : Assign f fun i ↦ if i = 1 then Set.Icc 1 k else Set.Icc l n) : Listed f
  /-- Proposition 5.18: `B₂ → D_{n+1}`, `n ≥ 4`, `s₁ ↦ w₀^[1,n]`, `s₂ ↦ w₀^[k,n+1]`, with
  `2 ≤ k ≤ ⌈(n+2)/4⌉ + ⌊(n+2)/4⌋`. -/
  | prop518 (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (hk' : k ≤ (n + 5) / 4 + (n + 2) / 4)
      (f : Hom (.B 2) (.D (n + 1)))
      (hf : Assign f fun i ↦ if i = 1 then Set.Icc 1 n else Set.Icc k (n + 1)) : Listed f

/-- The homomorphisms obtained from the listed ones up to isomorphisms, compositions and
decorations. The intermediate monoid of a composition may be of any irreducible finite type. -/
inductive Generated : ∀ {T' T : CType}, Hom T' T → Prop
  | listed {T' T : CType} (f : Hom T' T) (h : Listed f) : Generated f
  | iso {T' T : CType} (f : Hom T' T) (h : Function.Bijective f) : Generated f
  | comp {T' X T : CType} (hX : X.Valid) (g : Hom X T) (f : Hom T' X) (hg : Generated g)
      (hf : Generated f) : Generated (g.comp f)
  | decoration {T' T : CType} (f g : Hom T' T) (hf : Generated f) (h : IsDecoration f g) :
      Generated g

/-- **Conjecture 5.25(b)** of Berenstein, Greenstein and Li, "Hecke monoids, their homomorphisms and
parabolicity" (arXiv:2605.09761v3). The homomorphisms `ψ_λ`, `θ_μ`, `η_ν`, together with the
homogeneous homomorphisms of Theorem 3.46 and those of Propositions 5.8 and 5.18, exhaust, up to
isomorphisms, compositions and decorations as in Lemma 3.23, all injective fully supported
homomorphisms in `Hom_Hec(M', M)` where both `M'` and `M` belong to classical series. -/
def Statement : Prop :=
  ∀ (T' T : CType), T'.Classical → T'.Valid → T.Classical → T.Valid →
    ∀ f : Hom T' T, Function.Injective f → FullySupported f → Generated f

/-! ## A larger class

To show that the failure is not caused by a small omission in the list, the counterexample is
excluded from a larger class. -/

/-- The class `Generated`, enlarged by the homomorphisms `A₂ → A_n` of Proposition 5.3 (which the
printed list omits), by the connected homomorphisms `B₂ → D₄` of Lemma 5.17, and by removal of
decorations. -/
inductive GeneratedPlus : ∀ {T' T : CType}, Hom T' T → Prop
  | listed {T' T : CType} (f : Hom T' T) (h : Listed f) : GeneratedPlus f
  /-- Proposition 5.3: `ψ_λ ∈ Hom(A₂, A_n)`, `λ ∈ A₃(n+1)`, `n ≥ 2`. -/
  | prop53 (n : ℕ) (l : ℕ → ℕ) (hn : 2 ≤ n) (hl : PartA 3 (n + 1) l) (f : Hom (.A 2) (.A n))
      (hf : Assign f (Jset l 3)) : GeneratedPlus f
  /-- Lemma 5.17 (any homomorphism `B₂ → D₄` is allowed). -/
  | lemma517 (f : Hom (.B 2) (.D 4)) : GeneratedPlus f
  | iso {T' T : CType} (f : Hom T' T) (h : Function.Bijective f) : GeneratedPlus f
  | comp {T' X T : CType} (hX : X.Valid) (g : Hom X T) (f : Hom T' X) (hg : GeneratedPlus g)
      (hf : GeneratedPlus f) : GeneratedPlus (g.comp f)
  | decoration {T' T : CType} (f g : Hom T' T) (hf : GeneratedPlus f) (h : IsDecoration f g) :
      GeneratedPlus g
  | undecoration {T' T : CType} (f g : Hom T' T) (hg : GeneratedPlus g) (h : IsDecoration f g) :
      GeneratedPlus f

theorem Generated.plus {T' T : CType} {f : Hom T' T} (h : Generated f) : GeneratedPlus f := by
  induction h with
  | listed f h => exact .listed f h
  | iso f h => exact .iso f h
  | comp hX g f _ _ ihg ihf => exact .comp hX g f ihg ihf
  | decoration f g _ h ih => exact .decoration f g ih h

/-! ## Basic facts on Hecke monoids -/

section basics

variable {B : Type} {M : CoxeterMatrix B}

theorem map_alt {N P : Type*} [Monoid N] [Monoid P] (f : N →* P) (n : ℕ) (x y : N) :
    f (alt n x y) = alt n (f x) (f y) := by
  induction n generalizing x y with
  | zero => simp [alt]
  | succ n ih => simp [alt, ih]

theorem s_idem (i : B) : s M i * s M i = s M i :=
  Quotient.sound (ConGen.Rel.of _ _ (HeckeRel.idem i))

theorem s_braid (i j : B) (h : M i j ≠ 0) :
    alt (M i j) (s M i) (s M j) = alt (M i j) (s M j) (s M i) := by
  have : PresentedMonoid.mk (HeckeRel M) (alt (M i j) (of i) (of j)) =
      PresentedMonoid.mk (HeckeRel M) (alt (M i j) (of j) (of i)) :=
    Quotient.sound (ConGen.Rel.of _ _ (HeckeRel.braid i j h))
  rwa [map_alt, map_alt] at this

/-- Construct a homomorphism from the images of the generators. -/
theorem exists_hom {N : Type*} [Monoid N] (g : B → N) (h1 : ∀ i, g i * g i = g i)
    (h2 : ∀ i j, M i j ≠ 0 → alt (M i j) (g i) (g j) = alt (M i j) (g j) (g i)) :
    ∃ f : Hecke M →* N, ∀ i, f (s M i) = g i := by
  refine ⟨PresentedMonoid.lift g ?_, fun i ↦ PresentedMonoid.lift_of _ _⟩
  intro a b hab
  cases hab with
  | idem i => simpa using h1 i
  | braid i j h => simpa [map_alt] using h2 i j h

theorem exists_word (x : Hecke M) : ∃ w : List B, (w.map (s M)).prod = x := by
  induction x using PresentedMonoid.inductionOn with
  | h a =>
    refine ⟨a.toList, ?_⟩
    induction a using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul b a ih =>
      rw [FreeMonoid.toList_of_mul, List.map_cons, List.prod_cons, ih, map_mul]
      rfl

theorem ind {P : Hecke M → Prop} (h1 : P 1) (hs : ∀ i x, P x → P (s M i * x)) (x : Hecke M) :
    P x := by
  obtain ⟨w, rfl⟩ := exists_word x
  induction w with
  | nil => simpa using h1
  | cons i w ih => simpa using hs i _ ih

theorem hom_ext {N : Type*} [Monoid N] {f g : Hecke M →* N} (h : ∀ i, f (s M i) = g (s M i)) :
    f = g := by
  refine MonoidHom.ext fun x ↦ ?_
  induction x using ind with
  | h1 => simp
  | hs i x ih => rw [map_mul, map_mul, h, ih]

theorem alt_chi (P Q : Prop) [Decidable P] [Decidable Q] (n : ℕ) :
    alt (n + 2) (if P then 0 else 1 : ℕ) (if Q then 0 else 1) = if P ∨ Q then 0 else 1 := by
  induction n generalizing P Q with
  | zero => by_cases P <;> by_cases Q <;> simp [alt, *]
  | succ n ih => rw [alt, ih]; by_cases P <;> by_cases Q <;> simp [*]

open Classical in
theorem exists_chi (M : CoxeterMatrix B) (b : B) :
    ∃ f : Hecke M →* ℕ, ∀ i, f (s M i) = if i = b then 0 else 1 := by
  refine exists_hom _ (fun i ↦ by split_ifs <;> rfl) fun i j h ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · have := M.off_diagonal i j hij
    obtain ⟨n, hn⟩ : ∃ n, M i j = n + 2 := ⟨M i j - 2, by omega⟩
    rw [hn, alt_chi, alt_chi]
    simp only [or_comm]

theorem mem_supp_word (w : List B) (b : B) : b ∈ supp (w.map (s M)).prod ↔ b ∈ w := by
  classical
  obtain ⟨f, hf⟩ := exists_chi M b
  have key : ∀ v : List B, f (v.map (s M)).prod = 0 ↔ b ∈ v := by
    intro v
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hf, mul_eq_zero, ih, List.mem_cons]
      rcases eq_or_ne i b with h | h
      · simp [h]
      · simp [h, h.symm]
  constructor
  · rintro ⟨v, hv, hb⟩
    rw [← key, ← hv, key]
    exact hb
  · exact fun h ↦ ⟨w, rfl, h⟩

theorem supp_one : supp (1 : Hecke M) = ∅ := by
  ext b; simpa using mem_supp_word (M := M) [] b

theorem supp_s (i : B) : supp (s M i) = {i} := by
  ext b; simpa using mem_supp_word (M := M) [i] b

theorem supp_mul (x y : Hecke M) : supp (x * y) = supp x ∪ supp y := by
  obtain ⟨v, rfl⟩ := exists_word x
  obtain ⟨w, rfl⟩ := exists_word y
  ext b
  rw [← List.prod_append, ← List.map_append, Set.mem_union, mem_supp_word, mem_supp_word,
    mem_supp_word, List.mem_append]

theorem s_ne_one (i : B) : s M i ≠ 1 := fun h ↦ by
  have := supp_s (M := M) i
  rw [h, supp_one] at this
  exact (Set.singleton_ne_empty i this.symm)

theorem s_inj {i j : B} (h : s M i = s M j) : i = j := by
  have := supp_s (M := M) i
  rw [h, supp_s] at this
  exact (Set.singleton_eq_singleton_iff.1 this).symm

theorem of_supp_subset (i : B) (x : Hecke M) : supp x ⊆ {i} → x = 1 ∨ x = s M i := by
  induction x using ind with
  | h1 => simp
  | hs j x ih =>
    intro h
    rw [supp_mul, supp_s, Set.union_subset_iff] at h
    have hj : j = i := by simpa using h.1
    subst hj
    rcases ih h.2 with rfl | rfl
    · simp
    · right; exact s_idem j

theorem eq_s_of_supp {i : B} {x : Hecke M} (h : supp x = {i}) : x = s M i := by
  rcases of_supp_subset i x h.le with rfl | h'
  · rw [supp_one] at h; exact absurd h.symm (Set.singleton_ne_empty i)
  · exact h'

theorem supp_map {B' : Type} {M' : CoxeterMatrix B'} (f : Hecke M' →* Hecke M) (x : Hecke M')
    (b : B) : b ∈ supp (f x) ↔ ∃ a ∈ supp x, b ∈ bra f a := by
  induction x using ind with
  | h1 => simp [supp_one]
  | hs i x ih =>
    rw [map_mul, supp_mul, supp_mul, Set.mem_union, ih, supp_s]
    simp [bra, or_and_right, exists_or]

theorem absorb_left {x : Hecke M} {J : Set B} (h : ∀ j ∈ J, s M j * x = x) (y : Hecke M) :
    supp y ⊆ J → y * x = x := by
  induction y using ind with
  | h1 => simp
  | hs j y ih =>
    intro hy
    rw [supp_mul, supp_s, Set.union_subset_iff] at hy
    rw [mul_assoc, ih hy.2, h j (hy.1 rfl)]

theorem absorb_right {x : Hecke M} {J : Set B} (h : ∀ j ∈ J, x * s M j = x) (y : Hecke M) :
    supp y ⊆ J → x * y = x := by
  induction y using ind with
  | h1 => simp
  | hs j y ih =>
    intro hy
    rw [supp_mul, supp_s, Set.union_subset_iff] at hy
    rw [← mul_assoc, h j (hy.1 rfl), ih hy.2]

theorem IsLongest.unique {J : Set B} {x y : Hecke M} (hx : IsLongest M J x)
    (hy : IsLongest M J y) : x = y := by
  rw [← absorb_right (fun j hj ↦ (hx.2 j hj).2) y hy.1.le,
    absorb_left (fun j hj ↦ (hy.2 j hj).1) x hx.1.le]

/-- An element that is not a product of two others. -/
def Atom {N : Type*} [Monoid N] (x : N) : Prop :=
  x ≠ 1 ∧ ∀ a b, x = a * b → a = 1 ∨ a = x

theorem atom_s (i : B) : Atom (s M i) := by
  refine ⟨s_ne_one i, fun a b h ↦ of_supp_subset i a ?_⟩
  have := supp_s (M := M) i
  rw [h, supp_mul] at this
  exact this ▸ Set.subset_union_left

theorem Atom.eq_s {x : Hecke M} (h : Atom x) : ∃ i, x = s M i := by
  obtain ⟨w, rfl⟩ := exists_word x
  cases w with
  | nil => exact absurd rfl h.1
  | cons i w =>
    refine ⟨i, ?_⟩
    rcases h.2 (s M i) (w.map (s M)).prod (by simp) with h' | h'
    · exact absurd h' (s_ne_one i)
    · exact h'.symm

theorem iso_perm {B' : Type} {M' : CoxeterMatrix B'} (f : Hecke M' →* Hecke M)
    (hf : Function.Bijective f) :
    ∃ π : B' → B, Function.Bijective π ∧ ∀ i, f (s M' i) = s M (π i) := by
  have h1 : ∀ i, ∃ j, f (s M' i) = s M j := fun i ↦ by
    refine Atom.eq_s ⟨fun h ↦ s_ne_one (M := M') i (hf.1 (h.trans (map_one f).symm)), ?_⟩
    intro a b hab
    obtain ⟨a, rfl⟩ := hf.2 a
    obtain ⟨b, rfl⟩ := hf.2 b
    rw [← map_mul] at hab
    rcases (atom_s (M := M') i).2 a b (hf.1 hab) with h | h
    · left; rw [h, map_one]
    · right; rw [h]
  choose π hπ using h1
  refine ⟨π, ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩, hπ⟩
  · apply s_inj (M := M')
    apply hf.1
    rw [hπ, hπ, hij]
  · obtain ⟨x, hx⟩ := hf.2 (s M j)
    have : Atom x := by
      refine ⟨fun h ↦ s_ne_one (M := M) j (by rw [← hx, h, map_one]), fun a b hab ↦ ?_⟩
      rcases (atom_s (M := M) j).2 (f a) (f b) (by rw [← hx, hab, map_mul]) with h | h
      · left; exact hf.1 (h.trans (map_one f).symm)
      · right; exact hf.1 (h.trans hx.symm)
    obtain ⟨i, rfl⟩ := this.eq_s
    exact ⟨i, s_inj (M := M) (by rw [← hπ, hx])⟩

/-- A homomorphism that permutes generators compatibly with the matrices is bijective. -/
theorem bij_of_perm {B' : Type} {M' : CoxeterMatrix B'} (f : Hecke M' →* Hecke M) (π : B' ≃ B)
    (h : ∀ i, f (s M' i) = s M (π i)) (hM : ∀ i j, M' i j = M (π i) (π j)) :
    Function.Bijective f := by
  obtain ⟨g, hg⟩ := exists_hom (M := M) (fun i ↦ s M' (π.symm i)) (fun i ↦ s_idem _) (by
    intro i j hij
    have e : M i j = M' (π.symm i) (π.symm j) := by rw [hM]; simp
    rw [e] at hij ⊢
    exact s_braid _ _ hij)
  have h1 : g.comp f = MonoidHom.id _ := hom_ext fun i ↦ by simp [h, hg]
  have h2 : f.comp g = MonoidHom.id _ := hom_ext fun i ↦ by simp [h, hg]
  exact Function.bijective_iff_has_inverse.2
    ⟨g, fun x ↦ DFunLike.congr_fun h1 x, fun x ↦ DFunLike.congr_fun h2 x⟩

/-! ### Dihedral quotients -/

/-- `dn N p` lowers a number (cut off at `N`) of parity `p` by one. -/
def dn (N p : ℕ) : Function.End ℕ := fun x ↦ if min x N % 2 = p then min x N - 1 else min x N

theorem alt_one_right {N : Type*} [Monoid N] (x : N) (hx : x * x = x) (n : ℕ) :
    alt (n + 1) x 1 = x ∧ alt (n + 2) 1 x = x := by
  have h : ∀ n, alt (n + 1) x 1 = x ∧ (alt (n + 1) 1 x = x ∨ alt (n + 1) 1 x = 1) := by
    intro n
    induction n with
    | zero => simp [alt]
    | succ n ih =>
      refine ⟨?_, Or.inl ?_⟩
      · rw [alt]; rcases ih.2 with h | h <;> rw [h]
        · exact hx
        · exact mul_one x
      · rw [alt, ih.1, one_mul]
  exact ⟨(h n).1, by rw [alt, (h n).1, one_mul]⟩

theorem alt_one_one {N : Type*} [Monoid N] (n : ℕ) : alt n (1 : N) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alt, ih, one_mul]

theorem dn_idem (N p : ℕ) : dn N p * dn N p = dn N p := by
  funext x
  change dn N p (dn N p x) = dn N p x
  unfold dn
  split_ifs <;> omega

theorem alt_dn (N n : ℕ) : ∀ p < 2, ∀ x, (alt (n + 1) (dn N p) (dn N (1 - p)) x = 0 ∨
    (alt (n + 1) (dn N p) (dn N (1 - p)) x + n ≤ N ∧
      alt (n + 1) (dn N p) (dn N (1 - p)) x % 2 ≠ p)) := by
  induction n with
  | zero =>
    intro p hp x
    change dn N p x = 0 ∨ (dn N p x + 0 ≤ N ∧ dn N p x % 2 ≠ p)
    unfold dn
    split_ifs <;> omega
  | succ n ih =>
    intro p hp x
    have h := ih (1 - p) (by omega) x
    rw [show 1 - (1 - p) = p by omega] at h
    have e : alt (n + 1 + 1) (dn N p) (dn N (1 - p)) x =
      dn N p (alt (n + 1) (dn N (1 - p)) (dn N p) x) := rfl
    rw [e]
    generalize alt (n + 1) (dn N (1 - p)) (dn N p) x = y at h
    unfold dn
    split_ifs <;> omega

theorem exists_dihedral (N : ℕ) (i j : B) (hij : i ≠ j) (h : N + 1 ≤ M i j) :
    ∃ f : Hecke M →* Function.End ℕ, f (s M i) = dn N 0 ∧ f (s M j) = dn N 1 := by
  classical
  have big : ∀ m, N + 1 ≤ m → alt m (dn N 0) (dn N 1) = alt m (dn N 1) (dn N 0) := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    funext x
    have h0 := alt_dn N n 0 (by omega) x
    have h1 := alt_dn N n 1 (by omega) x
    simp only [Nat.sub_zero, Nat.sub_self] at h0 h1
    omega
  obtain ⟨f, hf⟩ := exists_hom (M := M)
    (fun k ↦ if k = i then dn N 0 else if k = j then dn N 1 else 1)
    (fun k ↦ by split_ifs <;> first | exact dn_idem _ _ | exact one_mul _) (by
      intro a b hab
      by_cases e : a = b
      · subst e; rfl
      have h1 := M.off_diagonal a b e
      obtain ⟨n, hn⟩ : ∃ n, M a b = n + 2 := ⟨M a b - 2, by omega⟩
      have hb1 : a = i → b = j → N + 1 ≤ n + 2 := by
        rintro rfl rfl; rwa [← hn]
      have hb2 : a = j → b = i → N + 1 ≤ n + 2 := by
        rintro rfl rfl; rwa [← hn, M.symmetric]
      rw [hn]
      have r0 := alt_one_right _ (dn_idem N 0)
      have r1 := alt_one_right _ (dn_idem N 1)
      have hji : j ≠ i := hij.symm
      by_cases ai : a = i
      · have aj : a ≠ j := fun h ↦ hij (ai.symm.trans h)
        have bi : b ≠ i := fun h ↦ e (ai.trans h.symm)
        by_cases bj : b = j
        · simp only [ai, bj, hji, ↓reduceIte]
          exact big _ (hb1 ai bj)
        · simp only [ai, bi, bj, ↓reduceIte]
          rw [(r0 (n + 1)).1, (r0 n).2]
      · by_cases aj : a = j
        · by_cases bi : b = i
          · simp only [aj, bi, hji, ↓reduceIte]
            exact (big _ (hb2 aj bi)).symm
          · have bj : b ≠ j := fun h ↦ e (aj.trans h.symm)
            simp only [aj, bi, bj, hji, ↓reduceIte]
            rw [(r1 (n + 1)).1, (r1 n).2]
        · by_cases bi : b = i
          · simp only [ai, aj, bi, ↓reduceIte]
            rw [(r0 (n + 1)).1, (r0 n).2]
          · by_cases bj : b = j
            · simp only [ai, aj, bj, hji, ↓reduceIte]
              rw [(r1 (n + 1)).1, (r1 n).2]
            · simp only [ai, aj, bi, bj, ↓reduceIte])
  exact ⟨f, by simp [hf], by simp [hf, hij.symm]⟩

theorem ne_of_ge {i j : B} {n : ℕ} (hn : 2 ≤ n) (h : n ≤ M i j) : i ≠ j := by
  rintro rfl
  rw [M.diagonal] at h
  omega

theorem noncomm {i j : B} (h : 3 ≤ M i j) : s M i * s M j ≠ s M j * s M i := by
  obtain ⟨f, hi, hj⟩ := exists_dihedral 2 i j (ne_of_ge (by omega) h) h
  intro e
  have := congrArg f e
  rw [map_mul, map_mul, hi, hj] at this
  exact absurd (congrFun this 2) (by decide)

theorem no_braid3 {i j : B} (h : 4 ≤ M i j) : alt 3 (s M i) (s M j) ≠ alt 3 (s M j) (s M i) := by
  obtain ⟨f, hi, hj⟩ := exists_dihedral 3 i j (ne_of_ge (by omega) h) h
  intro e
  have := congrArg f e
  rw [map_alt, map_alt, hi, hj] at this
  exact absurd (congrFun this 3) (by decide)

theorem no_braid4 {i j : B} (h : 5 ≤ M i j) : alt 4 (s M i) (s M j) ≠ alt 4 (s M j) (s M i) := by
  obtain ⟨f, hi, hj⟩ := exists_dihedral 4 i j (ne_of_ge (by omega) h) h
  intro e
  have := congrArg f e
  rw [map_alt, map_alt, hi, hj] at this
  exact absurd (congrFun this 4) (by decide)

theorem comm_of_le {i j : B} (h0 : M i j ≠ 0) (h : M i j ≤ 2) :
    s M i * s M j = s M j * s M i := by
  by_cases e : i = j
  · subst e; rfl
  have h1 := M.off_diagonal i j e
  have h2 : M i j = 2 := by omega
  have := s_braid i j h0
  rw [h2] at this
  simpa [alt] using this

theorem braid3_of_le {i j : B} (h0 : M i j ≠ 0) (h : M i j ≤ 3) :
    alt 3 (s M i) (s M j) = alt 3 (s M j) (s M i) := by
  by_cases h3 : M i j = 3
  · have := s_braid i j h0
    rwa [h3] at this
  · have c := comm_of_le h0 (by omega)
    simp only [alt, mul_one]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, s_idem, mul_assoc, c, ← mul_assoc, s_idem]

end basics

/-! ## Facts on the types -/

/-- The entries of a Coxeter matrix as a function. -/
def ent {n : ℕ} (M : CoxeterMatrix (Fin n)) (a b : Fin n) : ℕ := M a b

theorem A_apply (n : ℕ) (i j : Fin n) : (CType.A n).mat i j =
    if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 := rfl

theorem rank2 {T : CType} (hT : T.Valid) (h : T.rank = 2) :
    T = .A 2 ∨ T = .B 2 ∨ ∃ m, 3 ≤ m ∧ T = .I2 m := by
  cases T <;> simp_all [CType.rank, CType.Valid]

theorem rank2_ge {T : CType} (hT : T.Valid) (h : T.rank = 2) (i j : Fin T.rank) (hij : i ≠ j) :
    3 ≤ T.mat i j := by
  rcases rank2 hT h with rfl | rfl | ⟨m, hm, rfl⟩
  · exact (by decide : ∀ i j : Fin 2, i ≠ j → 3 ≤ ent (CType.A 2).mat i j) i j hij
  · exact (by decide : ∀ i j : Fin 2, i ≠ j → 3 ≤ ent (CType.B 2).mat i j) i j hij
  · change 3 ≤ if i = j then 1 else (m - 2) + 2
    rw [ite_eq_right hij]; omega

/-- A monoid of rank 4 isomorphic to the one of type `A₄` is of type `A₄`. -/
theorem iso_A4 {X : CType} (hX : X.Valid) (h4 : X.rank = 4) (g : Hom X (.A 4))
    (hg : Function.Bijective g) : X = .A 4 := by
  obtain ⟨π, hπ, hs⟩ := iso_perm g hg
  have h3 : ∀ i j, ¬ 4 ≤ X.mat i j := by
    intro i j hij
    apply no_braid3 hij
    apply hg.1
    rw [map_alt, map_alt, hs, hs]
    have hb : ∀ a b : Fin 4, ent (CType.A 4).mat a b ≠ 0 ∧ ent (CType.A 4).mat a b ≤ 3 := by decide
    exact braid3_of_le (hb _ _).1 (hb _ _).2
  cases X with
  | A n => obtain rfl : n = 4 := h4; rfl
  | B n => obtain rfl : n = 4 := h4; exact absurd (by decide) (h3 (2 : Fin 4) (3 : Fin 4))
  | D n =>
    obtain rfl : n = 4 := h4
    exfalso
    have key : ∀ i j : Fin 4, 3 ≤ (CType.D 4).mat i j → (CType.A 4).mat (π i) (π j) = 3 := by
      intro i j hij
      by_contra hc
      apply noncomm hij
      apply hg.1
      rw [map_mul, map_mul, hs, hs]
      have hb : ∀ a b : Fin 4, ent (CType.A 4).mat a b ≠ 3 →
          ent (CType.A 4).mat a b ≠ 0 ∧ ent (CType.A 4).mat a b ≤ 2 := by decide
      exact comm_of_le (hb _ _ hc).1 (hb _ _ hc).2
    have a := key (1 : Fin 4) (0 : Fin 4) (by decide)
    have b := key (1 : Fin 4) (2 : Fin 4) (by decide)
    have c := key (1 : Fin 4) (3 : Fin 4) (by decide)
    have i1 := hπ.1.ne (show (0 : Fin 4) ≠ (2 : Fin 4) by decide)
    have i2 := hπ.1.ne (show (0 : Fin 4) ≠ (3 : Fin 4) by decide)
    have i3 := hπ.1.ne (show (2 : Fin 4) ≠ (3 : Fin 4) by decide)
    have fin : ∀ x y z w : Fin 4, ent (CType.A 4).mat x y = 3 → ent (CType.A 4).mat x z = 3 →
        ent (CType.A 4).mat x w = 3 → y ≠ z → y ≠ w → z ≠ w → False := by decide
    exact fin _ _ _ _ a b c i1 i2 i3
  | F4 => exact absurd (by decide) (h3 (1 : Fin 4) (2 : Fin 4))
  | H4 => exact absurd (by decide) (h3 (2 : Fin 4) (3 : Fin 4))
  | E6 => exact absurd h4 (by decide)
  | E7 => exact absurd h4 (by decide)
  | E8 => exact absurd h4 (by decide)
  | H3 => exact absurd h4 (by decide)
  | I2 m => exact absurd h4 (by simp [CType.rank])

/-- The two names of type `B₂`. -/
def IsB2 (T : CType) : Prop := T = .B 2 ∨ T = .I2 4

theorem IsB2.rank {T : CType} (h : IsB2 T) : T.rank = 2 := by
  rcases h with rfl | rfl <;> rfl

theorem IsB2.mat {T : CType} (h : IsB2 T) (i j : Fin T.rank) (hij : i ≠ j) : T.mat i j = 4 := by
  rcases h with rfl | rfl
  · exact (by decide : ∀ i j : Fin 2, i ≠ j → ent (CType.B 2).mat i j = 4) i j hij
  · exact (by decide : ∀ i j : Fin 2, i ≠ j → ent (CType.I2 4).mat i j = 4) i j hij

theorem iso_B2 {T X : CType} (hT : IsB2 T) (hX : X.Valid) (h2 : X.rank = 2) (g : Hom T X)
    (hg : Function.Bijective g) : IsB2 X := by
  obtain ⟨π, hπ, hs⟩ := iso_perm g hg
  have h01 : ∃ i j : Fin T.rank, i ≠ j := by
    rw [hT.rank]; exact ⟨0, 1, by decide⟩
  obtain ⟨i, j, hij⟩ := h01
  have hm := hT.mat i j hij
  have ge : 4 ≤ X.mat (π i) (π j) := by
    by_contra hc
    apply no_braid3 (M := T.mat) (i := i) (j := j) (by omega)
    apply hg.1
    rw [map_alt, map_alt, hs, hs]
    have := rank2_ge hX h2 _ _ (hπ.1.ne hij)
    exact braid3_of_le (by omega) (by omega)
  have le : X.mat (π i) (π j) < 5 := by
    by_contra hc
    apply no_braid4 (M := X.mat) (i := π i) (j := π j) (by omega)
    have := s_braid (M := T.mat) i j (by omega)
    rw [hm] at this
    have := congrArg g this
    rwa [map_alt, map_alt, hs, hs] at this
  have hne := hπ.1.ne hij
  generalize π i = a at *
  generalize π j = b at *
  rcases rank2 hX h2 with rfl | rfl | ⟨m, hm, rfl⟩
  · exact absurd ge ((by decide : ∀ a b : Fin 2, ¬ 4 ≤ ent (CType.A 2).mat a b) a b)
  · left; rfl
  · right
    change 4 ≤ (if a = b then 1 else (m - 2) + 2) at ge
    change (if a = b then 1 else (m - 2) + 2) < 5 at le
    rw [ite_eq_right hne] at ge le
    congr 1; omega

/-! ## The invariant -/

/-- The end vertices of the diagram `A₄`. -/
def Outer (b : ℕ) : Prop := b = 0 ∨ b = 3

/-- For a homomorphism from type `B₂` to type `A₄`: the sets `[f](1)`, `[f](2)` are `{1,4}` and
`{2,3}` in some order. -/
def Std {T' T : CType} (f : Hom T' T) : Prop :=
  (∀ i b, b ∈ bra f i ↔ ((i : ℕ) = 0 ↔ Outer b)) ∨ (∀ i b, b ∈ bra f i ↔ ((i : ℕ) = 0 ↔ ¬ Outer b))

/-- The properties of the members of the class that are used. -/
structure Inv {T' T : CType} (f : Hom T' T) : Prop where
  le : T'.rank ≤ T.rank
  bij : T'.rank = T.rank → 2 ≤ T'.rank → Function.Bijective f
  three : T = .A 4 → T'.rank ≠ 3
  std : IsB2 T' → T = .A 4 → Std f

theorem Inv.of_lt {T' T : CType} (f : Hom T' T) (h : T'.rank < T.rank) (h' : T ≠ .A 4) : Inv f :=
  ⟨h.le, fun e ↦ absurd e h.ne, fun e ↦ absurd e h', fun _ e ↦ absurd e h'⟩

theorem fin2_cases {T : CType} (h : T.rank = 2) (i j k : Fin T.rank) (hij : i ≠ j) :
    k = i ∨ k = j := by
  rw [Fin.ext_iff, Fin.ext_iff]
  have := i.2; have := j.2; have := k.2
  have : (i : ℕ) ≠ j := fun e ↦ hij (Fin.ext e)
  omega

theorem longest_single {B : Type} {M : CoxeterMatrix B} {J : Set B} {x : Hecke M} {a : B}
    (h : IsLongest M J x) (hJ : J = {a}) : x = s M a := eq_s_of_supp (h.1.trans hJ)

/-- Rank two: a homomorphism that permutes the two generators and preserves the label. -/
theorem bij_rank2 {T' T : CType} (h' : T'.rank = 2) (h : T.rank = 2) (f : Hom T' T)
    (i j : Fin T'.rank) (hij : i ≠ j) (a b : Fin T.rank) (hab : a ≠ b)
    (hi : f (s _ i) = s _ a) (hj : f (s _ j) = s _ b) (hm : T'.mat i j = T.mat a b) :
    Function.Bijective f := by
  classical
  let π : Fin T'.rank ≃ Fin T.rank :=
    { toFun := fun k ↦ if k = i then a else b
      invFun := fun k ↦ if k = a then i else j
      left_inv := fun k ↦ by
        rcases fin2_cases h' i j k hij with rfl | rfl <;> simp [hij.symm, hab.symm]
      right_inv := fun k ↦ by
        rcases fin2_cases h a b k hab with rfl | rfl <;> simp [hij.symm, hab.symm] }
  have pi : π i = a := by simp [π]
  have pj : π j = b := by simp [π, hij.symm]
  refine bij_of_perm f π (fun k ↦ ?_) fun k l ↦ ?_
  · rcases fin2_cases h' i j k hij with rfl | rfl
    · rw [pi, hi]
    · rw [pj, hj]
  · rcases fin2_cases h' i j k hij with rfl | rfl <;>
      rcases fin2_cases h' _ _ l hij with rfl | rfl
    · simp
    · rw [pi, pj, hm]
    · rw [pi, pj, CoxeterMatrix.symmetric, hm, CoxeterMatrix.symmetric]
    · simp

theorem inv_listed {T' T : CType} {f : Hom T' T} (h : Listed f) (hT : T.Valid) : Inv f := by
  cases h with
  | psi r n l hr hn hl f hf =>
    refine ⟨hn.le, fun e ↦ absurd e hn.ne, ?_, ?_⟩
    · rintro e (h3 : r = 3)
      obtain rfl : n = 4 := by injection e
      subst h3
      obtain ⟨h1, h2, h3, h4, h5⟩ := hl
      have e2 := h2 2 (by decide)
      have p := h1 4 (by decide)
      have : ∑ j ∈ Finset.Icc 1 (3 + 1), l j = l 1 + l 2 + l 3 + l 4 := by
        simp [Finset.sum_Icc_succ_top]
      rw [this] at h5
      simp only [Nat.reduceAdd, Nat.reduceSub] at h3 h4
      omega
    · rintro h2 -
      have : r = 2 := h2.rank
      omega
  | theta r m μ hr hm hμ f hf => exact Inv.of_lt f hm (by simp)
  | eta r n ν hr hn hν f hf => exact Inv.of_lt f (show r < n + 1 by omega) (by simp)
  | unfoldAodd n hn f hf =>
    have hlt : n < 2 * n - 1 := by omega
    refine Inv.of_lt f hlt fun e ↦ ?_
    have : 2 * n - 1 = 4 := by injection e
    omega
  | unfoldAeven n hn f hf =>
    have hlt : n < 2 * n := by omega
    refine ⟨hlt.le, fun e ↦ absurd e hlt.ne, ?_, ?_⟩
    · intro e
      have : 2 * n = 4 := by injection e
      change n ≠ 3
      omega
    · intro _ e
      have : 2 * n = 4 := by injection e
      obtain rfl : n = 2 := by omega
      left
      intro i b
      rw [show bra f i = _ from (hf i).1]
      have hi : (i : ℕ) < 2 := i.2
      have hb : (b : ℕ) < 4 := b.2
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Outer]
      omega
  | unfoldD n hn f hf => exact Inv.of_lt f (Nat.lt_succ_self n) (by simp)
  | F4E6 f hf => exact Inv.of_lt f (by decide) (by simp)
  | I2odd m hm f hf =>
    refine ⟨show 2 ≤ 2 * m by omega, ?_, fun _ ↦ show 2 ≠ 3 by decide, ?_⟩
    · intro e _
      have e : 2 = 2 * m := e
      obtain rfl : m = 1 := by omega
      refine bij_rank2 (T' := .I2 (2 * 1 + 1)) (T := .A (2 * 1)) rfl rfl f (0 : Fin 2) (1 : Fin 2)
        (by decide) (1 : Fin 2) (0 : Fin 2) (by decide)
        (longest_single (hf (0 : Fin 2)) ?_) (longest_single (hf (1 : Fin 2)) ?_) (by decide)
      · ext a
        have ha : (a : ℕ) < 2 := a.2
        rw [Set.mem_singleton_iff, Fin.ext_iff]
        change (((a : ℕ) + 1 ∈ Set.Icc 1 (2 * 1 + 1 - (0 + 1)) ∧
          Even (2 * 1 + 1 - (0 + 1) - ((a : ℕ) + 1))) ↔ (a : ℕ) = 1)
        rw [Set.mem_Icc, Nat.even_iff]
        omega
      · ext a
        have ha : (a : ℕ) < 2 := a.2
        rw [Set.mem_singleton_iff, Fin.ext_iff]
        change (((a : ℕ) + 1 ∈ Set.Icc 1 (2 * 1 + 1 - (1 + 1)) ∧
          Even (2 * 1 + 1 - (1 + 1) - ((a : ℕ) + 1))) ↔ (a : ℕ) = 0)
        rw [Set.mem_Icc, Nat.even_iff]
        omega
    · rintro (h | h) -
      · cases h
      · have : 2 * m + 1 = 4 := by injection h
        omega
  | I2even m hm T hT' hh K hne hdisj hun htd f hf =>
    have hr : 2 ≤ T.rank := by
      cases T <;> simp_all [CType.rank, CType.Valid, CType.coxeterNumber] <;> omega
    refine ⟨hr, ?_, fun _ ↦ show 2 ≠ 3 by decide, ?_⟩
    · intro e _
      have e : T.rank = 2 := e.symm
      obtain ⟨a, ha⟩ := hne 0
      obtain ⟨b, hb⟩ := hne 1
      have hab : a ≠ b := fun h ↦ Set.disjoint_left.1 hdisj ha (h ▸ hb)
      have hKa : K 0 = {a} := by
        ext c
        rcases fin2_cases e a b c hab with rfl | rfl
        · simpa using ha
        · simpa [hab.symm] using Set.disjoint_right.1 hdisj hb
      have hKb : K 1 = {b} := by
        ext c
        rcases fin2_cases e a b c hab with rfl | rfl
        · simpa [hab] using Set.disjoint_left.1 hdisj ha
        · simpa using hb
      refine bij_rank2 (T' := .I2 (2 * m)) (T := T) rfl e f (0 : Fin 2) (1 : Fin 2)
        (show (0 : Fin 2) ≠ 1 by decide) a b hab (longest_single (hf 0) hKa)
        (longest_single (hf 1) hKb) ?_
      have e1 : (CType.I2 (2 * m)).mat (0 : Fin 2) (1 : Fin 2) = 2 * m := by
        change 2 * m - 2 + 2 = 2 * m
        omega
      refine e1.trans ?_
      rcases rank2 hT' e with rfl | rfl | ⟨k, hk, rfl⟩
      · have : 2 + 1 = 2 * m := hh
        omega
      · rw [← hh]
        exact ((by decide : ∀ i j : Fin 2, i ≠ j → ent (CType.B 2).mat i j = 4) a b hab).symm
      · have : k = 2 * m := hh
        change 2 * m = if a = b then 1 else (k - 2) + 2
        rw [ite_eq_right hab]
        omega
    · rintro - rfl
      have : 4 + 1 = 2 * m := hh
      omega
  | I2F4 f hf => exact Inv.of_lt f (by decide) (by simp)
  | H3D6 f hf => exact Inv.of_lt f (by decide) (by simp)
  | H4E8 f hf => exact Inv.of_lt f (by decide) (by simp)
  | prop58 n k l hn hl hl' hk hk' f hf =>
    refine ⟨hn, ?_, fun e ↦ by simp at e, fun _ e ↦ by simp at e⟩
    intro e _
    obtain rfl : 2 = n := e
    obtain rfl : l = 2 := by omega
    obtain rfl : k = 1 := by omega
    refine bij_rank2 (T' := .B 2) (T := .B 2) rfl rfl f (0 : Fin 2) (1 : Fin 2)
      (by decide) (0 : Fin 2) (1 : Fin 2) (by decide)
      (longest_single (hf (0 : Fin 2)) ?_) (longest_single (hf (1 : Fin 2)) ?_) rfl
    · ext a
      have ha : (a : ℕ) < 2 := a.2
      rw [Set.mem_singleton_iff, Fin.ext_iff]
      change ((a : ℕ) + 1 ∈ Set.Icc 1 1 ↔ (a : ℕ) = 0)
      rw [Set.mem_Icc]
      omega
    · ext a
      have ha : (a : ℕ) < 2 := a.2
      rw [Set.mem_singleton_iff, Fin.ext_iff]
      change ((a : ℕ) + 1 ∈ Set.Icc 2 2 ↔ (a : ℕ) = 1)
      rw [Set.mem_Icc]
      omega
  | prop518 n k hn hk hk' f hf => exact Inv.of_lt f (show 2 < n + 1 by omega) (by simp)

theorem inv_prop53 (n : ℕ) (l : ℕ → ℕ) (hn : 2 ≤ n) (hl : PartA 3 (n + 1) l)
    (f : Hom (.A 2) (.A n)) (hf : Assign f (Jset l 3)) : Inv f := by
  refine ⟨hn, ?_, fun _ ↦ show 2 ≠ 3 by decide, ?_⟩
  · intro e _
    obtain rfl : 2 = n := e
    obtain ⟨h1, -, -, -, h5⟩ := hl
    have p1 := h1 1 (by decide)
    have p2 := h1 2 (by decide)
    have p3 := h1 3 (by decide)
    have h5' : l 1 + l 2 + l 3 = 3 := by simpa [Finset.sum_Icc_succ_top] using h5
    have q1 : l 1 = 1 := by omega
    have q2 : l 2 = 1 := by omega
    have q3 : l 3 = 1 := by omega
    refine bij_rank2 (T' := .A 2) (T := .A 2) rfl rfl f (0 : Fin 2) (1 : Fin 2)
      (by decide) (0 : Fin 2) (1 : Fin 2) (by decide)
      (longest_single (hf (0 : Fin 2)) ?_) (longest_single (hf (1 : Fin 2)) ?_) rfl
    · ext a
      have ha : (a : ℕ) < 2 := a.2
      rw [Set.mem_singleton_iff, Fin.ext_iff]
      change ((a : ℕ) + 1 ∈ Jset l 3 1 ↔ (a : ℕ) = 0)
      simp [Jset, aSum, q1, q3]
    · ext a
      have ha : (a : ℕ) < 2 := a.2
      rw [Set.mem_singleton_iff, Fin.ext_iff]
      change ((a : ℕ) + 1 ∈ Jset l 3 2 ↔ (a : ℕ) = 1)
      simp [Jset, aSum, q1, q2, q3, Finset.sum_Icc_succ_top]
  · rintro (h | h) - <;> cases h

theorem rank_eq_of_bij {T' T : CType} {f : Hom T' T} (h : Function.Bijective f) :
    T'.rank = T.rank := by
  obtain ⟨π, hπ, -⟩ := iso_perm f h
  simpa using Fintype.card_of_bijective hπ

theorem inv_iso {T' T : CType} {f : Hom T' T} (h : Function.Bijective f) : Inv f := by
  have e := rank_eq_of_bij h
  refine ⟨e.le, fun _ _ ↦ h, ?_, ?_⟩
  · rintro rfl h3
    rw [h3] at e
    exact absurd e (by decide)
  · rintro h2 rfl
    rw [h2.rank] at e
    exact absurd e (by decide)

theorem mem_bra_comp {T' X T : CType} (g : Hom X T) (f : Hom T' X) (i : Fin T'.rank)
    (b : Fin T.rank) : b ∈ bra (g.comp f) i ↔ ∃ a ∈ bra f i, b ∈ bra g a :=
  supp_map g _ b

/-- `Outer` as a Boolean function. -/
def outB (x : Fin 4) : Bool := x == 0 || x == 3

theorem outB_iff (x : Fin 4) : outB x = true ↔ ((x : ℕ) = 0 ∨ (x : ℕ) = 3) := by
  revert x; decide

theorem outer_perm (g : Hom (.A 4) (.A 4)) (hg : Function.Bijective g) :
    ∃ π : Fin 4 → Fin 4, (∀ i, bra g i = {π i}) ∧ Function.Bijective π ∧
      ∀ i, Outer (π i : ℕ) ↔ Outer (i : ℕ) := by
  obtain ⟨π, hπ, hs⟩ := iso_perm g hg
  refine ⟨π, fun i ↦ by rw [bra, hs, supp_s], hπ, ?_⟩
  have key : ∀ i j : Fin 4, (CType.A 4).mat i j = 3 → (CType.A 4).mat (π i) (π j) = 3 := by
    intro i j hij
    by_contra hc
    apply noncomm hij.ge
    apply hg.1
    rw [map_mul, map_mul, hs, hs]
    have hb : ∀ a b : Fin 4, ent (CType.A 4).mat a b ≠ 3 →
        ent (CType.A 4).mat a b ≠ 0 ∧ ent (CType.A 4).mat a b ≤ 2 := by decide
    exact comm_of_le (hb _ _ hc).1 (hb _ _ hc).2
  have a := key 0 1 (by decide)
  have b := key 1 2 (by decide)
  have c := key 2 3 (by decide)
  have i1 := hπ.1.ne (show (0 : Fin 4) ≠ (2 : Fin 4) by decide)
  have i2 := hπ.1.ne (show (1 : Fin 4) ≠ (3 : Fin 4) by decide)
  have fin : ∀ x y z w : Fin 4, ent (CType.A 4).mat x y = 3 → ent (CType.A 4).mat y z = 3 →
      ent (CType.A 4).mat z w = 3 → x ≠ z → y ≠ w →
      outB x = true ∧ outB y = false ∧ outB z = false ∧ outB w = true := by decide
  obtain ⟨h0, h1, h2, h3⟩ := fin _ _ _ _ a b c i1 i2
  rw [outB_iff] at h0 h3
  rw [← Bool.not_eq_true, outB_iff] at h1 h2
  intro i
  unfold Outer
  fin_cases i
  · exact iff_of_true h0 (by decide)
  · exact iff_of_false h1 (by decide)
  · exact iff_of_false h2 (by decide)
  · exact iff_of_true h3 (by decide)

theorem inv_comp {T' X T : CType} (hX : X.Valid) {g : Hom X T} {f : Hom T' X} (ig : Inv g)
    (jf : Inv f) : Inv (g.comp f) := by
  have l1 := ig.le
  have l2 := jf.le
  refine ⟨l2.trans l1, ?_, ?_, ?_⟩
  · intro e h2
    exact (ig.bij (by omega) (by omega)).comp (jf.bij (by omega) (by omega))
  · rintro rfl h3
    have hn := ig.three rfl
    have h4 : (CType.A 4).rank = 4 := rfl
    have hx : X.rank = 4 := by omega
    obtain rfl := iso_A4 hX hx g (ig.bij hx (by omega))
    exact jf.three rfl h3
  · rintro hB rfl
    have hn := ig.three rfl
    have h4 : (CType.A 4).rank = 4 := rfl
    have h2 := hB.rank
    have hx : X.rank = 2 ∨ X.rank = 4 := by omega
    rcases hx with hx | hx
    · have bf := jf.bij (by omega) (by omega)
      have hBX := iso_B2 hB hX hx f bf
      obtain ⟨π, hπ, hs⟩ := iso_perm f bf
      have hb : ∀ i b, b ∈ bra (g.comp f) i ↔ b ∈ bra g (π i) := by
        intro i b
        rw [mem_bra_comp, show bra f i = {π i} by rw [bra, hs, supp_s]]
        simp
      have h0 : (∀ i, ((π i : ℕ) = 0 ↔ (i : ℕ) = 0)) ∨ (∀ i, ((π i : ℕ) = 0 ↔ ¬ (i : ℕ) = 0)) := by
        have p0 := (π ⟨0, by omega⟩).2
        have p1 := (π ⟨1, by omega⟩).2
        have ne : (π ⟨0, by omega⟩ : ℕ) ≠ π ⟨1, by omega⟩ := fun e ↦ by
          have := hπ.1 (Fin.ext e)
          simp at this
        have two : ∀ i : Fin T'.rank, i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          intro i
          have := i.2
          simp only [Fin.ext_iff]
          omega
        by_cases c : (π ⟨0, by omega⟩ : ℕ) = 0
        · left
          intro i
          rcases two i with rfl | rfl
          · simp [c]
          · simp only [one_ne_zero, iff_false]; omega
        · right
          intro i
          rcases two i with rfl | rfl
          · simp [c]
          · simp only [one_ne_zero, not_false_eq_true, iff_true]; omega
      rcases ig.std hBX rfl with h | h <;> rcases h0 with h' | h'
      · left; intro i b; rw [hb, h, h']
      · right; intro i b; rw [hb, h, h']
        by_cases c : (i : ℕ) = 0 <;> by_cases d : Outer (b : ℕ) <;> simp [c, d]
      · right; intro i b; rw [hb, h, h']
      · left; intro i b; rw [hb, h, h']
        by_cases c : (i : ℕ) = 0 <;> by_cases d : Outer (b : ℕ) <;> simp [c, d]
    · have bg := ig.bij hx (by omega)
      obtain rfl := iso_A4 hX hx g bg
      obtain ⟨π, hg, hπ, ho⟩ := outer_perm g bg
      have hb : ∀ i a, π a ∈ bra (g.comp f) i ↔ a ∈ bra f i := by
        intro i a
        rw [mem_bra_comp]
        constructor
        · rintro ⟨c, hc, h⟩
          rw [hg] at h
          rwa [hπ.1 h]
        · exact fun h ↦ ⟨a, h, by rw [hg]; rfl⟩
      rcases jf.std hB rfl with h | h
      · left; intro i b
        obtain ⟨a, rfl⟩ := hπ.2 b
        rw [hb, h, ho]
      · right; intro i b
        obtain ⟨a, rfl⟩ := hπ.2 b
        rw [hb, h, ho]

theorem exists_other {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j, j ≠ i := by
  by_cases h : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun e ↦ by rw [← e] at h; simp at h⟩
  · exact ⟨⟨0, by omega⟩, fun e ↦ h (by rw [← e])⟩

theorem inv_decoration {T' T : CType} (hT : T.Valid) {f g : Hom T' T} (jf : Inv f)
    (h : IsDecoration f g) : Inv g := by
  obtain ⟨K, -, hK, ho, hg⟩ := h
  refine ⟨jf.le, ?_, jf.three, ?_⟩
  · intro e h2
    have bf := jf.bij e h2
    obtain ⟨π, hπ, hs⟩ := iso_perm f bf
    have hbr : ∀ i, bra f i = {π i} := fun i ↦ by rw [bra, hs, supp_s]
    have hempty : ∀ i, K i = ∅ := by
      intro i
      rw [Set.eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨j, hj⟩ := exists_other h2 i
      have h1 := hK i j hj hb
      rw [hbr, Set.mem_singleton_iff] at h1
      have h3 := ho i b hb (π i) (by rw [hbr]; rfl)
      have ne : b ≠ π i := h1 ▸ hπ.1.ne hj
      by_cases hr : T.rank = 2
      · have := rank2_ge hT hr b (π i) ne
        omega
      · obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
          have hc : ({i, j} : Finset (Fin T'.rank)).card < Fintype.card (Fin T'.rank) := by
            rw [Fintype.card_fin]
            exact lt_of_le_of_lt Finset.card_le_two (by omega)
          obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (s := {i, j}) (t := Finset.univ) (by simpa using hc)
          exact ⟨k, by simpa [not_or] using hk.2⟩
        have h4 := hK i k hki hb
        rw [hbr, Set.mem_singleton_iff] at h4
        exact hkj (hπ.1 (h4.symm.trans h1))
    have : g = f := hom_ext fun i ↦ by
      rw [hs]
      exact longest_single (hg i) (by rw [hempty, hbr, Set.union_empty])
    rw [this]
    exact bf
  · rintro hB rfl
    have hstd := jf.std hB rfl
    have nb : ∀ b : Fin 4, ∃ c : Fin 4, ent (CType.A 4).mat b c = 3 ∧
        (((c : ℕ) = 0 ∨ (c : ℕ) = 3) ↔ ¬ ((b : ℕ) = 0 ∨ (b : ℕ) = 3)) := by decide
    have hempty : ∀ i, K i = ∅ := by
      intro i
      rw [Set.eq_empty_iff_forall_notMem]
      intro b hb
      have h2 := hB.rank
      obtain ⟨j, hj⟩ := exists_other h2.ge i
      have h1 := hK i j hj hb
      obtain ⟨c, hc, hc'⟩ := nb b
      have hij : (i : ℕ) = 0 ↔ ¬ (j : ℕ) = 0 := by
        have := i.2; have := j.2
        have : (j : ℕ) ≠ i := fun e ↦ hj (Fin.ext e)
        omega
      have hci : c ∈ bra f i := by
        rcases hstd with h | h
        · rw [h] at h1 ⊢; unfold Outer at *; tauto
        · rw [h] at h1 ⊢; unfold Outer at *; tauto
      have h5 : (CType.A 4).mat b c = 2 := ho i b hb c hci
      have h6 : (CType.A 4).mat b c = 3 := hc
      omega
    have : ∀ i, bra g i = bra f i := fun i ↦ by
      rw [show bra g i = _ from (hg i).1, hempty, Set.union_empty]
    exact hstd.imp (fun h i b ↦ by rw [this]; exact h i b) (fun h i b ↦ by rw [this]; exact h i b)

theorem inv_undecoration {T' T : CType} {f g : Hom T' T} (jg : Inv g)
    (h : IsDecoration f g) : Inv f := by
  obtain ⟨K, -, hK, -, hg⟩ := h
  have hbr : ∀ i, bra g i = bra f i ∪ K i := fun i ↦ (hg i).1
  refine ⟨jg.le, ?_, jg.three, ?_⟩
  · intro e h2
    have bg := jg.bij e h2
    obtain ⟨π, hπ, hs⟩ := iso_perm g bg
    have hbg : ∀ i, bra g i = {π i} := fun i ↦ by rw [bra, hs, supp_s]
    have hempty : ∀ i, K i = ∅ := by
      intro i
      rw [Set.eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨j, hj⟩ := exists_other h2 i
      have h1 : b ∈ bra g j := by rw [hbr]; exact Or.inl (hK i j hj hb)
      have h3 : b ∈ bra g i := by rw [hbr]; exact Or.inr hb
      rw [hbg, Set.mem_singleton_iff] at h1 h3
      exact hj (hπ.1 (h1.symm.trans h3))
    have : f = g := hom_ext fun i ↦ by
      rw [hs]
      apply eq_s_of_supp
      have := hbr i
      rw [hempty, Set.union_empty, hbg] at this
      exact this.symm
    rw [this]
    exact bg
  · rintro hB rfl
    have hstd := jg.std hB rfl
    have hempty : ∀ i, K i = ∅ := by
      intro i
      rw [Set.eq_empty_iff_forall_notMem]
      intro b hb
      have h2 := hB.rank
      obtain ⟨j, hj⟩ := exists_other h2.ge i
      have h1 : b ∈ bra g j := by rw [hbr]; exact Or.inl (hK i j hj hb)
      have h3 : b ∈ bra g i := by rw [hbr]; exact Or.inr hb
      have hij : (i : ℕ) = 0 ↔ ¬ (j : ℕ) = 0 := by
        have := i.2; have := j.2
        have : (j : ℕ) ≠ i := fun e ↦ hj (Fin.ext e)
        omega
      rcases hstd with h | h <;> rw [h] at h1 h3 <;> tauto
    have : ∀ i, bra g i = bra f i := fun i ↦ by rw [hbr, hempty, Set.union_empty]
    exact hstd.imp (fun h i b ↦ by rw [← this]; exact h i b)
      (fun h i b ↦ by rw [← this]; exact h i b)

theorem inv_generated {T' T : CType} {f : Hom T' T} (h : GeneratedPlus f) : T.Valid → Inv f := by
  induction h with
  | listed f h => exact inv_listed h
  | prop53 n l hn hl f hf => exact fun _ ↦ inv_prop53 n l hn hl f hf
  | lemma517 f => exact fun _ ↦ Inv.of_lt f (by decide) (by simp)
  | iso f h => exact fun _ ↦ inv_iso h
  | comp hX g f _ _ ihg ihf => exact fun hT ↦ inv_comp hX (ihg hT) (ihf hX)
  | decoration f g _ h ih => exact fun hT ↦ inv_decoration hT (ih hT) h
  | undecoration f g _ h ih => exact fun hT ↦ inv_undecoration (ih hT) h

/-! ## The counterexample -/

/-- The element of the Hecke monoid of type `A₄` given by a word. -/
def W (w : List (Fin 4)) : Hecke (CoxeterMatrix.A 4) := (w.map (s (CoxeterMatrix.A 4))).prod

theorem W_append (v w : List (Fin 4)) : W (v ++ w) = W v * W w := by simp [W]

theorem W_cons (a : Fin 4) (w : List (Fin 4)) : W (a :: w) = s (CoxeterMatrix.A 4) a * W w := by
  simp [W]

/-- One rewriting move at position `p`: delete a repeated letter, swap two commuting letters, or
apply a braid move of length three. -/
def step : ℕ → List (Fin 4) → List (Fin 4)
  | 0, a :: b :: t =>
    if a = b then b :: t
    else if (CoxeterMatrix.A 4) a b = 2 then b :: a :: t
    else match t with
      | c :: t' => if a = c then b :: a :: b :: t' else a :: b :: c :: t'
      | [] => [a, b]
  | 0, w => w
  | p + 1, a :: t => a :: step p t
  | _ + 1, [] => []

theorem W_step (p : ℕ) (w : List (Fin 4)) : W (step p w) = W w := by
  induction p generalizing w with
  | zero =>
    match w with
    | [] => rfl
    | [a] => rfl
    | a :: b :: t =>
      unfold step
      split_ifs with h1 h2
      · subst h1
        rw [W_cons, W_cons, W_cons, ← mul_assoc, s_idem]
      · rw [W_cons, W_cons, W_cons, W_cons, ← mul_assoc, ← mul_assoc,
          comm_of_le (by omega) h2.le]
      · match t with
        | [] => rfl
        | c :: t' =>
          dsimp only
          split_ifs with h3
          · subst h3
            have hb : ∀ a b : Fin 4, ent (CoxeterMatrix.A 4) a b ≠ 0 ∧
                ent (CoxeterMatrix.A 4) a b ≤ 3 := by decide
            have := braid3_of_le (hb a b).1 (hb a b).2
            simp only [alt, mul_one] at this
            simp only [W_cons, ← mul_assoc] at this ⊢
            rw [this]
          · rfl
  | succ p ih =>
    match w with
    | [] => rfl
    | a :: t =>
      unfold step
      rw [W_cons, W_cons, ih]

theorem W_steps (ps : List ℕ) (w : List (Fin 4)) : W (ps.foldl (fun w p ↦ step p w) w) = W w := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, ih, W_step]

/-- The words `s₂ s₃ s₂` and `s₁ s₂ s₁ s₄` for the images of the two generators. -/
def img (i : Fin 2) : List (Fin 4) := if i = 0 then [1, 2, 1] else [0, 1, 0, 3]

theorem rel0 : W (img 0) * W (img 0) = W (img 0) := by
  rw [← W_append, ← W_steps [2, 1, 0, 2]]
  exact congrArg W (by decide)

theorem rel1 : W (img 1) * W (img 1) = W (img 1) := by
  rw [← W_append, ← W_steps [3, 2, 3, 1, 0, 3, 2, 3]]
  exact congrArg W (by decide)

theorem rel01 : alt 4 (W (img 0)) (W (img 1)) = alt 4 (W (img 1)) (W (img 0)) := by
  simp only [alt, mul_one]
  rw [← W_append, ← W_append, ← W_append, ← W_append, ← W_append, ← W_append,
    ← W_steps [2, 4, 5, 3, 2, 4, 5, 7, 6, 8],
    ← W_steps [0, 3, 2, 5, 7, 7, 6, 7, 6, 5, 4, 3, 1, 0, 3, 7, 5, 4, 2, 1, 4, 6, 7, 8, 6]
      (img 1 ++ _)]
  exact congrArg W (by decide)

/-- The homomorphism `B₂ → A₄` with `s₁ ↦ w₀^{2,3}`, `s₂ ↦ w₀^{1,2,4}`. -/
theorem exists_phi : ∃ f : Hecke (CoxeterMatrix.B 2) →* Hecke (CoxeterMatrix.A 4),
    ∀ i : Fin 2, f (s (CoxeterMatrix.B 2) i) = W (img i) := by
  refine exists_hom (M := (CoxeterMatrix.B 2)) (fun i : Fin 2 ↦ W (img i)) ?_ ?_
  · intro i
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact rel0
    · exact rel1
  · intro i j _
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
    · rfl
    · exact rel01
    · exact rel01.symm
    · rfl

/-- The sorting action of the generator `i` on 0-1 sequences of length five. -/
def srt (i : Fin 4) : Function.End (Fin 5 → Bool) := fun v k ↦
  if k = i.castSucc then v i.castSucc && v i.succ
  else if k = i.succ then v i.castSucc || v i.succ else v k

/-- The alternating product of `m` sorting operators, as a function. -/
def altSrt (m : ℕ) (i j : Fin 4) (v : Fin 5 → Bool) (k : Fin 5) : Bool :=
  alt m (srt i) (srt j) v k

theorem altSrt_idem : ∀ (i : Fin 4) (v : Fin 5 → Bool) (k : Fin 5),
    altSrt 2 i i v k = altSrt 1 i i v k := by
  decide +kernel

theorem altSrt_braid : ∀ (i j : Fin 4) (v : Fin 5 → Bool) (k : Fin 5),
    altSrt (ent (CoxeterMatrix.A 4) i j) i j v k =
      altSrt (ent (CoxeterMatrix.A 4) i j) j i v k := by
  decide +kernel

theorem exists_sort : ∃ r : Hecke (CoxeterMatrix.A 4) →* Function.End (Fin 5 → Bool),
    ∀ i : Fin 4, r (s (CoxeterMatrix.A 4) i) = srt i := by
  refine exists_hom (M := (CoxeterMatrix.A 4)) srt ?_ ?_
  · intro i
    funext v k
    exact altSrt_idem i v k
  · intro i j _
    funext v k
    exact altSrt_braid i j v k

/-- The eight words representing the elements of the Hecke monoid of type `B₂`. -/
def words : List (List (Fin 2)) :=
  [[], [0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1], [0, 1, 0, 1]]

theorem mem_words (x : Hecke (CoxeterMatrix.B 2)) :
    ∃ w ∈ words, x = (w.map (s (CoxeterMatrix.B 2))).prod := by
  have i0 := s_idem (M := (CoxeterMatrix.B 2)) (0 : Fin 2)
  have i1 := s_idem (M := (CoxeterMatrix.B 2)) (1 : Fin 2)
  have br : alt 4 (s (CoxeterMatrix.B 2) (0 : Fin 2)) (s (CoxeterMatrix.B 2) (1 : Fin 2)) =
      alt 4 (s (CoxeterMatrix.B 2) (1 : Fin 2)) (s (CoxeterMatrix.B 2) (0 : Fin 2)) :=
    s_braid (M := (CoxeterMatrix.B 2)) (0 : Fin 2) (1 : Fin 2) (by decide)
  simp only [alt, mul_one] at br
  induction x using ind with
  | h1 => exact ⟨[], by decide, rfl⟩
  | hs i x ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    · exact ⟨[0], by decide, by simp⟩
    · exact ⟨[0], by decide, by simp [i0]⟩
    · exact ⟨[0, 1], by decide, by simp⟩
    · exact ⟨[0, 1], by decide, by simp [← mul_assoc, i0]⟩
    · exact ⟨[0, 1, 0], by decide, by simp⟩
    · exact ⟨[0, 1, 0], by decide, by simp [← mul_assoc, i0]⟩
    · exact ⟨[0, 1, 0, 1], by decide, by simp⟩
    · exact ⟨[0, 1, 0, 1], by decide, by simp [← mul_assoc, i0]⟩
    · exact ⟨[1], by decide, by simp⟩
    · exact ⟨[1, 0], by decide, by simp⟩
    · exact ⟨[1], by decide, by simp [i1]⟩
    · exact ⟨[1, 0, 1], by decide, by simp⟩
    · exact ⟨[1, 0], by decide, by simp [← mul_assoc, i1]⟩
    · refine ⟨[0, 1, 0, 1], by decide, ?_⟩
      simpa using br.symm
    · exact ⟨[1, 0, 1], by decide, by simp [← mul_assoc, i1]⟩
    · refine ⟨[0, 1, 0, 1], by decide, ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [br, ← mul_assoc, i1]

/-- The action of a word on 0-1 sequences. -/
def run (w : List (Fin 2)) (v : Fin 5 → Bool) : Fin 5 → Bool :=
  (w.flatMap img).foldr (fun i v ↦ srt i v) v

theorem run_inj : ∀ v ∈ words, ∀ w ∈ words, (∀ x, run v x = run w x) → v = w := by
  decide

theorem phi_injective (f : Hecke (CoxeterMatrix.B 2) →* Hecke (CoxeterMatrix.A 4))
    (hf : ∀ i : Fin 2, f (s (CoxeterMatrix.B 2) i) = W (img i)) : Function.Injective f := by
  obtain ⟨r, hr⟩ := exists_sort
  have hW : ∀ (u : List (Fin 4)) x, r (W u) x = u.foldr (fun i v ↦ srt i v) x := by
    intro u x
    induction u with
    | nil => change r 1 x = x; rw [map_one]; rfl
    | cons a u ih =>
      rw [W_cons, map_mul, hr, List.foldr_cons, ← ih]
      rfl
  have key : ∀ w : List (Fin 2), f ((w.map (s (CoxeterMatrix.B 2))).prod) = W (w.flatMap img) := by
    intro w
    induction w with
    | nil => simp [W]
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, hf, List.flatMap_cons, W_append]
  intro x y hxy
  obtain ⟨v, hv, rfl⟩ := mem_words x
  obtain ⟨w, hw, rfl⟩ := mem_words y
  rw [key, key] at hxy
  rw [run_inj v hv w hw fun x ↦ ?_]
  unfold run
  rw [← hW, ← hW, hxy]

theorem bra_phi (f : Hecke (CoxeterMatrix.B 2) →* Hecke (CoxeterMatrix.A 4))
    (hf : ∀ i : Fin 2, f (s (CoxeterMatrix.B 2) i) = W (img i))
    (i : Fin 2) (b : Fin 4) : b ∈ bra (M' := (CoxeterMatrix.B 2)) f i ↔ b ∈ img i := by
  unfold bra
  rw [hf]
  exact mem_supp_word (M := (CoxeterMatrix.A 4)) (img i) b

/-- The counterexample, in the strong form: there is an injective fully supported homomorphism from
type `B₂` to type `A₄` that does not even belong to the larger class `GeneratedPlus`. -/
theorem counterexample : ∃ f : Hom (.B 2) (.A 4),
    Function.Injective f ∧ FullySupported f ∧ ¬ GeneratedPlus f := by
  obtain ⟨f, hf⟩ : ∃ f : Hom (.B 2) (.A 4), ∀ i : Fin 2, f (s (CoxeterMatrix.B 2) i) = W (img i) :=
    exists_phi
  refine ⟨f, phi_injective f hf, ?_, fun h ↦ ?_⟩
  · refine Set.eq_univ_of_forall fun b ↦ Set.mem_iUnion.2 ?_
    obtain ⟨i, hi⟩ := (by decide : ∀ b : Fin 4, ∃ i : Fin 2, b ∈ img i) b
    exact ⟨i, (bra_phi f hf i b).2 hi⟩
  · have hs := (inv_generated h (show 1 ≤ 4 by decide)).std (Or.inl rfl) rfl
    have h0 := (bra_phi f hf 1 0).2 (by decide)
    have h1 := (bra_phi f hf 1 1).2 (by decide)
    rcases hs with hs | hs
    · have a := (hs (1 : Fin 2) (0 : Fin 4)).1 h0
      have b := (hs (1 : Fin 2) (1 : Fin 4)).1 h1
      revert a b; unfold Outer; decide
    · have a := (hs (1 : Fin 2) (0 : Fin 4)).1 h0
      have b := (hs (1 : Fin 2) (1 : Fin 4)).1 h1
      revert a b; unfold Outer; decide

/-- Conjecture 5.25(b) is false. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨f, h1, h2, h3⟩ := counterexample
  exact h3 (h (.B 2) (.A 4) trivial (show 2 ≤ 2 by decide) trivial (show 1 ≤ 4 by decide) f h1 h2).plus

end Swarm
