import Mathlib

namespace Swarm

open scoped Classical

/-! ## Fibonacci words, the Young-Fibonacci lattice, clone Schur functions -/

/-- The two letters `1` and `2` of Fibonacci words. -/
inductive Letter
  | one
  | two
  deriving DecidableEq

instance : Fintype Letter := ⟨{.one, .two}, fun a => by cases a <;> simp⟩

/-- A Fibonacci word, read from left to right. -/
abbrev Word := List Letter

/-- The rank of a Fibonacci word: the sum of its letters. -/
def rank : Word → ℕ
  | [] => 0
  | .one :: v => rank v + 1
  | .two :: v => rank v + 2

/-- `Set(w)`: the ranks of the suffixes of `w` that start with the letter `1` (Proposition 4.8). -/
def fibSet : Word → Finset ℕ
  | [] => ∅
  | .one :: v => insert (rank v + 1) (fibSet v)
  | .two :: v => fibSet v

/-- `Cover v w` is `v ⋖ w` in the Young-Fibonacci lattice: `w` is obtained from `v` by inserting a
`1` to the left of all `1`s, or by replacing the leftmost `1` by a `2`. -/
inductive Cover : Word → Word → Prop
  | insert (k : ℕ) (u : Word) :
      Cover (List.replicate k .two ++ u) (List.replicate k .two ++ .one :: u)
  | replace (k : ℕ) (u : Word) :
      Cover (List.replicate k .two ++ .one :: u) (List.replicate (k + 1) .two ++ u)

section Schur
variable {K : Type*} [Field K] (X Y : ℕ → K)

/-- The tridiagonal determinant `A_l(X + r | Y + r)` of Definition 7.1
(sequences are indexed from `1`; the value at `0` is never used). -/
noncomputable def detA (r l : ℕ) : K :=
  Matrix.det (Matrix.of fun i j : Fin l =>
    if i = j then X (r + i + 1)
    else if (j : ℕ) = i + 1 then Y (r + i + 1)
    else if (i : ℕ) = j + 1 then 1 else 0)

/-- The tridiagonal determinant `B_k(X + r | Y + r)` of Definition 7.1, of size `k + 1`: its first
row is `(y_1, x_1 y_2, 0, …)`, and the later diagonal and superdiagonal entries are
`x_3, x_4, …` and `y_3, y_4, …`. -/
noncomputable def detB (r k : ℕ) : K :=
  Matrix.det (Matrix.of fun i j : Fin (k + 1) =>
    if i = j then (if (i : ℕ) = 0 then Y (r + 1) else X (r + i + 2))
    else if (j : ℕ) = i + 1 then
      (if (i : ℕ) = 0 then X (r + 1) * Y (r + 2) else Y (r + i + 2))
    else if (i : ℕ) = j + 1 then 1 else 0)

/-- `cloneAux k w` is the biserial clone Schur function of the word `1^k w`. -/
noncomputable def cloneAux : ℕ → Word → K
  | k, [] => detA X Y 0 k
  | k, .one :: v => cloneAux (k + 1) v
  | k, .two :: v => detB X Y (rank v) k * cloneAux 0 v

/-- The biserial clone Schur function `s_w(X|Y)` (Definition 7.1). -/
noncomputable def clone (w : Word) : K := cloneAux X Y 0 w

/-- The longest common prefix of two words. -/
def commonPrefix : Word → Word → Word
  | a :: v, b :: w => if a = b then a :: commonPrefix v w else []
  | _, _ => []

/-- The maximal common suffix of two words. -/
def commonSuffix (v w : Word) : Word := (commonPrefix v.reverse w.reverse).reverse

/-- The weight `γ(v ⋖ w) = s_v / s_u`, `u` the maximal common suffix of `v` and `w`
(Definition 7.6). -/
noncomputable def gammaWeight (v w : Word) : K := clone X Y v / clone X Y (commonSuffix v w)

end Schur

/-- The saturated chains `v_0 ⋖ v_1 ⋖ ⋯ ⋖ v_N` with `v_0 = ∅` and `v_N = w`. -/
def chains (N : ℕ) (w : Word) : Set (Fin (N + 1) → Word) :=
  {c | c 0 = [] ∧ c (Fin.last N) = w ∧ ∀ i : Fin N, Cover (c i.castSucc) (c i.succ)}

/-! ## The Okada algebra -/

/-- The index set `{1, …, N-1}` of the generators. -/
abbrev Gen (N : ℕ) := {i : ℕ // 1 ≤ i ∧ i < N}

/-- The defining relations of the Okada algebra (Definition 3.1). -/
inductive OkadaRel {K : Type*} [Field K] (X Y : ℕ → K) (N : ℕ) :
    FreeAlgebra K (Gen N) → FreeAlgebra K (Gen N) → Prop
  | idem (i : Gen N) : OkadaRel X Y N
      (FreeAlgebra.ι K i * FreeAlgebra.ι K i) (X i • FreeAlgebra.ι K i)
  | comm (i j : Gen N) (h : (i : ℕ) + 2 ≤ j) : OkadaRel X Y N
      (FreeAlgebra.ι K i * FreeAlgebra.ι K j) (FreeAlgebra.ι K j * FreeAlgebra.ι K i)
  | braid (i j : Gen N) (h : (j : ℕ) = i + 1) : OkadaRel X Y N
      (FreeAlgebra.ι K j * FreeAlgebra.ι K i * FreeAlgebra.ι K j) (Y i • FreeAlgebra.ι K j)

/-- The Okada algebra `O_N(X, Y)`. -/
abbrev OkadaAlg {K : Type*} [Field K] (X Y : ℕ → K) (N : ℕ) := RingQuot (OkadaRel X Y N)

/-- The generator `E_i` of the Okada algebra (`0` for an index outside `1, …, N-1`). -/
noncomputable def gen {K : Type*} [Field K] (X Y : ℕ → K) (N i : ℕ) : OkadaAlg X Y N :=
  if h : 1 ≤ i ∧ i < N then
    RingQuot.mkAlgHom K (OkadaRel X Y N) (FreeAlgebra.ι K ⟨i, h⟩) else 0

/-! ## Okada arc-diagrams -/

/-- A labelled matching on the `2N` endpoints. The endpoints are listed in the order
`1 < 2 < ⋯ < N < N̄ < ⋯ < 1̄` of the paper: position `v < N` is the left node `v + 1`, and position
`2N - 1 - v` is the right node of the same height. `partner v` is the other end of the arc at `v`,
and `label v` is the label of that arc. -/
@[ext] structure Diagram (N : ℕ) where
  partner : Fin (2 * N) → Fin (2 * N)
  label : Fin (2 * N) → ℕ
  deriving DecidableEq

/-- The height `|v|` of an endpoint. -/
def height {N : ℕ} (v : Fin (2 * N)) : ℕ := if (v : ℕ) < N then v + 1 else 2 * N - v

/-- Okada arc-diagrams (Definition 3.39): labelled non-crossing perfect matchings such that the
label of an arc `{a, b}` lies between `1` and `min |a| |b|`, has the parity of `min |a| |b|`, and is
strictly larger than the label of every arc in which `{a, b}` is nested. -/
structure IsOkada {N : ℕ} (D : Diagram N) : Prop where
  invol : ∀ v, D.partner (D.partner v) = v
  ne : ∀ v, D.partner v ≠ v
  label_partner : ∀ v, D.label (D.partner v) = D.label v
  noncrossing : ∀ a c, ¬ (a < c ∧ c < D.partner a ∧ D.partner a < D.partner c)
  label_pos : ∀ v, 1 ≤ D.label v
  label_le : ∀ v, D.label v ≤ min (height v) (height (D.partner v))
  parity : ∀ v, D.label v % 2 = min (height v) (height (D.partner v)) % 2
  nested : ∀ a c, c < a → a < D.partner a → D.partner a < D.partner c → D.label c < D.label a

/-- The identity arc-diagram: all arcs `a — ā`, with label `a`. -/
def idDiagram (N : ℕ) : Diagram N := ⟨Fin.rev, height⟩

/-- The labelled product `A_i · D` of the elementary diagram `A_i` with `D`: the left nodes `i` and
`i + 1` become joined by an arc labelled `i`, and the other ends of the two arcs of `D` at these
nodes (if they are not joined to each other) become joined, with the minimum of the two labels. -/
def mulGen {N : ℕ} (i : ℕ) (D : Diagram N) : Diagram N :=
  if h : 1 ≤ i ∧ i < N then
    let a : Fin (2 * N) := ⟨i - 1, by omega⟩
    let b : Fin (2 * N) := ⟨i, by omega⟩
    { partner := fun v =>
        if v = a then b else if v = b then a
        else if D.partner v = a then D.partner b
        else if D.partner v = b then D.partner a else D.partner v
      label := fun v =>
        if v = a ∨ v = b then i
        else if D.partner v = a ∨ D.partner v = b then min (D.label a) (D.label b)
        else D.label v }
  else D

/-- The diagram `A_{i_1} · A_{i_2} ⋯` of a word `i_1 i_2 ⋯` in the generators. -/
def wordDiagram (N : ℕ) (l : List ℕ) : Diagram N := l.foldr mulGen (idDiagram N)

/-- The word `LexMin(σ) = ∏_{i=1}^{N} (i-1)(i-2)⋯(i-c_i)` of the permutation `σ` with code
`(c_1, …, c_N)`, `0 ≤ c_i ≤ i - 1` (Equation (11)); here `c i` stands for `c_{i+1}`. -/
def lexMin (N : ℕ) (c : ℕ → ℕ) : List ℕ :=
  (List.range N).flatMap fun i => (List.range (c i)).map fun j => i - j

/-- The basis element `E_D = E_{σ(D)}` (Definitions 3.4, 3.63 and 6.1): the product of the
generators along `LexMin(σ)`, `σ` being the (unique) permutation whose word has diagram `D`. -/
noncomputable def basisElt {K : Type*} [Field K] (X Y : ℕ → K) {N : ℕ} (D : Diagram N) :
    OkadaAlg X Y N :=
  if h : ∃ c : ℕ → ℕ, (∀ i, c i ≤ i) ∧ wordDiagram N (lexMin N c) = D then
    ((lexMin N h.choose).map (gen X Y N)).prod else 0

/-! ## Half diagrams, cell modules and the bilinear form -/

/-- A labelled half diagram on the nodes `1, …, N` (node `v + 1` is `v : Fin N`);
`partner v = none` means that the arc at `v` is propagating. -/
@[ext] structure Half (N : ℕ) where
  partner : Fin N → Option (Fin N)
  label : Fin N → ℕ
  deriving DecidableEq

/-- The left half diagram `|D⟩` of a diagram. -/
def leftHalf {N : ℕ} (D : Diagram N) : Half N where
  partner v :=
    if h : (D.partner ⟨v, by omega⟩ : ℕ) < N then some ⟨D.partner ⟨v, by omega⟩, h⟩ else none
  label v := D.label ⟨v, by omega⟩

/-- The mirror image of a diagram. -/
def mirror {N : ℕ} (D : Diagram N) : Diagram N :=
  ⟨fun v => (D.partner v.rev).rev, fun v => D.label v.rev⟩

/-- The right half diagram `⟨D|` of a diagram: the left half of its mirror image. -/
def rightHalf {N : ℕ} (D : Diagram N) : Half N := leftHalf (mirror D)

/-- The propagating label set. -/
def pLab {N : ℕ} (H : Half N) : Finset ℕ :=
  (Finset.univ.filter fun v => H.partner v = none).image H.label

/-- The set `M(S)` of Okada half arc-diagrams of rank `N` with propagating label set `S`. -/
def HalfSet (N : ℕ) (S : Finset ℕ) : Set (Half N) :=
  {H | (∃ D : Diagram N, IsOkada D ∧ leftHalf D = H) ∧ pLab H = S}

/-- The dominance order `S ⪯ T` on Fibonacci sets of the same rank (Definition 5.1):
`#S ≤ #T`, and the `i`-th largest element of `S` is at most that of `T` for `i ≤ #S`. -/
def Dominated (S T : Finset ℕ) : Prop :=
  S.card ≤ T.card ∧ ∀ i < S.card, ((S.sort (· ≥ ·)).getD i 0) ≤ ((T.sort (· ≥ ·)).getD i 0)

/-- The span of the basis elements `E_D` with `PLab(D) ≺ S`. -/
noncomputable def lowerSpan {K : Type*} [Field K] (X Y : ℕ → K) (N : ℕ) (S : Finset ℕ) :
    Submodule K (OkadaAlg X Y N) :=
  Submodule.span K {e | ∃ D : Diagram N, IsOkada D ∧ Dominated (pLab (leftHalf D)) S ∧
    pLab (leftHalf D) ≠ S ∧ e = basisElt X Y D}

/-- `φ` is the bilinear form `φ_S` of the cell module `V^S` (Definition 7.7), given by its values on
pairs of half diagrams: `E_{(H|H)} • K = φ(H, K) H` in `V^S`. As `V^S` is the span of the
`E_{(K|L)}` for a fixed `L`, modulo the `E_D` with `PLab(D) ≺ S` (Remark 6.4), this says
`E_{(H|H)} E_{(K|L)} ≡ φ(H, K) E_{(H|L)}`. -/
def IsCellForm {K : Type*} [Field K] (X Y : ℕ → K) (N : ℕ) (S : Finset ℕ)
    (φ : HalfSet N S → HalfSet N S → K) : Prop :=
  ∀ (H K' L : HalfSet N S) (D₁ D₂ D₃ : Diagram N), IsOkada D₁ → IsOkada D₂ → IsOkada D₃ →
    leftHalf D₁ = H → rightHalf D₁ = H →
    leftHalf D₂ = K' → rightHalf D₂ = L →
    leftHalf D₃ = H → rightHalf D₃ = L →
    basisElt X Y D₁ * basisElt X Y D₂ - φ H K' • basisElt X Y D₃ ∈ lowerSpan X Y N S

/-- There are finitely many half diagrams with a given label set. -/
theorem halfSet_finite (N : ℕ) (S : Finset ℕ) : Finite (HalfSet N S) := by
  have hb : ∀ H : HalfSet N S, ∀ v, H.1.label v < N + 1 := by
    rintro ⟨H, ⟨D, hD, rfl⟩, -⟩ v
    have h1 := hD.label_le ⟨v, by omega⟩
    have h2 : height (⟨v, by omega⟩ : Fin (2 * N)) = v + 1 := by
      simp [height]
    have h3 := v.2
    have h4 : (leftHalf D).label v = D.label ⟨v, by omega⟩ := rfl
    have h5 := le_trans h1 (min_le_left _ _)
    show (leftHalf D).label v < N + 1
    omega
  refine Finite.of_injective
    (fun H : HalfSet N S => (H.1.partner, fun v => (⟨H.1.label v, hb H v⟩ : Fin (N + 1)))) ?_
  intro H H' h
  simp only [Prod.mk.injEq] at h
  apply Subtype.ext
  apply Half.ext h.1
  funext v
  have := congrFun h.2 v
  simpa using this

noncomputable instance (N : ℕ) (S : Finset ℕ) : Fintype (HalfSet N S) :=
  @Fintype.ofFinite _ (halfSet_finite N S)

/-- A cover raises the rank by one. -/
theorem Cover.rank_eq {v w : Word} (h : Cover v w) : rank w = rank v + 1 := by
  have key : ∀ (k : ℕ) (u : Word), rank (List.replicate k .two ++ u) = 2 * k + rank u := by
    intro k u
    induction k with
    | zero => simp
    | succ k ih => simp only [List.replicate_succ, List.cons_append, rank, ih]; ring
  cases h with
  | insert k u => simp only [key, rank]; ring
  | replace k u => simp only [key, rank]; ring

/-- The set of saturated chains is finite, so the `finprod` in `Statement` is a genuine product. -/
theorem chains_finite (N : ℕ) (w : Word) : (chains N w).Finite := by
  have hl : ∀ v : Word, v.length ≤ rank v := by
    intro v
    induction v with
    | nil => simp [rank]
    | cons a v ih => cases a <;> simp [rank] <;> omega
  refine (Set.Finite.pi' (t := fun _ : Fin (N + 1) => {l : Word | l.length ≤ N})
    (fun _ => List.finite_length_le Letter N)).subset ?_
  rintro c ⟨h0, -, hc⟩ i
  have hr : ∀ i : Fin (N + 1), rank (c i) = i := by
    intro i
    induction i using Fin.induction with
    | zero => simp [h0, rank]
    | succ i ih => rw [(hc i).rank_eq, ih]; simp
  have := hl (c i)
  rw [hr i] at this
  have h2 := i.2
  show (c i).length ≤ N
  omega

/-- **Conjecture 7.8** of F. Hivert and J. Scott, *Diagrammatic Okada monoid and cellularity of the
Okada algebra*, arXiv:2609.01440. Let `w` be a Fibonacci word of rank `N` and `S = Set(w)` its
Fibonacci set. Then the Gram determinant of the form `φ_S` on the cell module `V^S` of the Okada
algebra `O_N(X, Y)` is the product, over all saturated chains `∅ = v_0 ⋖ ⋯ ⋖ v_N = w` of the
Young-Fibonacci lattice, of the weights `∏ γ(v_{i-1} ⋖ v_i)`. The parameters are elements of an
arbitrary field for which the clone Schur functions of rank `< N` (the possible denominators of the
weights) do not vanish; this contains the case of independent indeterminates. The first clause
records that the form is well defined. -/
def Statement : Prop :=
  ∀ (K : Type) [Field K] (X Y : ℕ → K) (N : ℕ) (w : Word), rank w = N →
    (∀ u : Word, rank u < N → clone X Y u ≠ 0) →
    (∃! φ : HalfSet N (fibSet w) → HalfSet N (fibSet w) → K, IsCellForm X Y N (fibSet w) φ) ∧
    ∀ φ : HalfSet N (fibSet w) → HalfSet N (fibSet w) → K, IsCellForm X Y N (fibSet w) φ →
      Matrix.det (Matrix.of φ) =
        ∏ᶠ c ∈ chains N w, ∏ i : Fin N, gammaWeight X Y (c i.castSucc) (c i.succ)

/- Proof plan (complete argument in the accompanying write-up):
1. the generators act on half diagrams by the local formula (Theorem 6.13 of the paper);
2. orthogonal splitting along restriction: `det G^w = ∏_{v ⋖ w} c(v,w)^{dim V^v} det G^v`;
3. `c(a,1a) = 1`, `c(2a',2a) = y_{N-2} c(a',a)`, `c(1a,2a) = s_{1a}/s_a`, hence `c = γ`. -/
theorem solution : Statement := by
  sorry

end Swarm
