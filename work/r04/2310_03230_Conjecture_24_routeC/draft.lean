import Mathlib

/-!
# The loop contributions of the SL₂ double dimer model at third and sixth roots of unity

Source: L. Foster, B. Young, "The squish map and the SL₂ double dimer model", arXiv:2310.03230,
Conjecture 24.

* `solution`: the conjecture as printed is false, because the parity of the number of stones is not
  determined by the loop (a bone is also a signed sum of three stones).
* `contribution_dichotomy`: everything else in the conjecture is true, for every closed walk.
* `exists_signedTiling_with_sign`: the conjecture is true if "the signed tiling" is read as
  "a suitable signed tiling".
-/

namespace Swarm

open Matrix

/-! ## The hexagonal lattice

The plane is given the lattice basis `1, e^{iπ/3}`: the pair `(x, y)` is the point `x + y e^{iπ/3}`.
The points with `3 ∣ x - y` are the centres of the hexagons, all other points are the vertices of
the hexagonal lattice; its edges have length one. -/

/-- The point `(x, y)` is a vertex of the hexagonal lattice. -/
def IsVertex (v : ℤ × ℤ) : Prop := ¬ (3 : ℤ) ∣ v.1 - v.2

/-- The six unit steps, in the directions 0, 60, 120, 180, 240, 300 degrees. -/
def dir : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- The hexagonal lattice as a graph (the hexagon centres are isolated points). -/
def hexLattice : SimpleGraph (ℤ × ℤ) where
  Adj v w := IsVertex v ∧ IsVertex w ∧ ∃ i, w = v + dir i
  symm := ⟨by
    rintro v w ⟨hv, hw, i, rfl⟩
    refine ⟨hw, hv, i + 3, ?_⟩
    fin_cases i <;> ext <;> simp [dir]⟩
  loopless := ⟨by
    rintro v ⟨-, -, i, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases i <;> simp [dir] at h1 h2⟩

/-- Hexagons are indexed by pairs `(m, n)`; this is the centre `m (1, 1) + n (-1, 2)` of the
hexagon `(m, n)`. The two basis vectors point in the directions 30 and 90 degrees. -/
def centre (h : ℤ × ℤ) : ℤ × ℤ := (h.1 - h.2, h.1 + 2 * h.2)

/-- The steps from a hexagon to its six neighbours, in the index coordinates of `centre`,
in the directions 30, 90, 150, 210, 270, 330 degrees. -/
def nbr : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-! ## The connection -/

/-- The matrix `α` of Definition 11 of the paper at `a = ω`. -/
noncomputable def α (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * ω, 0; 0, 1 / (Complex.I * ω)]

/-- The matrix `β` of Definition 11 of the paper at `b = ω`. -/
noncomputable def β (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * ω, -Complex.I * ω - Complex.I / ω; 0, 1 / (Complex.I * ω)]

/-- The matrix `γ` of Definition 11 of the paper at `c = ω`. -/
noncomputable def γ (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / (Complex.I * ω), 0; -Complex.I * ω - Complex.I / ω, Complex.I * ω]

/-- The matrix of the edge walked from `v` to `w` (Figure 11 of the paper): `γ⁻¹, α, β, γ, α⁻¹, β⁻¹`
in the directions 0, 60, 120, 180, 240, 300 degrees. -/
noncomputable def edgeMatrix (ω : ℂ) (v w : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if w = v + dir 0 then (γ ω)⁻¹
  else if w = v + dir 1 then α ω
  else if w = v + dir 2 then β ω
  else if w = v + dir 3 then γ ω
  else if w = v + dir 4 then (α ω)⁻¹
  else if w = v + dir 5 then (β ω)⁻¹
  else 1

/-- The product of the edge matrices along a walk, each new factor multiplied on the left. -/
noncomputable def monodromy (ω : ℂ) :
    ∀ {v w : ℤ × ℤ}, hexLattice.Walk v w → Matrix (Fin 2) (Fin 2) ℂ
  | _, _, .nil => 1
  | v, _, .cons (v := w) _ p => monodromy ω p * edgeMatrix ω v w

/-! ## The interior of a loop -/

/-- The ray from the centre of the hexagon `h` in the direction of 30 degrees passes through the
centres of the hexagons `(h.1 + k, h.2)`, `k ≥ 0`, and leaves each of them through the midpoint of
the edge that joins `centre + (1, 0)` and `centre + (0, 1)`. `Crosses h v w` says that the edge from
`v` to `w` is one of these edges, that is, that it crosses the ray. -/
def Crosses (h v w : ℤ × ℤ) : Prop :=
  ∃ k : ℕ, (v = centre (h.1 + k, h.2) + (1, 0) ∧ w = centre (h.1 + k, h.2) + (0, 1)) ∨
    (w = centre (h.1 + k, h.2) + (1, 0) ∧ v = centre (h.1 + k, h.2) + (0, 1))

open Classical in
/-- The number of times a closed walk crosses the ray that starts at the centre of `h`. -/
noncomputable def crossings {v w : ℤ × ℤ} (L : hexLattice.Walk v w) (h : ℤ × ℤ) : ℕ :=
  L.darts.countP (fun d => decide (Crosses h d.fst d.snd))

/-- The hexagon `h` is inside `L`: a ray from its centre crosses `L` an odd number of times. For a
simple closed loop this is the interior in the sense of the Jordan curve theorem. -/
def Inside {v w : ℤ × ℤ} (L : hexLattice.Walk v w) (h : ℤ × ℤ) : Prop := Odd (crossings L h)

/-- The shoelace sum of a closed walk (a positive multiple of the signed area). A simple closed loop
is traversed counterclockwise exactly when it is positive. -/
def shoelace {v w : ℤ × ℤ} (L : hexLattice.Walk v w) : ℤ :=
  (L.darts.map fun d => d.fst.1 * d.snd.2 - d.snd.1 * d.fst.2).sum

/-! ## Tiles and signed tilings -/

/-- The tiles: bones, stones and the two mirror types of snakes, each given by a hexagon and one of
six directions. -/
inductive Tile
  | bone (h : ℤ × ℤ) (i : Fin 6)
  | stone (h : ℤ × ℤ) (i : Fin 6)
  | snake (h : ℤ × ℤ) (i : Fin 6)
  | snake' (h : ℤ × ℤ) (i : Fin 6)

/-- The hexagons of a tile. A bone consists of three collinear adjacent hexagons, a stone of three
hexagons with a common vertex, a snake of four hexagons in an `S` shape. -/
def Tile.cells : Tile → Finset (ℤ × ℤ)
  | .bone h i => {h, h + nbr i, h + nbr i + nbr i}
  | .stone h i => {h, h + nbr i, h + nbr (i + 1)}
  | .snake h i => {h, h + nbr i, h + nbr i + nbr (i + 1), h + nbr i + nbr (i + 1) + nbr i}
  | .snake' h i =>
      {h, h + nbr (i + 1), h + nbr (i + 1) + nbr i, h + nbr (i + 1) + nbr i + nbr (i + 1)}

/-- The tile is a stone. -/
def Tile.isStone : Tile → Bool
  | .stone _ _ => true
  | _ => false

/-- The total weight of a collection of tiles with weights `±1` at the hexagon `h`. -/
def weightAt (T : Multiset (Tile × ℤˣ)) (h : ℤ × ℤ) : ℤ :=
  (T.map fun t => if h ∈ t.1.cells then (t.2 : ℤ) else 0).sum

open Classical in
/-- `T` is a signed tiling of `L`: the total weight is one at each hexagon inside `L` and zero at
each hexagon outside. -/
def IsSignedTiling {v w : ℤ × ℤ} (L : hexLattice.Walk v w) (T : Multiset (Tile × ℤˣ)) : Prop :=
  ∀ h, weightAt T h = if Inside L h then 1 else 0

/-- The number of stones used in a collection of weighted tiles. -/
def stones (T : Multiset (Tile × ℤˣ)) : ℕ := T.countP (fun t => t.1.isStone = true)

/-- **Conjecture 24** of L. Foster and B. Young, *The squish map and the SL₂ double dimer model*,
arXiv:2310.03230. Let `n = 3` or `n = 6` and let `ω` be a primitive `n`-th root of unity. Then the
contribution of a loop `L` (a simple closed loop of the hexagonal lattice, walked counterclockwise)
is `0` unless there exists a signed tiling of `L` by stones, bones and snakes, in which case the
contribution is `(-1)^s · I`, with `s` the number of stones used in the signed tiling.
The contribution is the product of the matrices along `L`; it has determinant one, so that
"the contribution is `0`" refers to its trace. -/
def Statement : Prop :=
  ∀ n : ℕ, n = 3 ∨ n = 6 → ∀ ω : ℂ, IsPrimitiveRoot ω n →
    ∀ (v : ℤ × ℤ) (L : hexLattice.Walk v v), L.IsCycle → 0 < shoelace L →
      ((¬ ∃ T, IsSignedTiling L T) → (monodromy ω L).trace = 0) ∧
      ∀ T, IsSignedTiling L T →
        monodromy ω L = (-1 : ℂ) ^ stones T • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-! ## Exact arithmetic in `ℤ[u]`, `u = iω`, `u⁴ = u² - 1` -/

/-- `⟨a, b, c, d⟩` stands for `a + b u + c u² + d u³`. -/
structure Z12 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

/-- Evaluation. -/
def Z12.ev (u : ℂ) (x : Z12) : ℂ := x.a + x.b * u + x.c * u ^ 2 + x.d * u ^ 3

/-- Sum. -/
def Z12.add (x y : Z12) : Z12 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- Negation. -/
def Z12.neg (x : Z12) : Z12 := ⟨-x.a, -x.b, -x.c, -x.d⟩

/-- Product modulo `u⁴ = u² - 1`. -/
def Z12.mul (x y : Z12) : Z12 :=
  ⟨x.a * y.a - (x.b * y.d + x.c * y.c + x.d * y.b) - x.d * y.d,
   x.a * y.b + x.b * y.a - (x.c * y.d + x.d * y.c),
   x.a * y.c + x.b * y.b + x.c * y.a + (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a + (x.c * y.d + x.d * y.c)⟩

/-- Two by two matrices over `Z12`. -/
structure M4 where
  p : Z12
  q : Z12
  r : Z12
  s : Z12
deriving DecidableEq

/-- Evaluation. -/
def M4.ev (u : ℂ) (A : M4) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A.p.ev u, A.q.ev u; A.r.ev u, A.s.ev u]

/-- Matrix product. -/
def M4.mul (A B : M4) : M4 :=
  ⟨(A.p.mul B.p).add (A.q.mul B.r), (A.p.mul B.q).add (A.q.mul B.s),
   (A.r.mul B.p).add (A.s.mul B.r), (A.r.mul B.q).add (A.s.mul B.s)⟩

/-- Negation. -/
def M4.neg (A : M4) : M4 := ⟨A.p.neg, A.q.neg, A.r.neg, A.s.neg⟩

/-- Adjugate. -/
def M4.adj (A : M4) : M4 := ⟨A.s, A.q.neg, A.r.neg, A.p⟩

/-- The identity. -/
def M4.one : M4 := ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩

lemma ev_mul {u : ℂ} (hu : u ^ 4 = u ^ 2 - 1) (A B : M4) : (A.mul B).ev u = A.ev u * B.ev u := by
  have key : ∀ x y : Z12, (x.mul y).ev u = x.ev u * y.ev u := by
    intro x y
    simp only [Z12.mul, Z12.ev]
    push_cast
    linear_combination (-(x.b * y.d + x.c * y.c + x.d * y.b : ℂ) - (x.c * y.d + x.d * y.c) * u
      - x.d * y.d * (u ^ 2 + 1)) * hu
  have key2 : ∀ x y : Z12, (x.add y).ev u = x.ev u + y.ev u := by
    intro x y
    simp only [Z12.add, Z12.ev]
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M4.ev, M4.mul, Matrix.mul_apply, key, key2]

lemma ev_neg (u : ℂ) (A : M4) : A.neg.ev u = -A.ev u := by
  have key : ∀ x : Z12, x.neg.ev u = -x.ev u := by
    intro x
    simp only [Z12.neg, Z12.ev]
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M4.ev, M4.neg, key]

lemma ev_one (u : ℂ) : M4.one.ev u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M4.ev, M4.one, Z12.ev]

/-- The six edge matrices. -/
def Dm : Fin 6 → M4 :=
  let a : M4 := ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩⟩
  let b : M4 := ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩⟩
  let c : M4 := ⟨⟨0, 1, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 1, 0, 0⟩⟩
  ![c.adj, a, b, c, a.adj, b.adj]

/-- The four units, indexed by the Klein four-group. -/
def Um (x : ZMod 2 × ZMod 2) : M4 :=
  if x = (0, 0) then M4.one
  else if x = (1, 0) then ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩
  else if x = (0, 1) then ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  else ⟨⟨1, 0, -1, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 1, 0⟩⟩

/-- The gauge at the vertices, as a function of `(x - y) mod 6` and `x mod 3`. -/
def Ftab : Fin 6 → Fin 3 → M4 :=
  ![![⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩,
      ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩,
      ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩],
    ![⟨⟨1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
      ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩,
      ⟨⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨-1, 0, 1, 0⟩⟩],
    ![⟨⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 1⟩⟩,
      ⟨⟨0, 1, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩,
      ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩⟩],
    ![⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩,
      ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩,
      ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩],
    ![⟨⟨0, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 0, 0⟩⟩,
      ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
      ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩],
    ![⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 1, 0, 0⟩⟩,
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩⟩,
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩]]

/-- The gauge. -/
def Fm (k : ZMod 6) (a : ZMod 3) : M4 := Ftab k a

/-- Equality up to sign. -/
def Same (A B : M4) : Prop := A = B ∨ A = B.neg

instance (A B : M4) : Decidable (Same A B) := by unfold Same; infer_instance

/-- The colour class of a hexagon, `p = m - n`, in the Klein four-group. -/
def uc (p : ZMod 3) : ZMod 2 × ZMod 2 := if p = 0 then (1, 0) else if p = 1 then (0, 1) else (1, 1)

/-- Partial sums of `uc`. -/
def Sc (p : ZMod 3) : ZMod 2 × ZMod 2 := if p = 0 then (1, 0) else if p = 1 then (1, 1) else (0, 0)

/-- The cochain on the edge with direction `i` that starts at a vertex with `x = a`. -/
def co (i : Fin 6) (a : ZMod 3) : ZMod 2 × ZMod 2 :=
  if i = 2 then Sc (a - 1) else if i = 5 then Sc a else 0

lemma gauge_step : ∀ (i : Fin 6) (k : ZMod 6) (a : ZMod 3),
    (k.val % 3 ≠ 0) → ((k + ((dir i).1 - (dir i).2 : ℤ) : ZMod 6).val % 3 ≠ 0) →
    Same ((Dm i).mul (Fm k a))
      ((Fm (k + ((dir i).1 - (dir i).2 : ℤ)) (a + ((dir i).1 : ℤ))).mul (Um (co i a))) := by
  decide +kernel

lemma unit_mul : ∀ x y, Same ((Um x).mul (Um y)) (Um (x + y)) := by decide +kernel

lemma gauge_adj : ∀ k a, (Fm k a).mul (Fm k a).adj = M4.one ∧
    (Fm k a).adj.mul (Fm k a) = M4.one := by decide +kernel

lemma unit_trace : ∀ x, x ≠ 0 → (Um x).p.add (Um x).s = ⟨0, 0, 0, 0⟩ := by decide +kernel

lemma Same.ev {A B : M4} (h : Same A B) (u : ℂ) : A.ev u = B.ev u ∨ A.ev u = -B.ev u := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (ev_neg u B)

/-! ## The number `u = iω` -/

lemma omega_quad {n : ℕ} (hn : n = 3 ∨ n = 6) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    ω ≠ 0 ∧ (Complex.I * ω) ^ 4 = (Complex.I * ω) ^ 2 - 1 := by
  have h0 : ω ≠ 0 := hω.ne_zero (by omega)
  refine ⟨h0, ?_⟩
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hgoal : ω ^ 4 + ω ^ 2 + 1 = 0 := by
    have hne : ω ^ 2 - 1 ≠ 0 := by
      intro h
      have h2 : ω ^ 2 = 1 := by linear_combination h
      have := hω.dvd_of_pow_eq_one 2 h2
      rcases hn with rfl | rfl <;> omega
    have h6 : ω ^ 6 = 1 := by
      rcases hn with rfl | rfl
      · have := hω.pow_eq_one
        linear_combination (ω ^ 3 + 1) * this
      · exact hω.pow_eq_one
    have : (ω ^ 2 - 1) * (ω ^ 4 + ω ^ 2 + 1) = 0 := by linear_combination h6
    exact (mul_eq_zero.mp this).resolve_left hne
  linear_combination hgoal + (ω ^ 4 * (Complex.I ^ 2 - 1) - ω ^ 2) * hI

lemma edge_ev {ω : ℂ} (h0 : ω ≠ 0) (hu : (Complex.I * ω) ^ 4 = (Complex.I * ω) ^ 2 - 1)
    (v : ℤ × ℤ) (i : Fin 6) : edgeMatrix ω v (v + dir i) = (Dm i).ev (Complex.I * ω) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  set u := Complex.I * ω with hudef
  have hu0 : u ≠ 0 := mul_ne_zero hI h0
  have hinv : 1 / u = u - u ^ 3 := by
    field_simp
    linear_combination -hu
  have hi : Complex.I / ω = -(u - u ^ 3) := by
    rw [← hinv, hudef]
    field_simp
    linear_combination hI2
  have hneg : -Complex.I * ω = -u := by rw [hudef]; ring
  have ha : α ω = (Dm 1).ev u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [α, Dm, M4.ev, Z12.ev, ← hudef]
    rw [← one_div, hinv]; ring
  have hb : β ω = (Dm 2).ev u := by
    unfold β
    rw [← hudef, hinv, hi, hneg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Dm, M4.ev, Z12.ev]
    all_goals ring
  have hc : γ ω = (Dm 3).ev u := by
    unfold γ
    rw [← hudef, hinv, hi, hneg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Dm, M4.ev, Z12.ev]
    all_goals ring
  have inv : ∀ i j, (Dm i).mul (Dm j) = M4.one → ((Dm i).ev u)⁻¹ = (Dm j).ev u := by
    intro i j h
    apply Matrix.inv_eq_right_inv
    rw [← ev_mul hu, h, ev_one]
  have ne : ∀ i j : Fin 6, v + dir i = v + dir j ↔ i = j := by
    intro i j
    rw [add_right_inj]
    revert i j
    decide
  unfold edgeMatrix
  simp only [ne]
  fin_cases i
  · simpa [hc] using inv 3 0 (by decide +kernel)
  · simpa using ha
  · simpa using hb
  · simpa using hc
  · simpa [ha] using inv 1 4 (by decide +kernel)
  · simpa [hb] using inv 2 5 (by decide +kernel)

/-! ## The product along a walk -/

/-- The gauge at a vertex. -/
def gaugeAt (v : ℤ × ℤ) : M4 := Fm ((v.1 - v.2 : ℤ) : ZMod 6) ((v.1 : ℤ) : ZMod 3)

/-- The cochain on an edge. -/
def cochain (v w : ℤ × ℤ) : ZMod 2 × ZMod 2 :=
  if w = v + dir 2 then Sc ((v.1 - 1 : ℤ) : ZMod 3)
  else if w = v + dir 5 then Sc ((v.1 : ℤ) : ZMod 3) else 0

/-- The sum of the cochain along a walk. -/
def cosum : ∀ {v w : ℤ × ℤ}, hexLattice.Walk v w → ZMod 2 × ZMod 2
  | _, _, .nil => 0
  | v, _, .cons (v := w) _ p => cosum p + cochain v w

lemma vertex_val {v : ℤ × ℤ} (hv : IsVertex v) : ((v.1 - v.2 : ℤ) : ZMod 6).val % 3 ≠ 0 := by
  unfold IsVertex at hv
  have h : ((((v.1 - v.2 : ℤ) : ZMod 6).val : ℕ) : ℤ) = (v.1 - v.2) % 6 := by
    simpa using ZMod.val_intCast (n := 6) (v.1 - v.2)
  omega

lemma dir_ne (v : ℤ × ℤ) (i j : Fin 6) : v + dir i = v + dir j ↔ i = j := by
  rw [add_right_inj]
  revert i j
  decide

lemma gauge_edge {v w : ℤ × ℤ} (h : hexLattice.Adj v w) {ω : ℂ} (h0 : ω ≠ 0)
    (hu : (Complex.I * ω) ^ 4 = (Complex.I * ω) ^ 2 - 1) :
    edgeMatrix ω v w * (gaugeAt v).ev (Complex.I * ω) =
      (gaugeAt w).ev (Complex.I * ω) * (Um (cochain v w)).ev (Complex.I * ω) ∨
    edgeMatrix ω v w * (gaugeAt v).ev (Complex.I * ω) =
      -((gaugeAt w).ev (Complex.I * ω) * (Um (cochain v w)).ev (Complex.I * ω)) := by
  obtain ⟨hv, hw, i, rfl⟩ := h
  rw [edge_ev h0 hu, ← ev_mul hu, ← ev_mul hu]
  have e1 : (((v + dir i).1 - (v + dir i).2 : ℤ) : ZMod 6) =
      ((v.1 - v.2 : ℤ) : ZMod 6) + ((dir i).1 - (dir i).2 : ℤ) := by
    simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  have e2 : (((v + dir i).1 : ℤ) : ZMod 3) = ((v.1 : ℤ) : ZMod 3) + ((dir i).1 : ℤ) := by
    simp only [Prod.fst_add]; push_cast; ring
  have e3 : cochain v (v + dir i) = co i ((v.1 : ℤ) : ZMod 3) := by
    unfold cochain co
    simp only [dir_ne]
    push_cast
    rfl
  have := gauge_step i ((v.1 - v.2 : ℤ) : ZMod 6) ((v.1 : ℤ) : ZMod 3) (vertex_val hv)
    (by rw [← e1]; exact vertex_val hw)
  rw [← e1, ← e2, ← e3] at this
  exact this.ev _

lemma monodromy_gauge {ω : ℂ} (h0 : ω ≠ 0)
    (hu : (Complex.I * ω) ^ 4 = (Complex.I * ω) ^ 2 - 1) {v w : ℤ × ℤ}
    (L : hexLattice.Walk v w) :
    monodromy ω L * (gaugeAt v).ev (Complex.I * ω) =
      (gaugeAt w).ev (Complex.I * ω) * (Um (cosum L)).ev (Complex.I * ω) ∨
    monodromy ω L * (gaugeAt v).ev (Complex.I * ω) =
      -((gaugeAt w).ev (Complex.I * ω) * (Um (cosum L)).ev (Complex.I * ω)) := by
  induction L with
  | nil =>
    left
    simp only [monodromy, cosum]
    have : Um 0 = M4.one := by decide +kernel
    rw [this, ev_one, one_mul, mul_one]
  | @cons a b c h p ih =>
    simp only [monodromy, cosum]
    set u := Complex.I * ω
    have hU := (unit_mul (cosum p) (cochain a b)).ev u
    rw [ev_mul hu] at hU
    rw [mul_assoc]
    rcases gauge_edge h h0 hu with h1 | h1 <;> rcases ih with h2 | h2 <;>
      rcases hU with h3 | h3 <;>
      simp only [h1, mul_neg, ← mul_assoc, h2, neg_mul] <;>
      simp only [mul_assoc, h3, mul_neg, neg_neg, true_or, or_true]

lemma closed_monodromy {ω : ℂ} (h0 : ω ≠ 0)
    (hu : (Complex.I * ω) ^ 4 = (Complex.I * ω) ^ 2 - 1) {v : ℤ × ℤ}
    (L : hexLattice.Walk v v) :
    (cosum L = 0 → monodromy ω L = 1 ∨ monodromy ω L = -1) ∧
    (cosum L ≠ 0 → (monodromy ω L).trace = 0) := by
  set u := Complex.I * ω with hudef
  set G := (gaugeAt v).ev u with hG
  set H := (gaugeAt v).adj.ev u with hH
  have hGH : G * H = 1 := by
    rw [hG, hH, ← ev_mul hu, gaugeAt, (gauge_adj _ _).1, ev_one]
  have hHG : H * G = 1 := by
    rw [hG, hH, ← ev_mul hu, gaugeAt, (gauge_adj _ _).2, ev_one]
  have key := monodromy_gauge h0 hu L
  rw [← hudef, ← hG] at key
  have key' : monodromy ω L = G * (Um (cosum L)).ev u * H ∨
      monodromy ω L = -(G * (Um (cosum L)).ev u * H) := by
    have e : monodromy ω L = monodromy ω L * G * H := by rw [mul_assoc, hGH, mul_one]
    rcases key with h | h
    · left; rw [e, h]
    · right; rw [e, h, neg_mul]
  constructor
  · intro h
    have : Um 0 = M4.one := by decide +kernel
    rw [h, this, ev_one, mul_one, hGH] at key'
    exact key'
  · intro h
    have t : (G * (Um (cosum L)).ev u * H).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, hHG, one_mul]
      have := congrArg (Z12.ev u) (unit_trace _ h)
      simp only [Z12.add, Z12.ev] at this
      push_cast at this
      simp only [M4.ev, Matrix.trace_fin_two_of, Z12.ev]
      linear_combination this
    rcases key' with h | h
    · rw [h, t]
    · rw [h, Matrix.trace_neg, t, neg_zero]

/-! ## The interior and the cochain -/

/-- The colour sum of a finitely supported function modulo two. -/
noncomputable def col : ((ℤ × ℤ) →₀ ZMod 2) →+ ZMod 2 × ZMod 2 :=
  Finsupp.liftAddHom fun h =>
    { toFun := fun z => (z * (uc ((h.1 - h.2 : ℤ) : ZMod 3)).1, z * (uc ((h.1 - h.2 : ℤ) : ZMod 3)).2)
      map_zero' := by simp
      map_add' := by intro a b; simp [add_mul] }

lemma col_single (h : ℤ × ℤ) : col (Finsupp.single h 1) = uc ((h.1 - h.2 : ℤ) : ZMod 3) := by
  simp [col]

lemma sc_step : ∀ p : ZMod 3, uc p = Sc p + Sc (p - 1) := by decide

/-- The part of the line through the hexagon `c` that sees an edge of `c`, cut off at the level
`m - n = -3 N`. -/
noncomputable def seg (N : ℕ) (c : ℤ × ℤ) : (ℤ × ℤ) →₀ ZMod 2 :=
  ∑ i ∈ Finset.range (c.1 - c.2 + 3 * N + 1).toNat, Finsupp.single (c.1 - i, c.2) 1

lemma seg_apply (N : ℕ) (c h : ℤ × ℤ) :
    seg N c h = if h.2 = c.2 ∧ h.1 ≤ c.1 ∧ -(3 * N : ℤ) ≤ h.1 - h.2 then 1 else 0 := by
  unfold seg
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  split_ifs with hc
  · rw [Finset.sum_eq_single (c.1 - h.1).toNat]
    · rw [if_pos]
      ext <;> simp <;> omega
    · intro b _ hb
      rw [if_neg]
      intro e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · intro hb
      simp only [Finset.mem_range, not_lt] at hb
      omega
  · apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro e
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp only [Finset.mem_range] at h1 h2 hb
    omega

lemma col_seg (N : ℕ) (c : ℤ × ℤ) (hc : -(3 * N : ℤ) ≤ c.1 - c.2 + 1) :
    col (seg N c) = Sc ((c.1 - c.2 : ℤ) : ZMod 3) := by
  have key : ∀ K : ℕ, col (∑ i ∈ Finset.range K, Finsupp.single (c.1 - (i : ℤ), c.2) 1) =
      Sc ((c.1 - c.2 : ℤ) : ZMod 3) + Sc ((c.1 - c.2 - K : ℤ) : ZMod 3) := by
    intro K
    induction K with
    | zero =>
      have : ∀ x : ZMod 2 × ZMod 2, 0 = x + x := by decide
      simpa using this _
    | succ K ih =>
      rw [Finset.sum_range_succ, map_add, ih, col_single, sc_step]
      have e1 : (((c.1 - K, c.2) : ℤ × ℤ).1 - ((c.1 - K, c.2) : ℤ × ℤ).2 : ℤ) =
        c.1 - c.2 - K := by simp only; ring
      have e2 : ((c.1 - c.2 - (K + 1 : ℕ) : ℤ) : ZMod 3) =
        ((c.1 - c.2 - K : ℤ) : ZMod 3) - 1 := by push_cast; ring
      rw [e1, e2]
      have : ∀ x y z : ZMod 2 × ZMod 2, x + y + (y + z) = x + z := by decide
      exact this _ _ _
  unfold seg
  rw [key]
  have e : (c.1 - c.2 - ((c.1 - c.2 + 3 * N + 1).toNat : ℤ) : ℤ) = 3 * (-N : ℤ) - 1 := by omega
  rw [e]
  have e3 : ((3 * (-N : ℤ) - 1 : ℤ) : ZMod 3) = 2 := by
    push_cast
    have : (3 : ZMod 3) = 0 := by decide
    rw [this, zero_mul]; decide
  rw [e3]
  have : Sc 2 = 0 := by decide
  rw [this, add_zero]

/-- Each edge either is the edge of a hexagon `c` that is crossed by the lines, or is crossed by
none of them. -/
lemma edge_cases {v w : ℤ × ℤ} (h : hexLattice.Adj v w) :
    (∃ c : ℤ × ℤ, (∀ g, Crosses g v w ↔ g.2 = c.2 ∧ g.1 ≤ c.1) ∧
      cochain v w = Sc ((c.1 - c.2 : ℤ) : ZMod 3) ∧
      (c.1 - c.2 = v.1 ∨ c.1 - c.2 = w.1) ∧
      ∀ n : ℤ, (v.1 - v.2 > -3 * n ∧ ¬ w.1 - w.2 > -3 * n ∨
        ¬ v.1 - v.2 > -3 * n ∧ w.1 - w.2 > -3 * n) ↔ n = c.2) ∨
    ((∀ g, ¬ Crosses g v w) ∧ cochain v w = 0 ∧
      ∀ n : ℤ, (v.1 - v.2 > -3 * n ↔ w.1 - w.2 > -3 * n)) := by
  obtain ⟨hv, hw, i, rfl⟩ := h
  obtain ⟨x, y⟩ := v
  unfold IsVertex at hv hw
  have hco : cochain (x, y) ((x, y) + dir i) = co i ((x : ℤ) : ZMod 3) := by
    unfold cochain co
    simp only [dir_ne]
    push_cast
    rfl
  rw [hco]
  fin_cases i
  · right
    simp only [dir, Fin.zero_eta, Matrix.cons_val_zero, Prod.mk_add_mk] at *
    refine ⟨?_, by simp [co], fun n => by omega⟩
    rintro ⟨m, n⟩ ⟨k, h⟩
    simp only [centre, Prod.mk_add_mk, Prod.mk.injEq] at h
    omega
  · right
    simp [dir] at *
    refine ⟨?_, by simp [co], fun n => by omega⟩
    rintro m n ⟨k, h⟩
    simp only [centre, Prod.mk_add_mk, Prod.mk.injEq] at h
    omega
  · left
    simp [dir] at *
    obtain ⟨n, hn⟩ : ∃ n, y - (x - 1) = 3 * n := ⟨(y - (x - 1)) / 3, by omega⟩
    refine ⟨x - 1 + n, n, ?_, ?_, Or.inr (by ring), fun n => by omega⟩
    · intro a b
      constructor
      · rintro ⟨k, h⟩
        simp only [centre, Prod.mk_add_mk, Prod.mk.injEq] at h
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨(x - 1 + n - a).toNat, Or.inl ?_⟩
        simp only [centre, Prod.mk_add_mk, Prod.mk.injEq]
        omega
    · simp [co]
  · right
    simp [dir] at *
    refine ⟨?_, by simp [co], fun n => by omega⟩
    rintro m n ⟨k, h⟩
    simp only [centre, Prod.mk_add_mk, Prod.mk.injEq] at h
    omega
  · right
    simp [dir] at *
    refine ⟨?_, by simp [co], fun n => by omega⟩
    rintro m n ⟨k, h⟩
    simp only [centre, Prod.mk_add_mk, Prod.mk.injEq] at h
    omega
  · left
    simp [dir] at *
    obtain ⟨n, hn⟩ : ∃ n, (y - 1) - x = 3 * n := ⟨((y - 1) - x) / 3, by omega⟩
    refine ⟨x + n, n, ?_, ?_, Or.inl (by ring), fun n => by omega⟩
    · intro a b
      constructor
      · rintro ⟨k, h⟩
        simp only [centre, Prod.mk_add_mk, Prod.mk.injEq] at h
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨(x + n - a).toNat, Or.inr ?_⟩
        simp only [centre, Prod.mk_add_mk, Prod.mk.injEq]
        omega
    · simp [co]

open Classical in
lemma crossings_cons {a b c : ℤ × ℤ} (h : hexLattice.Adj a b) (p : hexLattice.Walk b c)
    (g : ℤ × ℤ) :
    crossings (SimpleGraph.Walk.cons h p) g = crossings p g + if Crosses g a b then 1 else 0 := by
  simp [crossings, List.countP_cons]

/-- The side of the line `x - y = -3 n` on which a vertex lies. -/
def side (n : ℤ) (v : ℤ × ℤ) : ZMod 2 := if v.1 - v.2 > -3 * n then 1 else 0

lemma crossings_far {v w : ℤ × ℤ} (L : hexLattice.Walk v w) :
    ∃ N0 : ℕ, ∀ N ≥ N0,
      (∀ h : ℤ × ℤ, h.1 - h.2 < -(3 * N : ℤ) →
        (crossings L h : ZMod 2) = side h.2 v + side h.2 w) ∧
      ∃ G : (ℤ × ℤ) →₀ ZMod 2, (∀ h, G h = if -(3 * N : ℤ) ≤ h.1 - h.2
        then (crossings L h : ZMod 2) else 0) ∧ col G = cosum L := by
  induction L with
  | nil =>
    refine ⟨0, fun N _ => ⟨fun h _ => ?_, 0, fun h => ?_, ?_⟩⟩
    · have : ∀ x : ZMod 2, 0 = x + x := by decide
      simpa [crossings] using this _
    · simp [crossings]
    · simp [cosum]
  | @cons a b c h p ih =>
    obtain ⟨N0, ih⟩ := ih
    refine ⟨N0 + a.1.natAbs + b.1.natAbs, fun N hN => ?_⟩
    obtain ⟨ih1, G, ih2, ih3⟩ := ih N (by omega)
    simp only [crossings_cons, cosum]
    rcases edge_cases h with ⟨e, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · refine ⟨fun g hg => ?_, G + seg N e, fun g => ?_, ?_⟩
      · push_cast
        rw [ih1 g hg]
        simp only [h1]
        have h4 := h4 g.2
        have : (g.2 = e.2 ∧ g.1 ≤ e.1) ↔ g.2 = e.2 := by
          constructor
          · exact fun h => h.1
          · intro h; exact ⟨h, by omega⟩
        rw [if_congr this rfl rfl]
        unfold side
        have two : (1 : ZMod 2) + 1 = 0 := by decide
        by_cases c1 : a.1 - a.2 > -3 * g.2 <;> by_cases c2 : b.1 - b.2 > -3 * g.2 <;>
          by_cases c3 : g.2 = e.2 <;> by_cases c4 : c.1 - c.2 > -3 * g.2 <;>
          simp only [c1, c2, c3, not_true, not_false_iff, and_true, and_false, or_false, or_true,
            false_iff, iff_false, true_iff, iff_true, or_self] at h4 <;>
          first
            | exact absurd h4 (by tauto)
            | (simp only [if_pos c1, if_neg c1, if_pos c2, if_neg c2, if_pos c3, if_neg c3,
                if_pos c4, if_neg c4]; decide)
      · rw [Finsupp.add_apply, ih2, seg_apply]
        simp only [h1]
        by_cases c1 : -(3 * N : ℤ) ≤ g.1 - g.2 <;> simp [c1]
      · rw [map_add, ih3, col_seg _ _ (by omega), h2]
    · refine ⟨fun g hg => ?_, G, fun g => ?_, ?_⟩
      · simp only [h1, if_false, add_zero]
        rw [ih1 g hg]
        unfold side
        simp only [h3]
      · simp only [h1, if_false, add_zero]
        exact ih2 g
      · rw [h2, add_zero, ih3]

/-- The interior of a closed walk is finite, and its colour sum is the sum of the cochain. -/
lemma interior_finsupp {v : ℤ × ℤ} (L : hexLattice.Walk v v) :
    ∃ G : (ℤ × ℤ) →₀ ZMod 2, (∀ h, G h = 1 ↔ Inside L h) ∧ col G = cosum L := by
  obtain ⟨N, hN⟩ := crossings_far L
  obtain ⟨h1, G, h2, h3⟩ := hN N le_rfl
  refine ⟨G, fun h => ?_, h3⟩
  have e : G h = (crossings L h : ZMod 2) := by
    rw [h2]
    split_ifs with hc
    · rfl
    · rw [h1 h (by omega)]
      have : ∀ x : ZMod 2, 0 = x + x := by decide
      exact this _
  rw [e, Inside, ZMod.natCast_eq_one_iff_odd]

/-! ## The group of hexagons modulo tiles -/

/-- The indicator function of a tile. -/
noncomputable def ind (t : Tile) : (ℤ × ℤ) →₀ ℤ := ∑ h ∈ t.cells, Finsupp.single h 1

lemma ind_apply (t : Tile) (h : ℤ × ℤ) : ind t h = if h ∈ t.cells then 1 else 0 := by
  simp [ind, Finsupp.finset_sum_apply, Finsupp.single_apply]

lemma sum_bone {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ → M) (h : ℤ × ℤ) (i : Fin 6) :
    ∑ x ∈ (Tile.bone h i).cells, f x = f h + (f (h + nbr i) + f (h + nbr i + nbr i)) := by
  have a : ∀ i, nbr i ≠ 0 ∧ nbr i + nbr i ≠ 0 := by decide
  unfold Tile.cells
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp [(a i).1]
  · simp [add_assoc, (a i).1, (a i).2]

lemma sum_stone {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ → M) (h : ℤ × ℤ) (i : Fin 6) :
    ∑ x ∈ (Tile.stone h i).cells, f x = f h + (f (h + nbr i) + f (h + nbr (i + 1))) := by
  have a : ∀ i, nbr i ≠ 0 ∧ nbr i ≠ nbr (i + 1) := by decide
  unfold Tile.cells
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp [(a i).2]
  · simp [(a i).1, (a (i + 1)).1]

lemma sum_snake {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ → M) (h x y : ℤ × ℤ)
    (a : x ≠ 0 ∧ y ≠ 0 ∧ x + y ≠ 0 ∧ x + y + x ≠ 0 ∧ y + x ≠ 0) :
    ∑ g ∈ ({h, h + x, h + x + y, h + x + y + x} : Finset (ℤ × ℤ)), f g =
      f h + (f (h + x) + (f (h + x + y) + f (h + x + y + x))) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp [a1]
  · simp only [Finset.mem_insert, Finset.mem_singleton, add_assoc, add_right_inj]
    simp [a2, a5]
  · simp only [Finset.mem_insert, Finset.mem_singleton, add_assoc]
    simp only [left_eq_add]
    rw [← add_assoc x y x]
    simp [a1, a3, a4]

lemma nbr_snake : ∀ i : Fin 6,
    (nbr i ≠ 0 ∧ nbr (i + 1) ≠ 0 ∧ nbr i + nbr (i + 1) ≠ 0 ∧ nbr i + nbr (i + 1) + nbr i ≠ 0 ∧
      nbr (i + 1) + nbr i ≠ 0) ∧
    (nbr (i + 1) ≠ 0 ∧ nbr i ≠ 0 ∧ nbr (i + 1) + nbr i ≠ 0 ∧
      nbr (i + 1) + nbr i + nbr (i + 1) ≠ 0 ∧ nbr i + nbr (i + 1) ≠ 0) := by decide

/-- The colour sum modulo two of an integer valued function. -/
noncomputable def colZ : ((ℤ × ℤ) →₀ ℤ) →+ ZMod 2 × ZMod 2 :=
  Finsupp.liftAddHom fun h => zmultiplesHom _ (uc ((h.1 - h.2 : ℤ) : ZMod 3))

lemma colZ_single (h : ℤ × ℤ) (z : ℤ) :
    colZ (Finsupp.single h z) = z • uc ((h.1 - h.2 : ℤ) : ZMod 3) := by
  simp [colZ]

lemma colZ_ind (t : Tile) : colZ (ind t) = 0 := by
  unfold ind
  rw [map_sum]
  simp only [colZ_single, one_smul]
  have c1 : ∀ (i : Fin 6) (p : ZMod 3), uc p + (uc (p + ((nbr i).1 - (nbr i).2 : ℤ)) +
    uc (p + ((nbr i).1 - (nbr i).2 : ℤ) + ((nbr i).1 - (nbr i).2 : ℤ))) = 0 := by decide
  have c2 : ∀ (i : Fin 6) (p : ZMod 3), uc p + (uc (p + ((nbr i).1 - (nbr i).2 : ℤ)) +
    uc (p + ((nbr (i + 1)).1 - (nbr (i + 1)).2 : ℤ))) = 0 := by decide
  have c3 : ∀ (i : Fin 6) (p : ZMod 3), uc p + (uc (p + ((nbr i).1 - (nbr i).2 : ℤ)) +
    (uc (p + ((nbr i).1 - (nbr i).2 : ℤ) + ((nbr (i + 1)).1 - (nbr (i + 1)).2 : ℤ)) +
     uc (p + ((nbr i).1 - (nbr i).2 : ℤ) + ((nbr (i + 1)).1 - (nbr (i + 1)).2 : ℤ) +
      ((nbr i).1 - (nbr i).2 : ℤ)))) = 0 := by decide
  have c4 : ∀ (i : Fin 6) (p : ZMod 3), uc p + (uc (p + ((nbr (i + 1)).1 - (nbr (i + 1)).2 : ℤ)) +
    (uc (p + ((nbr (i + 1)).1 - (nbr (i + 1)).2 : ℤ) + ((nbr i).1 - (nbr i).2 : ℤ)) +
     uc (p + ((nbr (i + 1)).1 - (nbr (i + 1)).2 : ℤ) + ((nbr i).1 - (nbr i).2 : ℤ) +
      ((nbr (i + 1)).1 - (nbr (i + 1)).2 : ℤ)))) = 0 := by decide
  have ad : ∀ a b : ℤ × ℤ, (((a + b).1 - (a + b).2 : ℤ) : ZMod 3) =
      ((a.1 - a.2 : ℤ) : ZMod 3) + ((b.1 - b.2 : ℤ) : ZMod 3) := by
    intro a b
    simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  cases t with
  | bone h i => rw [sum_bone]; simp only [ad]; exact c1 i _
  | stone h i => rw [sum_stone]; simp only [ad]; exact c2 i _
  | snake h i =>
    unfold Tile.cells
    rw [sum_snake _ _ _ _ (nbr_snake i).1]; simp only [ad]; exact c3 i _
  | snake' h i =>
    unfold Tile.cells
    rw [sum_snake _ _ _ _ (nbr_snake i).2]; simp only [ad]; exact c4 i _

/-- The subgroup generated by the tiles. -/
noncomputable def TS : AddSubgroup ((ℤ × ℤ) →₀ ℤ) := AddSubgroup.closure (Set.range ind)

/-- The class of a hexagon modulo tiles. -/
noncomputable def cl (h : ℤ × ℤ) : ((ℤ × ℤ) →₀ ℤ) ⧸ TS := QuotientAddGroup.mk' TS (Finsupp.single h 1)

lemma cl_tile (t : Tile) : ∑ h ∈ t.cells, cl h = 0 := by
  unfold cl
  rw [← map_sum]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨t, rfl⟩)

lemma cl_diag (h : ℤ × ℤ) : cl (h + (1, 1)) = cl h := by
  have h1 := cl_tile (.stone h 0)
  have h2 := cl_tile (.stone (h + (1, 1)) 3)
  rw [sum_stone] at h1 h2
  have e1 : h + (1, 1) + nbr 3 = h + nbr (0 + 1) := by ext <;> simp [nbr]
  have e2 : h + (1, 1) + nbr (3 + 1) = h + nbr 0 := by
    have : nbr (3 + 1) = (0, -1) := by decide
    rw [this]; ext <;> simp [nbr]
  rw [e1, e2] at h2
  have : cl (h + (1, 1)) - cl h = 0 := by
    rw [← sub_self (0 : ((ℤ × ℤ) →₀ ℤ) ⧸ TS)]
    nth_rewrite 1 [← h2]
    rw [← h1]
    abel
  exact sub_eq_zero.mp this

lemma cl_three (h : ℤ × ℤ) : cl (h + (3, 0)) = cl h := by
  have h1 := cl_tile (.bone h 0)
  have h2 := cl_tile (.bone (h + nbr 0) 0)
  rw [sum_bone] at h1 h2
  have e : h + (3, 0) = h + nbr 0 + nbr 0 + nbr 0 := by ext <;> simp [nbr] <;> ring
  rw [e]
  have : cl (h + nbr 0 + nbr 0 + nbr 0) - cl h = 0 := by
    rw [← sub_self (0 : ((ℤ × ℤ) →₀ ℤ) ⧸ TS)]
    nth_rewrite 1 [← h2]
    rw [← h1]
    abel
  exact sub_eq_zero.mp this

lemma cl_color (h : ℤ × ℤ) : cl h = cl ((h.1 - h.2) % 3, 0) := by
  have p1 : Function.Periodic cl (1, 1) := cl_diag
  have p2 : Function.Periodic cl (3, 0) := cl_three
  have q1 := p1.zsmul h.2 ((h.1 - h.2) % 3, 0)
  have q2 := p2.zsmul ((h.1 - h.2) / 3) (((h.1 - h.2) % 3, 0) + h.2 • (1, 1))
  rw [← q1, ← q2]
  congr 1
  ext <;> simp <;> omega

lemma cl_sum : cl (0, 0) + (cl (1, 0) + cl (2, 0)) = 0 := by
  have := cl_tile (.bone (0, 0) 0)
  rw [sum_bone] at this
  simpa [nbr] using this

lemma cl_two (j : ℤ) (hj : j = 0 ∨ j = 1 ∨ j = 2) : cl (j, 0) + cl (j, 0) = 0 := by
  have s : ∀ i : Fin 6, i = 0 → ∀ h : ℤ × ℤ, cl h + (cl (h + (1, 0)) + (cl h + cl (h + (1, 0)))) = 0 := by
    rintro i rfl h
    have := cl_tile (.snake h 0)
    unfold Tile.cells at this
    rw [sum_snake _ _ _ _ (nbr_snake 0).1] at this
    have e0 : nbr 0 = (1, 0) := by decide
    have e1 : nbr (0 + 1) = (0, 1) := by decide
    rw [e0, e1] at this
    have e2 : h + (1, 0) + (0, 1) = h + (1, 1) := by rw [add_assoc]; rfl
    have e3 : h + (1, 1) + (1, 0) = h + (1, 0) + (1, 1) := by abel
    rw [e2, e3, cl_diag, cl_diag] at this
    exact this
  have a0 := s 0 rfl (0, 0)
  have a1 := s 0 rfl (1, 0)
  have a2 := s 0 rfl (2, 0)
  have e3 : cl (3, 0) = cl (0, 0) := by simpa using cl_three (0, 0)
  norm_num at a0 a1 a2
  rw [e3] at a2
  have t := cl_sum
  set x := cl (0, 0)
  set y := cl (1, 0)
  set z := cl (2, 0)
  have hz : z = -(x + y) := by
    rw [← sub_eq_zero, ← t]; abel
  rcases hj with rfl | rfl | rfl
  · change x + x = 0
    have : x + x = -(y + (z + (y + z))) := by rw [hz]; abel
    rw [this, a1, neg_zero]
  · change y + y = 0
    have : y + y = -(z + (x + (z + x))) := by rw [hz]; abel
    rw [this, a2, neg_zero]
  · change z + z = 0
    have : z + z = -(x + (y + (x + y))) := by rw [hz]; abel
    rw [this, a0, neg_zero]

lemma mk_eq (f : (ℤ × ℤ) →₀ ℤ) : ∃ a b : ℤ,
    QuotientAddGroup.mk' TS f = a • cl (0, 0) + b • cl (1, 0) ∧ colZ f = ((a : ZMod 2), (b : ZMod 2)) := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, b, h1, h2⟩ := hf
    obtain ⟨a', b', h1', h2'⟩ := hg
    refine ⟨a + a', b + b', ?_, ?_⟩
    · rw [map_add, h1, h1']; simp only [add_smul]; abel
    · rw [map_add, h2, h2']; simp
  | single h z =>
    have e : QuotientAddGroup.mk' TS (Finsupp.single h z) = z • cl h := by
      rw [cl, ← map_zsmul]; simp
    have hc : ((h.1 - h.2 : ℤ) : ZMod 3) = (((h.1 - h.2) % 3 : ℤ) : ZMod 3) := by simp
    rw [e, colZ_single, cl_color, hc]
    have hr : (h.1 - h.2) % 3 = 0 ∨ (h.1 - h.2) % 3 = 1 ∨ (h.1 - h.2) % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> rw [hr]
    · refine ⟨z, 0, by simp, ?_⟩
      have : uc ((0 : ℤ) : ZMod 3) = (1, 0) := by decide
      rw [this]; simp
    · refine ⟨0, z, by simp, ?_⟩
      have : uc ((1 : ℤ) : ZMod 3) = (0, 1) := by decide
      rw [this]; simp
    · refine ⟨-z, -z, ?_, ?_⟩
      · have : cl (2, 0) = -(cl (0, 0) + cl (1, 0)) := by
          rw [← sub_eq_zero, ← cl_sum]; abel
        rw [this]; simp only [smul_neg, smul_add, neg_smul]; abel
      · have : uc ((2 : ℤ) : ZMod 3) = (1, 1) := by decide
        rw [this]
        simp

lemma mem_TS {f : (ℤ × ℤ) →₀ ℤ} (hf : colZ f = 0) : f ∈ TS := by
  obtain ⟨a, b, h1, h2⟩ := mk_eq f
  rw [hf] at h2
  have ha : (a : ZMod 2) = 0 := (congrArg Prod.fst h2).symm
  have hb : (b : ZMod 2) = 0 := (congrArg Prod.snd h2).symm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  apply (QuotientAddGroup.eq_zero_iff f).1
  change QuotientAddGroup.mk' TS f = 0
  rw [h1]
  push_cast
  rw [mul_comm 2 a, mul_comm 2 b, mul_smul, mul_smul, two_smul, two_smul, cl_two 0 (by simp),
    cl_two 1 (by simp)]
  simp

/-- The total weight as a finitely supported function. -/
noncomputable def total (T : Multiset (Tile × ℤˣ)) : (ℤ × ℤ) →₀ ℤ :=
  (T.map fun t => (t.2 : ℤ) • ind t.1).sum

lemma total_apply (T : Multiset (Tile × ℤˣ)) (h : ℤ × ℤ) : total T h = weightAt T h := by
  induction T using Multiset.induction_on with
  | empty => simp [total, weightAt]
  | cons t T ih =>
    simp only [total, weightAt, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply] at ih ⊢
    rw [ih]
    simp [ind_apply]

lemma colZ_total (T : Multiset (Tile × ℤˣ)) : colZ (total T) = 0 := by
  induction T using Multiset.induction_on with
  | empty => simp [total]
  | cons t T ih =>
    simp only [total, Multiset.map_cons, Multiset.sum_cons, map_add, map_zsmul, colZ_ind] at ih ⊢
    rw [ih]; simp

lemma exists_total {f : (ℤ × ℤ) →₀ ℤ} (hf : f ∈ TS) : ∃ T, total T = f := by
  unfold TS at hf
  induction hf using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact ⟨{(t, 1)}, by simp [total]⟩
  | zero => exact ⟨0, by simp [total]⟩
  | add x y _ _ hx hy =>
    obtain ⟨T, rfl⟩ := hx
    obtain ⟨T', rfl⟩ := hy
    exact ⟨T + T', by simp [total]⟩
  | neg x _ hx =>
    obtain ⟨T, rfl⟩ := hx
    refine ⟨T.map fun t => (t.1, -t.2), ?_⟩
    simp [total, Multiset.map_map, Function.comp_def, Multiset.sum_map_neg']

/-! ## The positive result -/

lemma tiling_iff {v : ℤ × ℤ} (L : hexLattice.Walk v v) :
    (∃ T, IsSignedTiling L T) ↔ cosum L = 0 := by
  classical
  obtain ⟨G, h1, h2⟩ := interior_finsupp L
  let f : (ℤ × ℤ) →₀ ℤ := G.mapRange (fun z : ZMod 2 => (z.val : ℤ)) (by simp)
  have hval : ∀ z : ZMod 2, (z.val : ℤ) = if z = 1 then 1 else 0 := by decide
  have hf : ∀ h, f h = if Inside L h then 1 else 0 := by
    intro h
    simp only [f, Finsupp.mapRange_apply, hval, h1]
  have hcol : colZ f = cosum L := by
    rw [← h2]
    simp only [f]
    clear hf h1 h2 f
    unfold colZ col
    rw [Finsupp.liftAddHom_apply, Finsupp.liftAddHom_apply, Finsupp.sum_mapRange_index (by simp)]
    apply Finsupp.sum_congr
    intro h _
    have : ∀ (z : ZMod 2) (x : ZMod 2 × ZMod 2), (z.val : ℤ) • x = (z * x.1, z * x.2) := by decide
    simpa using this (G h) _
  rw [← hcol]
  constructor
  · rintro ⟨T, hT⟩
    have : f = total T := by
      ext h
      rw [total_apply, hT h, hf]
    rw [this, colZ_total]
  · intro h
    obtain ⟨T, hT⟩ := exists_total (mem_TS h)
    refine ⟨T, fun h => ?_⟩
    rw [← total_apply, hT, hf]

/-- **What is true in Conjecture 24.** Let `n = 3` or `n = 6`, let `ω` be a primitive `n`-th root
of unity and let `L` be a closed walk in the hexagonal lattice (in particular, a simple closed
loop). If `L` has no signed tiling by stones, bones and snakes, the contribution of `L` has trace
zero; if it has one, the contribution is `I` or `-I`. -/
theorem contribution_dichotomy {n : ℕ} (hn : n = 3 ∨ n = 6) {ω : ℂ} (hω : IsPrimitiveRoot ω n)
    {v : ℤ × ℤ} (L : hexLattice.Walk v v) :
    ((¬ ∃ T, IsSignedTiling L T) → (monodromy ω L).trace = 0) ∧
    ((∃ T, IsSignedTiling L T) → monodromy ω L = 1 ∨ monodromy ω L = -1) := by
  obtain ⟨h0, hu⟩ := omega_quad hn hω
  rw [tiling_iff]
  exact ⟨(closed_monodromy h0 hu L).2, (closed_monodromy h0 hu L).1⟩

/-! ## A bone is a signed sum of three stones -/

/-- The bone `(0,0), (0,1), (0,2)` as the sum of two stones minus a third one. -/
def threeStones : Multiset (Tile × ℤˣ) :=
  {(.stone (0, 0) 0, 1), (.stone (0, 1) 0, 1), (.stone (1, 1) 3, -1)}

lemma weight_threeStones (h : ℤ × ℤ) :
    weightAt threeStones h = if h.1 = 0 ∧ 0 ≤ h.2 ∧ h.2 ≤ 2 then 1 else 0 := by
  obtain ⟨m, n⟩ := h
  have e : ∀ i : Fin 6, nbr i = ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] i :=
    fun _ => rfl
  have e1 : nbr (0 + 1) = (0, 1) := by decide
  have e4 : nbr (3 + 1) = (0, -1) := by decide
  have e0 : nbr 0 = (1, 0) := by decide
  have e3 : nbr 3 = (-1, 0) := by decide
  simp only [weightAt, threeStones, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton, Tile.cells, e0, e1, e3, e4,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk_add_mk, Prod.mk.injEq, Units.val_one,
    Units.val_neg]
  norm_num
  split_ifs <;> omega

lemma stones_threeStones : stones threeStones = 3 := by
  simp [stones, threeStones, Tile.isStone, Multiset.insert_eq_cons, Multiset.countP_cons_of_pos,
    ← Multiset.cons_zero]

/-- The loop around the bone. -/
def boneLoop : hexLattice.Walk (1, -1) (1, -1) :=
  have ad : ∀ (v w : ℤ × ℤ), (¬ (3 : ℤ) ∣ v.1 - v.2) ∧ (¬ (3 : ℤ) ∣ w.1 - w.2) ∧
    (∃ i, w = v + dir i) → hexLattice.Adj v w := fun _ _ h => h
  .cons (v := (1, 0)) (ad _ _ (by decide)) <|
  .cons (v := (0, 1)) (ad _ _ (by decide)) <|
  .cons (v := (0, 2)) (ad _ _ (by decide)) <|
  .cons (v := (-1, 3)) (ad _ _ (by decide)) <|
  .cons (v := (-1, 4)) (ad _ _ (by decide)) <|
  .cons (v := (-2, 5)) (ad _ _ (by decide)) <|
  .cons (v := (-3, 5)) (ad _ _ (by decide)) <|
  .cons (v := (-3, 4)) (ad _ _ (by decide)) <|
  .cons (v := (-2, 3)) (ad _ _ (by decide)) <|
  .cons (v := (-2, 2)) (ad _ _ (by decide)) <|
  .cons (v := (-1, 1)) (ad _ _ (by decide)) <|
  .cons (v := (-1, 0)) (ad _ _ (by decide)) <|
  .cons (v := (0, -1)) (ad _ _ (by decide)) <|
  .cons (v := (1, -1)) (ad _ _ (by decide)) .nil

lemma boneLoop_isCycle : boneLoop.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [boneLoop, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
    decide
  · simp [boneLoop]
  · simp only [boneLoop, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons]
    decide

lemma boneLoop_shoelace : 0 < shoelace boneLoop := by
  simp [boneLoop, shoelace]

lemma boneLoop_inside (h : ℤ × ℤ) : Inside boneLoop h ↔ h.1 = 0 ∧ 0 ≤ h.2 ∧ h.2 ≤ 2 := by
  classical
  obtain ⟨m, n⟩ := h
  have cr : ∀ v w : ℤ × ℤ, Crosses (m, n) v w ↔
      (v.1 - 1 = w.1 ∧ v.2 + 1 = w.2 ∧ v.2 - v.1 + 1 = 3 * n ∧ m - n ≤ w.1) ∨
      (w.1 - 1 = v.1 ∧ w.2 + 1 = v.2 ∧ w.2 - w.1 + 1 = 3 * n ∧ m - n ≤ v.1) := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    constructor
    · rintro ⟨k, h⟩
      simp only [centre, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
      omega
    · intro h
      simp only at h
      rcases h with h | h
      · refine ⟨(c - (m - n)).toNat, Or.inl ?_⟩
        simp only [centre, Prod.mk_add_mk, Prod.mk.injEq]
        omega
      · refine ⟨(a - (m - n)).toNat, Or.inr ?_⟩
        simp only [centre, Prod.mk_add_mk, Prod.mk.injEq]
        omega
  unfold Inside boneLoop
  simp only [crossings_cons, cr]
  norm_num [crossings]
  rw [Nat.odd_iff]
  split_ifs <;> omega

lemma threeStones_tiling : IsSignedTiling boneLoop threeStones := by
  intro h
  rw [weight_threeStones]
  simp only [boneLoop_inside]

lemma boneLoop_monodromy {n : ℕ} (hn : n = 3 ∨ n = 6) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    monodromy ω boneLoop = 1 := by
  obtain ⟨h0, hu⟩ := omega_quad hn hω
  have st : ∀ (v w : ℤ × ℤ) (i : Fin 6), w = v + dir i →
      edgeMatrix ω v w = (Dm i).ev (Complex.I * ω) := by
    rintro v _ i rfl
    exact edge_ev h0 hu v i
  simp only [boneLoop, monodromy]
  rw [st (1, -1) (1, 0) 1 (by decide), st (1, 0) (0, 1) 2 (by decide),
    st (0, 1) (0, 2) 1 (by decide), st (0, 2) (-1, 3) 2 (by decide),
    st (-1, 3) (-1, 4) 1 (by decide), st (-1, 4) (-2, 5) 2 (by decide),
    st (-2, 5) (-3, 5) 3 (by decide), st (-3, 5) (-3, 4) 4 (by decide),
    st (-3, 4) (-2, 3) 5 (by decide), st (-2, 3) (-2, 2) 4 (by decide),
    st (-2, 2) (-1, 1) 5 (by decide), st (-1, 1) (-1, 0) 4 (by decide),
    st (-1, 0) (0, -1) 5 (by decide), st (0, -1) (1, -1) 0 (by decide),
    ← ev_one (Complex.I * ω)]
  simp only [← ev_mul hu]
  congr 1
  decide +kernel

/-- Conjecture 24 fails as printed: the loop around a bone contributes `I`, but it has a signed
tiling with three stones. -/
theorem solution : ¬ Statement := by
  intro H
  have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h := (H 3 (Or.inl rfl) _ hω _ boneLoop boneLoop_isCycle boneLoop_shoelace).2 _
    threeStones_tiling
  rw [boneLoop_monodromy (Or.inl rfl) hω, stones_threeStones] at h
  have := congrFun (congrFun h 0) 0
  norm_num at this

/-! ## The conjecture for a suitable signed tiling -/

/-- The bone minus its decomposition into three stones: weight zero everywhere, three stones. -/
def nullTiles : Multiset (Tile × ℤˣ) :=
  {(.bone (0, 0) 1, -1), (.stone (0, 0) 0, 1), (.stone (0, 1) 0, 1), (.stone (1, 1) 3, -1)}

lemma weight_nullTiles (h : ℤ × ℤ) : weightAt nullTiles h = 0 := by
  have h1 : weightAt nullTiles h = weightAt {(.bone (0, 0) 1, -1)} h + weightAt threeStones h := by
    simp [weightAt, nullTiles, threeStones, Multiset.insert_eq_cons]
  rw [h1, weight_threeStones]
  obtain ⟨m, n⟩ := h
  have e1 : nbr 1 = (0, 1) := by decide
  simp only [weightAt, Multiset.map_singleton, Multiset.sum_singleton, Tile.cells, e1,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk_add_mk, Prod.mk.injEq, Units.val_neg,
    Units.val_one]
  norm_num
  split_ifs <;> omega

/-- Conjecture 24 with "the signed tiling" read as "a suitable signed tiling": if `L` has a signed
tiling, then it has one whose number `s` of stones satisfies "contribution `= (-1)^s · I`". -/
theorem exists_signedTiling_with_sign {n : ℕ} (hn : n = 3 ∨ n = 6) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) {v : ℤ × ℤ} (L : hexLattice.Walk v v)
    (hT : ∃ T, IsSignedTiling L T) :
    ∃ T, IsSignedTiling L T ∧
      monodromy ω L = (-1 : ℂ) ^ stones T • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hd := (contribution_dichotomy hn hω L).2 hT
  obtain ⟨T, hT⟩ := hT
  have hT' : IsSignedTiling L (T + nullTiles) := by
    intro h
    have : weightAt (T + nullTiles) h = weightAt T h + weightAt nullTiles h := by
      simp [weightAt]
    rw [this, weight_nullTiles, add_zero, hT h]
  have hs : stones (T + nullTiles) = stones T + 3 := by
    have : stones nullTiles = 3 := by
      simp [stones, nullTiles, Tile.isStone, Multiset.insert_eq_cons, Multiset.countP_cons_of_pos,
        ← Multiset.cons_zero]
    rw [stones, Multiset.countP_add, ← stones, ← stones, this]
  rcases neg_one_pow_eq_or ℂ (stones T) with e | e <;> rcases hd with h | h
  · exact ⟨T, hT, by rw [h, e, one_smul]⟩
  · exact ⟨_, hT', by rw [h, hs, pow_add, e]; norm_num⟩
  · exact ⟨_, hT', by rw [h, hs, pow_add, e]; norm_num⟩
  · exact ⟨T, hT, by rw [h, e, neg_one_smul]⟩

end Swarm
