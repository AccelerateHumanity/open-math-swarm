import Mathlib

namespace Swarm

open Matrix

/-!
The hexagonal lattice (hexagons with horizontal top and bottom edges, as in the paper).
Points of the plane are written `(u, v)`, meaning `u * e₀ + v * e₆₀`, where `e₀` and `e₆₀` are unit
vectors at 0 and 60 degrees. In Cartesian coordinates this is `(u + v / 2, (√3 / 2) * v)`.
The points with `u ≡ v (mod 3)` are the centres of the hexagons,
all other integer points are the vertices of the lattice.
-/

/-- The six unit vectors at 0, 60, 120, 180, 240 and 300 degrees. -/
def units : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- The vertices of the hexagonal lattice: integer points that are not centres of hexagons. -/
def IsVertex (p : ℤ × ℤ) : Prop := ¬ (3 ∣ p.1 - p.2)

instance : DecidablePred IsVertex := fun p => inferInstanceAs (Decidable (¬ (3 ∣ p.1 - p.2)))

/-- The hexagonal lattice as a graph: two lattice vertices are adjacent when they are at distance
one (the centres of the hexagons are isolated points of this graph). -/
def hexGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := IsVertex p ∧ IsVertex q ∧ q - p ∈ units
  symm := ⟨by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h1, h2, h3⟩
    refine ⟨h2, h1, ?_⟩
    simp only [units, List.mem_cons, Prod.mk_sub_mk, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h3 ⊢
    omega⟩
  loopless := ⟨by
    rintro ⟨a, b⟩ ⟨_, _, h3⟩
    simp only [sub_self] at h3
    exact absurd h3 (by decide)⟩

instance : DecidableRel hexGraph.Adj := fun p q =>
  inferInstanceAs (Decidable (IsVertex p ∧ IsVertex q ∧ q - p ∈ units))

/-- Hexagons are named by pairs `(x, y)`: the hexagon `(x, y)` is reached from the hexagon `(0, 0)`
by `x` steps to the neighbour at 30 degrees and `y` steps to the neighbour straight above. -/
abbrev Hexagon := ℤ × ℤ

/-- The centre of a hexagon. -/
def centre (h : Hexagon) : ℤ × ℤ := (h.1 - h.2, h.1 + 2 * h.2)

/-- The step from a hexagon to its neighbour in direction `30 + 60 * i` degrees. -/
def nbr : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- The tiles. `stone a i`: the hexagon `a` and its neighbours in the consecutive directions `i`
and `i + 1` (three hexagons sharing a vertex). `bone a i`: three collinear adjacent hexagons,
from `a` in direction `i`. `snake a i left`: four hexagons in an "S" shape, from `a` by a step in
direction `i`, a step turned by 60 degrees (to the left or to the right), and again a step in
direction `i`. -/
inductive Tile
  | stone (a : Hexagon) (i : Fin 6)
  | bone (a : Hexagon) (i : Fin 6)
  | snake (a : Hexagon) (i : Fin 6) (left : Bool)
  deriving DecidableEq

/-- The set of hexagons of a tile. -/
def Tile.cells : Tile → Finset Hexagon
  | stone a i => {a, a + nbr i, a + nbr (i + 1)}
  | bone a i => {a, a + nbr i, a + nbr i + nbr i}
  | snake a i left =>
      let j := if left then i + 1 else i - 1
      {a, a + nbr i, a + nbr i + nbr j, a + nbr i + nbr j + nbr i}

/-- Is the tile a stone? -/
def Tile.isStone : Tile → Bool
  | stone _ _ => true
  | _ => false

/-- The signed crossing of the step from `p` to `q` with the vertical ray that goes up from the
centre `c` of a hexagon. This ray meets the lattice only in midpoints of horizontal edges. A step to
the left through the ray counts `+1`, a step to the right through the ray counts `-1`. (The
midpoint of `(u, v)` and `(u', v)` has Cartesian abscissa `(u + u' + v) / 2`.) -/
def crossing (c p q : ℤ × ℤ) : ℤ :=
  if p.2 = q.2 ∧ c.2 < p.2 ∧ p.1 + q.1 + p.2 = 2 * c.1 + c.2 then p.1 - q.1 else 0

/-- The winding number of a closed walk in the lattice around the centre of a hexagon. -/
def winding {v : ℤ × ℤ} (L : hexGraph.Walk v v) (h : Hexagon) : ℤ :=
  (L.darts.map fun d => crossing (centre h) d.fst d.snd).sum

/-- A hexagon is inside a closed loop when the loop winds around it. -/
def Inside {v : ℤ × ℤ} (L : hexGraph.Walk v v) (h : Hexagon) : Prop := winding L h ≠ 0

/-- A simple closed loop is counterclockwise when no winding number is negative. -/
def Counterclockwise {v : ℤ × ℤ} (L : hexGraph.Walk v v) : Prop := ∀ h, 0 ≤ winding L h

/-- A signed tiling of `L`: a finite collection of tiles, each with weight `+1` or `-1`, such that
the total weight is `1` at each hexagon inside `L` and `0` at each hexagon outside `L`. -/
def IsSignedTiling {v : ℤ × ℤ} (L : hexGraph.Walk v v) (T : Multiset (Tile × ℤˣ)) : Prop :=
  ∀ h : Hexagon,
    (Inside L h → (T.map fun t => if h ∈ t.1.cells then (t.2 : ℤ) else 0).sum = 1) ∧
    (¬ Inside L h → (T.map fun t => if h ∈ t.1.cells then (t.2 : ℤ) else 0).sum = 0)

/-- The number of stones used in a signed tiling. -/
def stones (T : Multiset (Tile × ℤˣ)) : ℕ := T.countP fun t => t.1.isStone = true

/-- The matrix `α` of the paper (Definition 11) at `a = ω`. -/
noncomputable def α (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * ω, 0; 0, 1 / (Complex.I * ω)]

/-- The matrix `β` of the paper (Definition 11) at `b = ω`. -/
noncomputable def β (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * ω, -Complex.I * ω - Complex.I / ω; 0, 1 / (Complex.I * ω)]

/-- The matrix `γ` of the paper (Definition 11) at `c = ω`. -/
noncomputable def γ (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / (Complex.I * ω), 0; -Complex.I * ω - Complex.I / ω, Complex.I * ω]

/-- The connection of the paper (Figure 11): the matrix of a step in the lattice, for the directions
0, 60, 120, 180, 240, 300 degrees (in this order) `γ⁻¹, α, β, γ, α⁻¹, β⁻¹`. -/
noncomputable def connection (ω : ℂ) (d : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if d = (1, 0) then (γ ω)⁻¹
  else if d = (0, 1) then α ω
  else if d = (-1, 1) then β ω
  else if d = (-1, 0) then γ ω
  else if d = (0, -1) then (α ω)⁻¹
  else if d = (1, -1) then (β ω)⁻¹
  else 1

/-- The product of the matrices of the steps of `L`, each new factor on the left. -/
noncomputable def monodromy (ω : ℂ) {v : ℤ × ℤ} (L : hexGraph.Walk v v) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (L.darts.map fun d => connection ω (d.snd - d.fst)).reverse.prod

/-- Conjecture 24 of L. Foster and B. Young, "The squish map and the SL_2 double dimer model"
(arXiv:2310.03230): let `n = 3` or `n = 6`, let `ω` be a primitive `n`-th root of unity and `L` a
simple closed loop of the hexagonal lattice, traversed counterclockwise. Then the contribution of
`L` is `0` (the trace of the product of the matrices along `L` vanishes) unless there exists a
signed tiling of `L` by stones, bones and snakes, in which case the contribution (the product of
the matrices) is `(-1)^s • I`, with `s` the number of stones used in the signed tiling. -/
def Statement : Prop :=
  ∀ n : ℕ, n = 3 ∨ n = 6 → ∀ ω : ℂ, IsPrimitiveRoot ω n →
    ∀ (v : ℤ × ℤ) (L : hexGraph.Walk v v), L.IsCycle → Counterclockwise L →
      ((¬ ∃ T, IsSignedTiling L T) → (monodromy ω L).trace = 0) ∧
      (∀ T, IsSignedTiling L T →
        monodromy ω L = (-1 : ℂ) ^ stones T • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- The variant in which `s` is the least number of stones in a signed tiling of `L`. -/
def MinimalVariant : Prop :=
  ∀ n : ℕ, n = 3 ∨ n = 6 → ∀ ω : ℂ, IsPrimitiveRoot ω n →
    ∀ (v : ℤ × ℤ) (L : hexGraph.Walk v v), L.IsCycle → Counterclockwise L →
      ∀ T, IsSignedTiling L T → (∀ T', IsSignedTiling L T' → stones T ≤ stones T') →
        monodromy ω L = (-1 : ℂ) ^ stones T • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The loop around the vertical bone, that is, the hexagons `(0,0), (0,1), (0,2)`. -/
def boneLoop : hexGraph.Walk (1, -1) (1, -1) :=
  .cons (v := (1, 0)) (by decide) <| .cons (v := (0, 1)) (by decide) <|
  .cons (v := (0, 2)) (by decide) <| .cons (v := (-1, 3)) (by decide) <|
  .cons (v := (-1, 4)) (by decide) <| .cons (v := (-2, 5)) (by decide) <|
  .cons (v := (-3, 5)) (by decide) <| .cons (v := (-3, 4)) (by decide) <|
  .cons (v := (-2, 3)) (by decide) <| .cons (v := (-2, 2)) (by decide) <|
  .cons (v := (-1, 1)) (by decide) <| .cons (v := (-1, 0)) (by decide) <|
  .cons (v := (0, -1)) (by decide) <| .cons (v := (1, -1)) (by decide) .nil

/-- The loop around the stone consisting of the hexagons `(0,0), (0,1), (-1,1)`. -/
def stoneLoop : hexGraph.Walk (1, -1) (1, -1) :=
  .cons (v := (1, 0)) (by decide) <| .cons (v := (0, 1)) (by decide) <|
  .cons (v := (0, 2)) (by decide) <| .cons (v := (-1, 3)) (by decide) <|
  .cons (v := (-2, 3)) (by decide) <| .cons (v := (-2, 2)) (by decide) <|
  .cons (v := (-3, 2)) (by decide) <| .cons (v := (-3, 1)) (by decide) <|
  .cons (v := (-2, 0)) (by decide) <| .cons (v := (-1, 0)) (by decide) <|
  .cons (v := (0, -1)) (by decide) <| .cons (v := (1, -1)) (by decide) .nil

/-- A signed tiling of the bone by three stones. -/
def boneTiling : Multiset (Tile × ℤˣ) :=
  {(.stone (0, 0) 1, 1), (.stone (0, 1) 1, 1), (.stone (0, 1) 2, -1)}

/-- A signed tiling of the stone by three bones and two snakes. -/
def stoneTiling : Multiset (Tile × ℤˣ) :=
  {(.bone (-2, 1) 0, 1), (.bone (-2, 0) 1, 1), (.bone (-2, 1) 1, -1),
    (.snake (0, 0) 2 false, 1), (.snake (-2, 0) 1 false, -1)}

lemma boneLoop_isCycle : boneLoop.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨by decide⟩, by simp [boneLoop], by decide⟩

lemma stoneLoop_isCycle : stoneLoop.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨by decide⟩, by simp [stoneLoop], by decide⟩

lemma winding_boneLoop (x y : ℤ) :
    winding boneLoop (x, y) = if x = 0 ∧ 0 ≤ y ∧ y ≤ 2 then 1 else 0 := by
  simp only [winding, boneLoop, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, crossing, centre]
  norm_num
  by_cases hx : x = 0
  · subst hx
    split_ifs <;> omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

lemma winding_stoneLoop (x y : ℤ) :
    winding stoneLoop (x, y) =
      if (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = -1 ∧ y = 1) then 1 else 0 := by
  simp only [winding, stoneLoop, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, crossing, centre]
  norm_num
  split_ifs <;> omega

lemma boneLoop_ccw : Counterclockwise boneLoop := by
  rintro ⟨x, y⟩
  rw [winding_boneLoop]
  split_ifs <;> norm_num

lemma stoneLoop_ccw : Counterclockwise stoneLoop := by
  rintro ⟨x, y⟩
  rw [winding_stoneLoop]
  split_ifs <;> norm_num

lemma boneTiling_isSignedTiling : IsSignedTiling boneLoop boneTiling := by
  rintro ⟨x, y⟩
  simp only [Inside, winding_boneLoop, boneTiling, Tile.cells, nbr]
  simp [Prod.ext_iff]
  constructor <;> intros <;> split_ifs <;> omega

lemma stoneTiling_box :
    ∀ t ∈ stoneTiling, t.1.cells ⊆ Finset.Icc (-2 : ℤ) 0 ×ˢ Finset.Icc (0 : ℤ) 3 := by decide

lemma stoneTiling_sum : ∀ h ∈ Finset.Icc (-2 : ℤ) 0 ×ˢ Finset.Icc (0 : ℤ) 3,
    (stoneTiling.map fun t => if h ∈ t.1.cells then (t.2 : ℤ) else 0).sum =
      if (h.1 = 0 ∧ h.2 = 0) ∨ (h.1 = 0 ∧ h.2 = 1) ∨ (h.1 = -1 ∧ h.2 = 1) then 1 else 0 := by
  decide

lemma stoneTiling_isSignedTiling : IsSignedTiling stoneLoop stoneTiling := by
  rintro ⟨x, y⟩
  have key : (stoneTiling.map fun t => if (x, y) ∈ t.1.cells then (t.2 : ℤ) else 0).sum =
      if (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = -1 ∧ y = 1) then 1 else 0 := by
    by_cases hb : (x, y) ∈ Finset.Icc (-2 : ℤ) 0 ×ˢ Finset.Icc (0 : ℤ) 3
    · exact stoneTiling_sum (x, y) hb
    · have h0 : (stoneTiling.map fun t => if (x, y) ∈ t.1.cells then (t.2 : ℤ) else 0) =
          stoneTiling.map fun _ => (0 : ℤ) :=
        Multiset.map_congr rfl fun t ht =>
          ite_eq_right fun hm => absurd (stoneTiling_box t ht hm) hb
      rw [h0, ite_eq_right]
      · simp
      · simp only [Finset.mem_product, Finset.mem_Icc] at hb
        omega
  rw [key]
  simp only [Inside, winding_stoneLoop]
  split_ifs <;> simp

lemma stones_boneTiling : stones boneTiling = 3 := by decide

lemma stones_stoneTiling : stones stoneTiling = 0 := by decide

section Matrices

variable {ω : ℂ}

lemma α_eq (h : ω ^ 2 + ω + 1 = 0) :
    α ω = !![Complex.I * ω, 0; 0, Complex.I * (1 + ω)] := by
  have h0 : ω ≠ 0 := by rintro rfl; norm_num at h
  have e : 1 / (Complex.I * ω) = Complex.I * (1 + ω) := by
    rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero h0)]
    linear_combination (-(1 + ω) * ω) * Complex.I_sq + h
  rw [α, e]

lemma β_eq (h : ω ^ 2 + ω + 1 = 0) :
    β ω = !![Complex.I * ω, Complex.I; 0, Complex.I * (1 + ω)] := by
  have h0 : ω ≠ 0 := by rintro rfl; norm_num at h
  have e : 1 / (Complex.I * ω) = Complex.I * (1 + ω) := by
    rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero h0)]
    linear_combination (-(1 + ω) * ω) * Complex.I_sq + h
  have e' : -Complex.I * ω - Complex.I / ω = Complex.I := by
    field_simp
    linear_combination -h
  rw [β, e, e']

lemma γ_eq (h : ω ^ 2 + ω + 1 = 0) :
    γ ω = !![Complex.I * (1 + ω), 0; Complex.I, Complex.I * ω] := by
  have h0 : ω ≠ 0 := by rintro rfl; norm_num at h
  have e : 1 / (Complex.I * ω) = Complex.I * (1 + ω) := by
    rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero h0)]
    linear_combination (-(1 + ω) * ω) * Complex.I_sq + h
  have e' : -Complex.I * ω - Complex.I / ω = Complex.I := by
    field_simp
    linear_combination -h
  rw [γ, e, e']

lemma αinv_eq (h : ω ^ 2 + ω + 1 = 0) :
    (α ω)⁻¹ = !![Complex.I * (1 + ω), 0; 0, Complex.I * ω] := by
  apply Matrix.inv_eq_right_inv
  rw [α_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination (ω * (1 + ω)) * Complex.I_sq - h

lemma βinv_eq (h : ω ^ 2 + ω + 1 = 0) :
    (β ω)⁻¹ = !![Complex.I * (1 + ω), -Complex.I; 0, Complex.I * ω] := by
  apply Matrix.inv_eq_right_inv
  rw [β_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination (ω * (1 + ω)) * Complex.I_sq - h

lemma γinv_eq (h : ω ^ 2 + ω + 1 = 0) :
    (γ ω)⁻¹ = !![Complex.I * ω, 0; -Complex.I, Complex.I * (1 + ω)] := by
  apply Matrix.inv_eq_right_inv
  rw [γ_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination (ω * (1 + ω)) * Complex.I_sq - h

/-- The two-step product `β α`. -/
lemma βα_eq (h : ω ^ 2 + ω + 1 = 0) : β ω * α ω = !![1 + ω, -(1 + ω); 0, -ω] := by
  rw [α_eq h, β_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ω ^ 2 * Complex.I_sq - h
  · linear_combination (1 + ω) * Complex.I_sq
  · linear_combination (1 + ω) ^ 2 * Complex.I_sq - h

/-- The two-step product `β⁻¹ α⁻¹`. -/
lemma βinvαinv_eq (h : ω ^ 2 + ω + 1 = 0) : (β ω)⁻¹ * (α ω)⁻¹ = !![-ω, ω; 0, 1 + ω] := by
  rw [αinv_eq h, βinv_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 + ω) ^ 2 * Complex.I_sq - h
  · linear_combination (-ω) * Complex.I_sq
  · linear_combination ω ^ 2 * Complex.I_sq - h

/-- The two-step product `α⁻¹ γ`. -/
lemma αinvγ_eq (h : ω ^ 2 + ω + 1 = 0) : (α ω)⁻¹ * γ ω = !![-ω, 0; -ω, 1 + ω] := by
  rw [αinv_eq h, γ_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 + ω) ^ 2 * Complex.I_sq - h
  · linear_combination ω * Complex.I_sq
  · linear_combination ω ^ 2 * Complex.I_sq - h

/-- The two-step product `γ⁻¹ β⁻¹`. -/
lemma γinvβinv_eq (h : ω ^ 2 + ω + 1 = 0) :
    (γ ω)⁻¹ * (β ω)⁻¹ = !![1, ω; 1 + ω, 0] := by
  rw [γinv_eq h, βinv_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (ω * (1 + ω)) * Complex.I_sq - h
  · linear_combination (-ω) * Complex.I_sq
  · linear_combination (-(1 + ω)) * Complex.I_sq
  · linear_combination (ω + ω ^ 2) * Complex.I_sq - h

lemma γinv_mul_γ (h : ω ^ 2 + ω + 1 = 0) : (γ ω)⁻¹ * γ ω = 1 := by
  rw [γinv_eq h, γ_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination (ω * (1 + ω)) * Complex.I_sq - h

lemma βα_cube (h : ω ^ 2 + ω + 1 = 0) : (β ω * α ω) * ((β ω * α ω) * (β ω * α ω)) = -1 := by
  have h2 : ω ^ 2 = -ω - 1 := by linear_combination h
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * h
  rw [βα_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [h2, h3] <;> ring

lemma βinvαinv_cube (h : ω ^ 2 + ω + 1 = 0) :
    ((β ω)⁻¹ * (α ω)⁻¹) * (((β ω)⁻¹ * (α ω)⁻¹) * ((β ω)⁻¹ * (α ω)⁻¹)) = -1 := by
  have h2 : ω ^ 2 = -ω - 1 := by linear_combination h
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * h
  rw [βinvαinv_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [h2, h3] <;> ring

/-- The product of the matrices around the bone is `I`. -/
lemma monodromy_boneLoop (h : ω ^ 2 + ω + 1 = 0) : monodromy ω boneLoop = 1 := by
  have e : monodromy ω boneLoop = (γ ω)⁻¹ *
      (((β ω)⁻¹ * (α ω)⁻¹) * (((β ω)⁻¹ * (α ω)⁻¹) * ((β ω)⁻¹ * (α ω)⁻¹))) * γ ω *
      ((β ω * α ω) * ((β ω * α ω) * (β ω * α ω))) := by
    simp [monodromy, boneLoop, connection, Matrix.mul_assoc]
  rw [e, βα_cube h, βinvαinv_cube h]
  simp [γinv_mul_γ h]

/-- The product of the matrices around the stone is `-I`. -/
lemma monodromy_stoneLoop (h : ω ^ 2 + ω + 1 = 0) : monodromy ω stoneLoop = -1 := by
  have e : monodromy ω stoneLoop =
      (((γ ω)⁻¹ * (β ω)⁻¹) * ((γ ω)⁻¹ * (β ω)⁻¹)) *
      (((α ω)⁻¹ * γ ω) * ((α ω)⁻¹ * γ ω)) * ((β ω * α ω) * (β ω * α ω)) := by
    simp [monodromy, stoneLoop, connection, Matrix.mul_assoc]
  have h2 : ω ^ 2 = -ω - 1 := by linear_combination h
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * h
  have h4 : ω ^ 4 = ω := by linear_combination ω * h3
  have h5 : ω ^ 5 = -ω - 1 := by linear_combination ω ^ 2 * h3 + h2
  have h6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * h3
  rw [e, βα_eq h, αinvγ_eq h, γinvβinv_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> (try simp only [h3, h4, h5, h6]) <;> (try ring_nf) <;> (try simp)

end Matrices

lemma exists_root : ∃ ω : ℂ, IsPrimitiveRoot ω 3 ∧ ω ^ 2 + ω + 1 = 0 := by
  refine ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num), ?_⟩
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h
  linear_combination h

/-- The loop around the stone also refutes the variant with the least number of stones: its
product is `-I`, but it has a signed tiling by three bones and two snakes, without stones. -/
theorem not_minimalVariant : ¬ MinimalVariant := by
  intro H
  obtain ⟨ω, hω, h⟩ := exists_root
  have h1 := H 3 (Or.inl rfl) ω hω _ stoneLoop stoneLoop_isCycle stoneLoop_ccw stoneTiling
    stoneTiling_isSignedTiling (fun T' _ => by rw [stones_stoneTiling]; exact Nat.zero_le _)
  rw [monodromy_stoneLoop h, stones_stoneTiling] at h1
  have h2 := congrFun (congrFun h1 0) 0
  norm_num at h2

/-- Conjecture 24 is false: the product around a bone is `I`, but the bone has a signed tiling by
three stones (two of weight `+1` and one of weight `-1`), for which the conjecture predicts
`(-1)^3 • I = -I`. -/
theorem solution : ¬ Statement := by
  intro H
  obtain ⟨ω, hω, h⟩ := exists_root
  have h1 := (H 3 (Or.inl rfl) ω hω _ boneLoop boneLoop_isCycle boneLoop_ccw).2 boneTiling
    boneTiling_isSignedTiling
  rw [monodromy_boneLoop h, stones_boneTiling] at h1
  have h2 := congrFun (congrFun h1 0) 0
  norm_num at h2

end Swarm
