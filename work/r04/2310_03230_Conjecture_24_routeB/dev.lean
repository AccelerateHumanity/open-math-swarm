import Mathlib

namespace Swarm

open Complex Matrix

/-- Points of the triangular lattice: `(a, b)` stands for `a • u + b • v`, where `u` and `v` are the unit
vectors in the directions of 60 and 120 degrees. -/
abbrev Pt := ℤ × ℤ

/-- The centres of the hexagons of the hexagonal lattice are the points `(a, b)` with `3 ∣ a - b`; a hexagon
("cell") is identified with its centre. -/
def IsCell (c : Pt) : Prop := (3 : ℤ) ∣ c.1 - c.2

/-- The vertices of the hexagonal lattice are the other points of the triangular lattice. -/
def IsVertex (v : Pt) : Prop := ¬ (3 : ℤ) ∣ v.1 - v.2

/-- The six unit vectors, in the directions 60, 120, 180, 240, 300, 0 degrees. -/
def units : Finset Pt := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

/-- Counterclockwise rotation by 60 degrees about the origin. -/
def rot (d : Pt) : Pt := (-d.2, d.1 + d.2)

/-- The hexagonal lattice as a graph: two vertices are adjacent when they differ by a unit vector.
(The centres of the hexagons are isolated points of this graph, so no cycle meets them.) -/
def hexGraph : SimpleGraph Pt where
  Adj v w := IsVertex v ∧ IsVertex w ∧ w - v ∈ units
  symm := ⟨by
    rintro v w ⟨hv, hw, h⟩
    refine ⟨hw, hv, ?_⟩
    have : v - w = -(w - v) := by abel
    rw [this]
    generalize w - v = d at h
    revert d
    decide⟩
  loopless := ⟨by
    rintro v ⟨_, _, h⟩
    rw [sub_self] at h
    revert h
    decide⟩

/-- The matrix `α` of the paper with `a = ω`. -/
noncomputable def matA (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![I * ω, 0; 0, 1 / (I * ω)]

/-- The matrix `β` of the paper with `b = ω`. -/
noncomputable def matB (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![I * ω, -I * ω - I / ω; 0, 1 / (I * ω)]

/-- The matrix `γ` of the paper with `c = ω`. -/
noncomputable def matC (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / (I * ω), 0; -I * ω - I / ω, I * ω]

/-- The connection of the paper (its Figure 11): an edge traversed in direction 60, 120, 180 degrees carries
`α`, `β`, `γ`, and the inverse matrix when it is traversed in the opposite direction. -/
noncomputable def conn (ω : ℂ) (d : Pt) : Matrix (Fin 2) (Fin 2) ℂ :=
  if d = (1, 0) then matA ω
  else if d = (0, 1) then matB ω
  else if d = (-1, 1) then matC ω
  else if d = (-1, 0) then (matA ω)⁻¹
  else if d = (0, -1) then (matB ω)⁻¹
  else if d = (1, -1) then (matC ω)⁻¹
  else 1

/-- The product of the connection along a walk; each new factor is written on the left. -/
noncomputable def hol (ω : ℂ) : ∀ {u v : Pt}, hexGraph.Walk u v → Matrix (Fin 2) (Fin 2) ℂ
  | _, _, .nil => 1
  | _, _, .cons (u := u) (v := x) _ p => hol ω p * conn ω (x - u)

/-- The hexagon on the left of the directed edge from `v` to `w`. -/
def leftCell (v w : Pt) : Pt := v + rot (w - v)

/-- The hexagon on the right of the directed edge from `v` to `w`, that is, on the left of its reverse. -/
def rightCell (v w : Pt) : Pt := leftCell w v

/-- The indicator function of a finite set of points. -/
def ind (S : Finset Pt) (c : Pt) : ℤ := if c ∈ S then 1 else 0

/-- The number of times that a walk traverses the edge from `v` to `w` in this direction. -/
def times {u u' : Pt} (p : hexGraph.Walk u u') (v w : Pt) : ℤ :=
  ((p.darts.map (fun d => d.toProd)).count (v, w) : ℤ)

/-- `R` is the finite set of hexagons inside the closed walk `p`, and `p` runs counterclockwise around it:
the edges of `p` have a hexagon of `R` on their left and a hexagon outside `R` on their right, and across
every other edge nothing changes. (At most one finite `R` has this property, see `encloses_unique`.) -/
def Encloses {u : Pt} (p : hexGraph.Walk u u) (R : Finset Pt) : Prop :=
  (∀ c ∈ R, IsCell c) ∧ ∀ v w : Pt, hexGraph.Adj v w →
    ind R (leftCell v w) - ind R (rightCell v w) = times p v w - times p w v

/-- The six vectors from the centre of a hexagon to the centres of the adjacent hexagons. -/
def cellSteps : Finset Pt := {(2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2)}

/-- A stone: three hexagons sharing a common vertex. -/
def IsStone (S : Finset Pt) : Prop :=
  ∃ c a : Pt, IsCell c ∧ a ∈ cellSteps ∧ S = {c, c + a, c + rot a}

/-- A bone: three collinear adjacent hexagons. -/
def IsBone (S : Finset Pt) : Prop :=
  ∃ c a : Pt, IsCell c ∧ a ∈ cellSteps ∧ S = {c, c + a, c + a + a}

/-- A snake: four hexagons in an "S" shape, that is, a chain of adjacent hexagons with steps `a, b, a`, where
the directions of `a` and `b` differ by 60 degrees (six orientations). -/
def IsSnake (S : Finset Pt) : Prop :=
  ∃ c a b : Pt, IsCell c ∧ a ∈ cellSteps ∧ (b = rot a ∨ a = rot b) ∧
    S = {c, c + a, c + a + b, c + a + b + a}

/-- The tiles: stones, bones and snakes. -/
def IsTile (S : Finset Pt) : Prop := IsStone S ∨ IsBone S ∨ IsSnake S

/-- A signed tiling of `R`: a finite collection of tiles with weights `+1` or `-1` (repetitions allowed) whose
total weight is `1` at each hexagon of `R` and `0` at each hexagon outside `R`. -/
def IsSignedTiling (T : Multiset (Finset Pt × ℤˣ)) (R : Finset Pt) : Prop :=
  (∀ x ∈ T, IsTile x.1) ∧
    ∀ c : Pt, (T.map (fun x => (x.2 : ℤ) * ind x.1 c)).sum = ind R c

open Classical in
/-- The number of stones used in a signed tiling. -/
noncomputable def stones (T : Multiset (Finset Pt × ℤˣ)) : ℕ := T.countP (fun x => IsStone x.1)

/-- Conjecture 24 of L. Foster and B. Young, "The squish map and the SL_2 double dimer model"
(arXiv:2310.03230): let `n = 3` or `n = 6`, let `ω` be a primitive `n`-th root of unity and let `p` be a
simple closed loop of the hexagonal lattice, run counterclockwise, with set `R` of hexagons inside.
The contribution of `p` is `0` (the matrix product has trace `0`) unless there is a signed tiling of `R` by
stones, bones and snakes, in which case the matrix product is `(-1)^s • 1`, with `s` the number of stones used
in the signed tiling. -/
def Statement : Prop :=
  ∀ n : ℕ, (n = 3 ∨ n = 6) → ∀ ω : ℂ, IsPrimitiveRoot ω n →
    ∀ (u : Pt) (p : hexGraph.Walk u u), p.IsCycle → ∀ R : Finset Pt, Encloses p R →
      ((¬ ∃ T, IsSignedTiling T R) → (hol ω p).trace = 0) ∧
      ∀ T, IsSignedTiling T R → hol ω p = (-1 : ℂ) ^ stones T • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-! ### Signed tilings -/

/-- Integer combinations of tiles, with the parity `b` of the number of stones. -/
def Comb (f : Pt → ℤ) : Prop :=
  ∃ T : Multiset (Finset Pt × ℤˣ), (∀ x ∈ T, IsTile x.1) ∧
    ∀ c : Pt, (T.map (fun x => (x.2 : ℤ) * ind x.1 c)).sum = f c

lemma Comb.zero : Comb 0 := ⟨0, by simp, by simp⟩

lemma Comb.add {f g : Pt → ℤ} (hf : Comb f) (hg : Comb g) : Comb (f + g) := by
  obtain ⟨T, h1, h2⟩ := hf
  obtain ⟨U, h3, h4⟩ := hg
  refine ⟨T + U, ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    exacts [h1 x h, h3 x h]
  · intro c
    simp only [Multiset.map_add, Multiset.sum_add, h2, h4, Pi.add_apply]

lemma Comb.neg {f : Pt → ℤ} (hf : Comb f) : Comb (-f) := by
  obtain ⟨T, h1, h2⟩ := hf
  refine ⟨T.map (fun x => (x.1, -x.2)), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact h1 y hy
  · intro c
    simp only [Multiset.map_map, Function.comp_def, Units.val_neg, neg_mul, Multiset.sum_map_neg', h2,
      Pi.neg_apply]

lemma Comb.sub {f g : Pt → ℤ} (hf : Comb f) (hg : Comb g) : Comb (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Comb.tile {S : Finset Pt} (h : IsTile S) : Comb (ind S) :=
  ⟨{(S, 1)}, by simpa using h, by simp⟩

/-- The indicator function of one hexagon. -/
def sg (c : Pt) : Pt → ℤ := ind {c}

lemma ind_insert {c : Pt} {S : Finset Pt} (h : c ∉ S) : ind (insert c S) = sg c + ind S := by
  funext x
  simp only [ind, sg, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply]
  by_cases hx : x = c
  · subst hx; simp [h]
  · simp [hx]

lemma comb_stone {c a : Pt} (hc : IsCell c) (ha : a ∈ cellSteps) :
    Comb (sg c + (sg (c + a) + sg (c + rot a))) := by
  have h := Comb.tile (Or.inl ⟨c, a, hc, ha, rfl⟩)
  have h1 : c ∉ ({c + a, c + rot a} : Finset Pt) ∧ c + a ∉ ({c + rot a} : Finset Pt) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, left_eq_add, add_right_inj]
    revert a; decide
  rwa [ind_insert h1.1, ind_insert h1.2] at h

lemma comb_snake {c a : Pt} (hc : IsCell c) (ha : a ∈ cellSteps) :
    Comb (sg c + (sg (c + a) + (sg (c + a + rot a) + sg (c + a + rot a + a)))) := by
  have h := Comb.tile (Or.inr (Or.inr ⟨c, a, rot a, hc, ha, Or.inl rfl, rfl⟩))
  have h1 : c ∉ ({c + a, c + a + rot a, c + a + rot a + a} : Finset Pt) ∧
      c + a ∉ ({c + a + rot a, c + a + rot a + a} : Finset Pt) ∧
      c + a + rot a ∉ ({c + a + rot a + a} : Finset Pt) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, left_eq_add, add_right_inj, add_assoc]
    revert a; decide
  rwa [ind_insert h1.1, ind_insert h1.2.1, ind_insert h1.2.2] at h

lemma comb_shift {c a : Pt} (hc : IsCell c) (ha : a ∈ cellSteps) :
    Comb (sg (c + (a + rot a)) - sg c) := by
  have hc' : IsCell (c + (a + rot a)) := by
    have : ∀ a ∈ cellSteps, (3 : ℤ) ∣ (a + rot a).1 - (a + rot a).2 := by decide
    have := this a ha
    simp only [IsCell, Prod.fst_add, Prod.snd_add] at *
    omega
  have ha' : -a ∈ cellSteps := by revert a; decide
  have h := (comb_stone hc' ha').sub (comb_stone hc ha)
  have e1 : c + (a + rot a) + -a = c + rot a := by abel
  have e2 : c + (a + rot a) + rot (-a) = c + a := by
    ext <;> simp [rot]; ring
  rw [e1, e2] at h
  convert h using 1
  abel

lemma comb_x (c : Pt) (hc : IsCell c) (k : ℤ) : Comb (sg (c + (3 * k, 0)) - sg c) := by
  induction k using Int.induction_on with
  | zero => simpa [← Prod.zero_eq_mk] using Comb.zero
  | succ i ih =>
    have h := comb_shift (c := c + (3 * (i : ℤ), 0)) (a := (2, -1))
      (by simp only [IsCell, Prod.fst_add, Prod.snd_add] at *; omega) (by decide)
    have e : c + (3 * (i : ℤ), 0) + ((2, -1) + rot (2, -1)) = c + (3 * ((i : ℤ) + 1), 0) := by
      ext <;> simp [rot]; ring
    rw [e] at h
    simpa using h.add ih
  | pred i ih =>
    have h := comb_shift (c := c + (3 * (-(i : ℤ) - 1), 0)) (a := (2, -1))
      (by simp only [IsCell, Prod.fst_add, Prod.snd_add] at *; omega) (by decide)
    have e : c + (3 * (-(i : ℤ) - 1), 0) + ((2, -1) + rot (2, -1)) = c + (3 * (-(i : ℤ)), 0) := by
      ext <;> simp [rot]; ring
    rw [e] at h
    simpa using ih.sub h

lemma comb_y (c : Pt) (hc : IsCell c) (k : ℤ) : Comb (sg (c + (0, 3 * k)) - sg c) := by
  induction k using Int.induction_on with
  | zero => simpa [← Prod.zero_eq_mk] using Comb.zero
  | succ i ih =>
    have h := comb_shift (c := c + (0, 3 * (i : ℤ))) (a := (1, 1))
      (by simp only [IsCell, Prod.fst_add, Prod.snd_add] at *; omega) (by decide)
    have e : c + (0, 3 * (i : ℤ)) + ((1, 1) + rot (1, 1)) = c + (0, 3 * ((i : ℤ) + 1)) := by
      ext <;> simp [rot]; ring
    rw [e] at h
    simpa using h.add ih
  | pred i ih =>
    have h := comb_shift (c := c + (0, 3 * (-(i : ℤ) - 1))) (a := (1, 1))
      (by simp only [IsCell, Prod.fst_add, Prod.snd_add] at *; omega) (by decide)
    have e : c + (0, 3 * (-(i : ℤ) - 1)) + ((1, 1) + rot (1, 1)) = c + (0, 3 * (-(i : ℤ))) := by
      ext <;> simp [rot]; ring
    rw [e] at h
    simpa using ih.sub h

/-- Modulo tiles a hexagon only depends on its colour, the residue of the first coordinate mod 3. -/
lemma comb_colour {c c' : Pt} (hc : IsCell c) (hc' : IsCell c') (h : c.1 % 3 = c'.1 % 3) :
    Comb (sg c - sg c') := by
  obtain ⟨p, q⟩ := c
  obtain ⟨p', q'⟩ := c'
  simp only [IsCell] at hc hc' h
  have h1 := comb_x (p', q') hc' ((p - p') / 3)
  have h2 := comb_y ((p', q') + (3 * ((p - p') / 3), 0))
    (by simp only [IsCell, Prod.fst_add, Prod.snd_add] at *; omega) ((q - q') / 3)
  have e : ((p', q') + (3 * ((p - p') / 3), 0) + (0, 3 * ((q - q') / 3)) : Pt) = (p, q) := by
    ext <;> simp <;> omega
  rw [e] at h2
  simpa using h2.add h1

lemma comb_012 : Comb (sg (0, 0) + sg (1, 1) + sg (2, 2)) := by
  have h := comb_stone (c := (0, 0)) (a := (2, -1)) (by decide) (by decide)
  have h2 := comb_colour (c := (2, 2)) (c' := (2, -1)) (by decide) (by decide) (by decide)
  have e1 : ((0, 0) + (2, -1) : Pt) = (2, -1) := by decide
  have e2 : ((0, 0) + rot (2, -1) : Pt) = (1, 1) := by decide
  rw [e1, e2] at h
  convert h.add h2 using 1
  abel

lemma comb_two_aux {c c' : Pt} (hc : IsCell c) (hc' : IsCell c') (h : c'.1 % 3 = (c.1 + 2) % 3) :
    Comb (sg c + sg c + (sg c' + sg c')) := by
  have h0 := comb_snake (c := c) (a := (2, -1)) hc (by decide)
  have h1 := comb_colour (c := c') (c' := c + (2, -1)) hc'
    (by simp only [IsCell, Prod.fst_add, Prod.snd_add] at *; omega) (by simp only [Prod.fst_add]; omega)
  have h2 := comb_colour (c := c) (c' := c + (2, -1) + rot (2, -1)) hc
    (by simp only [IsCell, Prod.fst_add, Prod.snd_add, rot] at *; omega)
    (by simp only [Prod.fst_add, rot]; omega)
  have h3 := comb_colour (c := c') (c' := c + (2, -1) + rot (2, -1) + (2, -1)) hc'
    (by simp only [IsCell, Prod.fst_add, Prod.snd_add, rot] at *; omega)
    (by simp only [Prod.fst_add, rot]; omega)
  convert ((h0.add h1).add h2).add h3 using 1
  abel

lemma comb_two0 : Comb (sg (0, 0) + sg (0, 0)) := by
  have h := comb_two_aux (c := (2, 2)) (c' := (1, 1)) (by decide) (by decide) (by decide)
  convert (comb_012.add comb_012).sub h using 1
  abel

lemma comb_two1 : Comb (sg (1, 1) + sg (1, 1)) := by
  have h := comb_two_aux (c := (0, 0)) (c' := (2, 2)) (by decide) (by decide) (by decide)
  convert (comb_012.add comb_012).sub h using 1
  abel

lemma comb_two2 : Comb (sg (2, 2) + sg (2, 2)) := by
  have h := comb_two_aux (c := (1, 1)) (c' := (0, 0)) (by decide) (by decide) (by decide)
  convert (comb_012.add comb_012).sub h using 1
  abel

/-- The Klein four-group, written additively. -/
abbrev V4 := ZMod 2 × ZMod 2

/-- The class in `V4` of a hexagon: the nonzero element that belongs to its colour. -/
def kap (c : Pt) : V4 := if c.1 % 3 = 0 then (1, 0) else if c.1 % 3 = 1 then (0, 1) else (1, 1)

/-- A representative of an element of `V4`. -/
def rep (z : V4) : Pt → ℤ :=
  if z = (0, 0) then 0 else if z = (1, 0) then sg (0, 0) else if z = (0, 1) then sg (1, 1) else sg (2, 2)

lemma v4_cases (z : V4) : z = (0, 0) ∨ z = (1, 0) ∨ z = (0, 1) ∨ z = (1, 1) := by
  revert z; decide

lemma rep_add (z y : V4) : Comb (rep z + rep y - rep (z + y)) := by
  have r0 : rep (0, 0) = 0 := by simp [rep]
  have r1 : rep (1, 0) = sg (0, 0) := by simp [rep]
  have r2 : rep (0, 1) = sg (1, 1) := by simp [rep]
  have r3 : rep (1, 1) = sg (2, 2) := by simp [rep]
  have t0 := comb_two0
  have t1 := comb_two1
  have t2 := comb_two2
  have s := comb_012
  have a1 : ((1, 0) + (1, 0) : V4) = (0, 0) := by decide
  have a2 : ((1, 0) + (0, 1) : V4) = (1, 1) := by decide
  have a3 : ((1, 0) + (1, 1) : V4) = (0, 1) := by decide
  have a4 : ((0, 1) + (1, 0) : V4) = (1, 1) := by decide
  have a5 : ((0, 1) + (0, 1) : V4) = (0, 0) := by decide
  have a6 : ((0, 1) + (1, 1) : V4) = (1, 0) := by decide
  have a7 : ((1, 1) + (1, 0) : V4) = (0, 1) := by decide
  have a8 : ((1, 1) + (0, 1) : V4) = (1, 0) := by decide
  have a9 : ((1, 1) + (1, 1) : V4) = (0, 0) := by decide
  have z0 : ((0, 0) : V4) = 0 := rfl
  rcases v4_cases z with rfl | rfl | rfl | rfl
  · rw [z0, zero_add, ← z0, r0]; simpa using Comb.zero
  all_goals rcases v4_cases y with rfl | rfl | rfl | rfl
  · rw [z0, add_zero, ← z0, r0]; simpa using Comb.zero
  · rw [a1, r0, r1]; simpa using t0
  · rw [a2, r1, r2, r3]; convert s.sub t2 using 1; abel
  · rw [a3, r1, r2, r3]; convert s.sub t1 using 1; abel
  · rw [z0, add_zero, ← z0, r0]; simpa using Comb.zero
  · rw [a4, r1, r2, r3]; convert s.sub t2 using 1; abel
  · rw [a5, r0, r2]; simpa using t1
  · rw [a6, r1, r2, r3]; convert s.sub t0 using 1; abel
  · rw [z0, add_zero, ← z0, r0]; simpa using Comb.zero
  · rw [a7, r1, r2, r3]; convert s.sub t1 using 1; abel
  · rw [a8, r1, r2, r3]; convert s.sub t0 using 1; abel
  · rw [a9, r0, r3]; simpa using t2

lemma comb_kap {c : Pt} (hc : IsCell c) : Comb (sg c - rep (kap c)) := by
  have h : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2 := by omega
  rcases h with h | h | h
  · have : rep (kap c) = sg (0, 0) := by simp [kap, rep, h]
    rw [this]; exact comb_colour hc (by decide) (by simp [h])
  · have : rep (kap c) = sg (1, 1) := by simp [kap, rep, h]
    rw [this]; exact comb_colour hc (by decide) (by simp [h])
  · have : rep (kap c) = sg (2, 2) := by simp [kap, rep, h]
    rw [this]; exact comb_colour hc (by decide) (by simp [h])

lemma comb_region (R : Finset Pt) (hR : ∀ c ∈ R, IsCell c) :
    Comb (ind R - rep (∑ c ∈ R, kap c)) := by
  induction R using Finset.induction_on with
  | empty =>
    have : ind ∅ - rep (∑ c ∈ (∅ : Finset Pt), kap c) = 0 := by
      funext x; simp [ind, rep, ← Prod.zero_eq_mk]
    rw [this]; exact Comb.zero
  | insert c S hc ih =>
    have h1 := ih (fun x hx => hR x (Finset.mem_insert_of_mem hx))
    have h2 := comb_kap (hR c (Finset.mem_insert_self c S))
    have h3 := rep_add (kap c) (∑ c ∈ S, kap c)
    rw [ind_insert hc, Finset.sum_insert hc]
    convert (h1.add h2).add h3 using 1
    abel

/-- If the class of a region vanishes then the region has a signed tiling. -/
lemma tilable_of_kap {R : Finset Pt} (hR : ∀ c ∈ R, IsCell c) (h : ∑ c ∈ R, kap c = 0) :
    ∃ T, IsSignedTiling T R := by
  have h1 := comb_region R hR
  have r0 : rep 0 = 0 := by simp [rep, ← Prod.zero_eq_mk]
  rw [h, r0, sub_zero] at h1
  exact h1

lemma kap_tile {S : Finset Pt} (h : IsTile S) : ∑ c ∈ S, kap c = 0 := by
  have key : ∀ c a : Pt, kap (c + a) = kap ((c.1 % 3, 0) + a) := by
    intro c a
    have : (c + a).1 % 3 = ((c.1 % 3, 0) + a : Pt).1 % 3 := by simp
    simp only [kap, this]
  have key0 : ∀ c : Pt, kap c = kap (c.1 % 3, 0) := by
    intro c; simp [kap]
  have h3 : ∀ c : Pt, c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2 := by intro c; omega
  rcases h with ⟨c, a, hc, ha, rfl⟩ | ⟨c, a, hc, ha, rfl⟩ | ⟨c, a, b, hc, ha, hb, rfl⟩
  · have h1 : c ∉ ({c + a, c + rot a} : Finset Pt) ∧ c + a ∉ ({c + rot a} : Finset Pt) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, left_eq_add, add_right_inj]
      revert a; decide
    rw [Finset.sum_insert h1.1, Finset.sum_insert h1.2, Finset.sum_singleton, key0 c, key c a,
      key c (rot a)]
    rcases h3 c with h | h | h <;> rw [h] <;> revert a <;> decide
  · have h1 : c ∉ ({c + a, c + (a + a)} : Finset Pt) ∧ c + a ∉ ({c + (a + a)} : Finset Pt) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, left_eq_add, add_right_inj]
      revert a; decide
    rw [add_assoc, Finset.sum_insert h1.1, Finset.sum_insert h1.2, Finset.sum_singleton, key0 c, key c a,
      key c (a + a)]
    rcases h3 c with h | h | h <;> rw [h] <;> revert a <;> decide
  · have hb' : b = rot a ∨ b = rot (rot (rot (rot (rot a)))) := by
      rcases hb with h | h
      · exact Or.inl h
      · right; rw [h]; ext <;> simp [rot]
    have h1 : c ∉ ({c + a, c + (a + b), c + (a + b + a)} : Finset Pt) ∧
        c + a ∉ ({c + (a + b), c + (a + b + a)} : Finset Pt) ∧
        c + (a + b) ∉ ({c + (a + b + a)} : Finset Pt) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, left_eq_add, add_right_inj]
      rcases hb' with rfl | rfl <;> clear hb <;> revert a <;> decide
    have e1 : c + a + b + a = c + (a + b + a) := by abel
    rw [e1, add_assoc c a b, Finset.sum_insert h1.1, Finset.sum_insert h1.2.1, Finset.sum_insert h1.2.2,
      Finset.sum_singleton, key0 c, key c a, key c (a + b), key c (a + b + a)]
    clear h1 e1
    rcases h3 c with h | h | h <;> rw [h] <;> rcases hb' with rfl | rfl <;> clear hb <;> revert a <;>
      decide

lemma sum_ind {S U : Finset Pt} (h : S ⊆ U) : ∑ c ∈ U, ind S c • kap c = ∑ c ∈ S, kap c := by
  simp only [ind, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 h]

/-- If a region has a signed tiling then its class vanishes. -/
lemma kap_of_tilable {R : Finset Pt} {T : Multiset (Finset Pt × ℤˣ)} (h : IsSignedTiling T R) :
    ∑ c ∈ R, kap c = 0 := by
  obtain ⟨h1, h2⟩ := h
  have key : ∀ (U : Finset Pt) (T : Multiset (Finset Pt × ℤˣ)), (∀ x ∈ T, IsTile x.1) →
      (∀ x ∈ T, x.1 ⊆ U) →
      ∑ c ∈ U, (T.map (fun x => (x.2 : ℤ) * ind x.1 c)).sum • kap c = 0 := by
    intro U T
    induction T using Multiset.induction_on with
    | empty => intros; simp
    | cons x T ih =>
      intro h1 h2
      have h3 := ih (fun y hy => h1 y (Multiset.mem_cons_of_mem hy))
        (fun y hy => h2 y (Multiset.mem_cons_of_mem hy))
      simp only [Multiset.map_cons, Multiset.sum_cons, add_smul, Finset.sum_add_distrib, h3, mul_smul]
      rw [← Finset.smul_sum, sum_ind (h2 x (Multiset.mem_cons_self x T)),
        kap_tile (h1 x (Multiset.mem_cons_self x T))]
      simp
  have h3 := key (R ∪ T.toFinset.biUnion (fun x => x.1)) T h1 (by
    intro x hx
    exact (Finset.subset_biUnion_of_mem (fun x : Finset Pt × ℤˣ => x.1)
      (Multiset.mem_toFinset.2 hx)).trans Finset.subset_union_right)
  simp only [h2] at h3
  rwa [sum_ind Finset.subset_union_left] at h3

end Swarm
