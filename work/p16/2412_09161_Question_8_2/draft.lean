import Mathlib

namespace Swarm

open Equiv

/-- A graph is `3`-connected if it has more than three vertices and stays connected after the
removal of any set of at most two vertices. -/
def ThreeConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 < Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce {v | v ∉ S}).Connected

/-- `σ` is a rotation system of the simple graph `G`: a permutation of the darts (oriented edges)
of `G` whose cycles are exactly the sets of darts leaving a common vertex. It records the cyclic
order in which the edges leave each vertex in a drawing on an oriented surface. -/
def IsRotation {V : Type} {G : SimpleGraph V} (σ : Perm G.Dart) : Prop :=
  ∀ d e : G.Dart, σ.SameCycle d e ↔ d.fst = e.fst

/-- The face permutation of a rotation system: walk along the dart `d`, then leave its end vertex
by the dart that follows the reversed dart in the rotation. Its cycles are the facial walks. -/
def facePerm {V : Type} {G : SimpleGraph V} (σ : Perm G.Dart) : Perm G.Dart :=
  (SimpleGraph.Dart.symm_involutive (G := G)).toPerm.trans σ

/-- The faces of the embedding given by `σ`: the cycles of the face permutation. -/
def Face {V : Type} {G : SimpleGraph V} (σ : Perm G.Dart) : Type :=
  Quotient (Perm.SameCycle.setoid (facePerm σ))

/-- The length of a face: the number of darts on its boundary walk. -/
noncomputable def Face.length {V : Type} {G : SimpleGraph V} {σ : Perm G.Dart} (f : Face σ) : ℕ :=
  Nat.card {d : G.Dart // (Quotient.mk (Perm.SameCycle.setoid (facePerm σ)) d : Face σ) = f}

/-- `σ` is a plane embedding of the connected graph `G`: a rotation system whose surface is the
sphere, that is, Euler's formula `|V| + |F| = |E| + 2` holds. -/
def IsPlaneEmbedding {V : Type} {G : SimpleGraph V} (σ : Perm G.Dart) : Prop :=
  G.Connected ∧ IsRotation σ ∧ Nat.card V + Nat.card (Face σ) = Nat.card G.edgeSet + 2

/-- There is a `3`-connected pentagulation of an `n`-gon with exactly `p` pentagons: a
`3`-connected simple plane graph with one face of length `n` such that the other faces
are `p` in number and all have length `5`. -/
def HasPentagulation (n p : ℕ) : Prop :=
  ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (σ : Perm G.Dart),
    ThreeConnected G ∧ IsPlaneEmbedding σ ∧
    ∃ f₀ : Face σ, f₀.length = n ∧ (∀ f : Face σ, f ≠ f₀ → f.length = 5) ∧
      Nat.card {f : Face σ // f ≠ f₀} = p

/-- `Pg n` is the least number of pentagons in a `3`-connected pentagulation of an `n`-gon. -/
noncomputable def Pg (n : ℕ) : ℕ := sInf {p | HasPentagulation n p}

/-- M. Kabenyuk, "Minimal pentagulations of n-gons", arXiv:2412.09161, Question 8.2 asks for
`Pg(13)`, the least number of pentagons in a `3`-connected pentagulation of a `13`-gon. The paper
proves (by computer, Theorems 1.2 and 1.3) that `Pg(13)` is `27` or `29`, so the question is
whether `27` pentagons suffice. This statement says that they do. With the lower bound
`27 ≤ Pg(13)` of the paper, which is not proved in this file, it gives `Pg(13) = 27`
(see `Pg_thirteen_of_lower_bound`). -/
def Statement : Prop := HasPentagulation 13 27

/-- The witness: row `v` lists the neighbours of vertex `v` in cyclic order. -/
def rotTable : List (List ℕ) :=
  [[1, 12, 15],
   [0, 13, 2],
   [1, 16, 3],
   [2, 18, 4],
   [3, 20, 5],
   [4, 15, 6],
   [5, 23, 7],
   [6, 33, 8],
   [7, 36, 9],
   [8, 45, 10],
   [9, 39, 11],
   [10, 34, 12],
   [0, 11, 25],
   [1, 14, 17],
   [13, 15, 26],
   [0, 24, 5, 22, 14],
   [2, 17, 19],
   [13, 28, 16],
   [3, 19, 21],
   [16, 29, 18],
   [4, 21, 22],
   [18, 30, 20],
   [15, 20, 27],
   [6, 24, 31],
   [15, 25, 23],
   [12, 32, 24],
   [14, 27, 28],
   [22, 30, 26],
   [17, 26, 29],
   [19, 28, 30],
   [21, 29, 27],
   [23, 32, 33],
   [25, 34, 31],
   [7, 31, 35, 37],
   [11, 38, 35, 32],
   [33, 34, 40],
   [8, 37, 43],
   [33, 42, 36],
   [34, 39, 41],
   [10, 46, 38],
   [35, 41, 42],
   [38, 47, 40],
   [37, 40, 44],
   [36, 44, 45],
   [42, 47, 43],
   [9, 43, 46],
   [39, 45, 47],
   [41, 46, 44]]

/-- Row `v` lists the indices of the faces to which the darts from `v` belong; `0` is the `13`-gon. -/
def faceTable : List (List ℕ) :=
  [[1, 0, 7],
   [0, 1, 2],
   [0, 2, 3],
   [0, 3, 4],
   [0, 4, 5],
   [0, 5, 6],
   [0, 6, 15],
   [0, 15, 18],
   [0, 18, 23],
   [0, 23, 24],
   [0, 24, 19],
   [0, 19, 16],
   [7, 0, 16],
   [2, 1, 9],
   [9, 1, 8],
   [1, 7, 6, 5, 8],
   [3, 2, 10],
   [2, 9, 10],
   [4, 3, 11],
   [3, 10, 11],
   [5, 4, 12],
   [4, 11, 12],
   [8, 5, 12],
   [15, 6, 14],
   [6, 7, 14],
   [7, 16, 14],
   [9, 8, 13],
   [8, 12, 13],
   [10, 9, 13],
   [11, 10, 13],
   [12, 11, 13],
   [15, 14, 17],
   [14, 16, 17],
   [18, 15, 17, 21],
   [16, 19, 20, 17],
   [21, 17, 20],
   [23, 18, 22],
   [18, 21, 22],
   [20, 19, 25],
   [19, 24, 25],
   [21, 20, 26],
   [20, 25, 26],
   [22, 21, 26],
   [23, 22, 27],
   [22, 26, 27],
   [24, 23, 27],
   [25, 24, 27],
   [26, 25, 27]]

/-- Row `a` holds `s`, `t` and an st-numbering of the graph without vertex `a` (`99` at `a`). -/
def stTable : List (ℕ × ℕ × List ℕ) :=
  [(1, 2, [99, 0, 46, 39, 32, 31, 30, 23, 22, 9, 8, 7, 6, 1, 2, 3, 45, 44, 38, 37, 33, 34, 40, 29, 4, 5, 42, 41, 43, 36, 35, 28, 27, 17, 26, 16, 20, 18, 25, 24, 14, 15, 13, 11, 12, 10, 21, 19]),
   (0, 12, [0, 99, 11, 12, 18, 19, 20, 21, 22, 23, 24, 36, 46, 3, 2, 1, 5, 4, 10, 6, 17, 9, 16, 43, 44, 45, 14, 15, 13, 7, 8, 42, 34, 41, 33, 31, 39, 40, 26, 25, 28, 27, 29, 38, 30, 37, 35, 32]),
   (0, 1, [0, 46, 99, 20, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 28, 29, 21, 22, 31, 30, 32, 16, 42, 41, 26, 25, 27, 23, 24, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 28, 99, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 24, 25, 22, 23, 20, 21, 32, 16, 42, 41, 27, 31, 26, 29, 30, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 40, 39, 99, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 29, 38, 37, 33, 34, 31, 32, 30, 16, 28, 27, 43, 42, 36, 35, 41, 15, 26, 7, 25, 14, 19, 8, 24, 23, 13, 12, 9, 20, 10, 21, 22, 11]),
   (0, 1, [0, 46, 39, 32, 31, 99, 16, 6, 5, 4, 3, 2, 1, 45, 44, 28, 38, 37, 33, 34, 30, 40, 29, 17, 27, 26, 43, 42, 36, 35, 41, 15, 25, 7, 24, 14, 18, 8, 23, 22, 13, 12, 9, 19, 10, 20, 21, 11]),
   (0, 1, [0, 46, 43, 42, 41, 40, 99, 6, 5, 4, 3, 2, 1, 45, 44, 27, 34, 35, 33, 32, 39, 37, 28, 16, 26, 25, 38, 29, 36, 31, 30, 15, 24, 7, 23, 14, 17, 8, 22, 21, 13, 12, 9, 18, 10, 19, 20, 11]),
   (0, 1, [0, 46, 33, 32, 19, 18, 17, 99, 5, 4, 3, 2, 1, 45, 44, 43, 27, 26, 30, 28, 20, 21, 31, 16, 42, 41, 25, 29, 24, 23, 22, 15, 40, 14, 39, 12, 6, 7, 38, 37, 9, 10, 8, 34, 13, 35, 36, 11]),
   (0, 1, [0, 46, 31, 30, 17, 16, 14, 13, 99, 4, 3, 2, 1, 45, 44, 43, 25, 24, 28, 26, 18, 19, 29, 15, 42, 41, 23, 27, 22, 21, 20, 32, 40, 9, 39, 10, 7, 8, 38, 37, 11, 12, 33, 6, 34, 5, 36, 35]),
   (0, 1, [0, 46, 29, 28, 15, 14, 11, 10, 9, 99, 3, 2, 1, 45, 44, 43, 23, 22, 26, 24, 16, 17, 27, 12, 42, 41, 21, 25, 20, 19, 18, 13, 40, 30, 39, 31, 8, 33, 38, 4, 32, 37, 34, 7, 35, 6, 5, 36]),
   (0, 1, [0, 46, 31, 30, 17, 16, 14, 13, 9, 8, 99, 2, 1, 45, 44, 43, 25, 24, 28, 26, 18, 19, 29, 15, 42, 41, 23, 27, 22, 21, 20, 39, 40, 38, 3, 37, 10, 11, 4, 5, 36, 35, 12, 32, 33, 7, 6, 34]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 15, 9, 8, 7, 99, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 41, 42, 2, 24, 28, 23, 22, 21, 40, 3, 39, 4, 38, 10, 14, 5, 6, 37, 36, 13, 11, 12, 33, 34, 35]),
   (0, 1, [0, 46, 43, 42, 41, 40, 39, 34, 33, 32, 31, 30, 99, 45, 44, 1, 8, 9, 7, 6, 13, 11, 2, 38, 14, 15, 12, 3, 10, 5, 4, 37, 16, 36, 17, 35, 24, 25, 18, 29, 28, 19, 26, 22, 21, 23, 27, 20]),
   (0, 1, [0, 46, 45, 44, 43, 42, 19, 18, 5, 4, 3, 2, 1, 99, 29, 28, 38, 37, 35, 36, 41, 34, 40, 16, 27, 26, 30, 39, 31, 32, 33, 15, 25, 14, 24, 12, 6, 7, 23, 22, 9, 10, 8, 17, 13, 20, 21, 11]),
   (0, 1, [0, 46, 45, 44, 43, 42, 19, 18, 5, 4, 3, 2, 1, 37, 99, 28, 34, 33, 36, 35, 41, 40, 29, 16, 27, 26, 31, 30, 32, 38, 39, 15, 25, 14, 24, 12, 6, 7, 23, 22, 9, 10, 8, 17, 13, 20, 21, 11]),
   (0, 1, [0, 46, 45, 44, 29, 28, 27, 19, 18, 4, 3, 2, 1, 40, 39, 99, 37, 38, 43, 36, 30, 42, 31, 26, 25, 24, 33, 32, 34, 35, 41, 13, 23, 12, 22, 11, 16, 14, 21, 20, 9, 10, 8, 6, 7, 5, 17, 15]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 99, 26, 29, 27, 20, 21, 30, 16, 42, 41, 25, 28, 24, 23, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 27, 99, 29, 26, 20, 21, 30, 16, 42, 41, 25, 28, 24, 23, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 28, 26, 99, 27, 20, 21, 30, 16, 42, 41, 25, 29, 24, 23, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 27, 26, 29, 99, 20, 21, 30, 16, 42, 41, 25, 28, 24, 23, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 20, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 31, 28, 21, 30, 99, 22, 25, 16, 42, 41, 26, 24, 27, 29, 23, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 27, 28, 26, 25, 20, 99, 21, 16, 42, 41, 30, 22, 29, 24, 23, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 27, 26, 30, 29, 20, 21, 99, 16, 42, 41, 24, 23, 25, 28, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 99, 42, 41, 24, 28, 23, 22, 21, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 42, 41, 28, 27, 26, 18, 17, 4, 3, 2, 1, 45, 44, 43, 36, 35, 39, 37, 29, 30, 40, 25, 99, 22, 34, 38, 33, 32, 31, 24, 23, 12, 21, 11, 15, 13, 20, 19, 9, 10, 8, 6, 7, 5, 16, 14]),
   (0, 1, [0, 46, 33, 32, 19, 18, 17, 16, 5, 4, 3, 2, 1, 45, 44, 43, 27, 26, 30, 28, 20, 21, 31, 41, 42, 99, 25, 29, 24, 23, 22, 40, 39, 14, 38, 12, 6, 7, 37, 36, 9, 10, 8, 15, 13, 34, 35, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 20, 21, 30, 16, 42, 41, 99, 28, 24, 23, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 27, 26, 29, 28, 20, 21, 30, 16, 42, 41, 25, 99, 24, 23, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 25, 26, 29, 24, 20, 21, 30, 16, 42, 41, 28, 27, 99, 23, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 27, 26, 29, 28, 20, 21, 30, 16, 42, 41, 24, 23, 25, 99, 22, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 19, 18, 17, 6, 5, 4, 3, 2, 1, 45, 44, 43, 29, 28, 22, 23, 20, 21, 30, 16, 42, 41, 26, 27, 25, 24, 99, 15, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 18, 17, 15, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 16, 42, 41, 24, 28, 23, 22, 21, 99, 40, 7, 39, 14, 33, 8, 38, 37, 13, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 33, 32, 19, 18, 17, 16, 15, 4, 3, 2, 1, 45, 44, 43, 27, 26, 30, 28, 20, 21, 31, 40, 42, 41, 25, 29, 24, 23, 22, 39, 99, 38, 36, 37, 13, 11, 35, 34, 9, 10, 8, 6, 7, 5, 14, 12]),
   (0, 1, [0, 46, 25, 24, 11, 10, 7, 6, 5, 4, 3, 2, 1, 45, 44, 43, 19, 18, 22, 20, 12, 13, 23, 8, 42, 41, 17, 21, 16, 15, 14, 9, 40, 99, 39, 32, 26, 27, 38, 37, 29, 30, 28, 34, 33, 35, 36, 31]),
   (0, 1, [0, 46, 40, 39, 26, 25, 24, 23, 22, 21, 3, 2, 1, 45, 44, 43, 34, 33, 37, 35, 27, 28, 38, 17, 42, 41, 32, 36, 31, 30, 29, 15, 16, 14, 99, 13, 11, 12, 5, 4, 7, 6, 8, 10, 9, 20, 19, 18]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 15, 42, 41, 24, 28, 23, 22, 21, 14, 40, 7, 39, 99, 33, 8, 38, 37, 10, 11, 9, 34, 13, 35, 36, 12]),
   (0, 1, [0, 46, 34, 33, 20, 19, 18, 6, 5, 4, 3, 2, 1, 45, 44, 43, 28, 27, 31, 29, 21, 22, 32, 17, 42, 41, 26, 30, 25, 24, 23, 16, 40, 7, 39, 15, 99, 8, 38, 37, 14, 12, 9, 13, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 15, 42, 41, 24, 28, 23, 22, 21, 14, 40, 7, 39, 8, 33, 99, 38, 37, 9, 13, 10, 34, 11, 35, 36, 12]),
   (0, 1, [0, 46, 38, 37, 24, 23, 22, 21, 20, 19, 3, 2, 1, 45, 44, 43, 32, 31, 35, 33, 25, 26, 36, 14, 42, 41, 30, 34, 29, 28, 27, 13, 40, 12, 39, 15, 11, 10, 99, 4, 8, 7, 9, 17, 16, 18, 5, 6]),
   (0, 1, [0, 46, 38, 37, 24, 23, 22, 21, 20, 4, 3, 2, 1, 45, 44, 43, 32, 31, 35, 33, 25, 26, 36, 14, 42, 41, 30, 34, 29, 28, 27, 13, 40, 12, 39, 15, 19, 11, 16, 99, 9, 8, 10, 18, 17, 5, 6, 7]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 15, 42, 41, 24, 28, 23, 22, 21, 14, 40, 7, 39, 13, 33, 8, 38, 37, 99, 12, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 15, 42, 41, 24, 28, 23, 22, 21, 14, 40, 7, 39, 13, 33, 8, 38, 37, 12, 99, 9, 34, 10, 35, 36, 11]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 15, 42, 41, 24, 28, 23, 22, 21, 14, 40, 7, 39, 9, 33, 8, 38, 37, 10, 11, 99, 34, 13, 35, 36, 12]),
   (0, 1, [0, 46, 34, 33, 20, 19, 18, 17, 5, 4, 3, 2, 1, 45, 44, 43, 28, 27, 31, 29, 21, 22, 32, 16, 42, 41, 26, 30, 25, 24, 23, 15, 40, 14, 39, 13, 6, 7, 38, 37, 12, 11, 8, 99, 9, 35, 36, 10]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 15, 42, 41, 24, 28, 23, 22, 21, 14, 40, 7, 39, 13, 33, 8, 38, 37, 10, 11, 9, 34, 99, 35, 36, 12]),
   (0, 1, [0, 46, 36, 35, 22, 21, 20, 19, 5, 4, 3, 2, 1, 45, 44, 43, 30, 29, 33, 31, 23, 24, 34, 18, 42, 41, 28, 32, 27, 26, 25, 17, 40, 16, 39, 13, 6, 15, 38, 37, 12, 11, 14, 7, 8, 99, 10, 9]),
   (0, 1, [0, 46, 36, 35, 22, 21, 20, 19, 18, 4, 3, 2, 1, 45, 44, 43, 30, 29, 33, 31, 23, 24, 34, 14, 42, 41, 28, 32, 27, 26, 25, 13, 40, 12, 39, 11, 17, 16, 38, 37, 10, 9, 15, 6, 7, 5, 99, 8]),
   (0, 1, [0, 46, 32, 31, 18, 17, 16, 6, 5, 4, 3, 2, 1, 45, 44, 43, 26, 25, 29, 27, 19, 20, 30, 15, 42, 41, 24, 28, 23, 22, 21, 14, 40, 7, 39, 13, 33, 8, 38, 37, 11, 12, 9, 34, 10, 35, 36, 99])]

/-- neighbours of `v` in cyclic order -/
def nb (v : ℕ) : List ℕ := rotTable.getD v []

/-- the entry of `l` cyclically after `x` -/
def nextIn (l : List ℕ) (x : ℕ) : ℕ := l.getD ((l.idxOf x + 1) % l.length) 0

/-- the entry of `l` cyclically before `x` -/
def prevIn (l : List ℕ) (x : ℕ) : ℕ := l.getD ((l.idxOf x + l.length - 1) % l.length) 0

/-- index of the face containing the dart from `u` to `v` -/
def fidN (u v : ℕ) : ℕ := (faceTable.getD u []).getD ((nb u).idxOf v) 0

theorem nb_ok : ∀ u < 48, ∀ v ∈ nb u, v < 48 ∧ v ≠ u ∧ u ∈ nb v ∧
    nextIn (nb u) v ∈ nb u ∧ prevIn (nb u) v ∈ nb u ∧
    prevIn (nb u) (nextIn (nb u) v) = v ∧ nextIn (nb u) (prevIn (nb u) v) = v ∧
    fidN v (nextIn (nb v) u) = fidN u v ∧ fidN u v < 28 := by decide +kernel

theorem rot_ok : ∀ u < 48, ∀ v ∈ nb u, ∀ w ∈ nb u, ∃ k < 5, (nextIn (nb u))^[k] v = w := by
  decide +kernel

/-- the graph with adjacency lists `rotTable` -/
def G : SimpleGraph (Fin 48) where
  Adj u v := v.val ∈ nb u.val
  symm := ⟨fun u v h => (nb_ok u u.2 v h).2.2.1⟩
  loopless := ⟨fun u h => (nb_ok u u.2 u h).2.1 rfl⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (v.val ∈ nb u.val))

def mkD (u v : ℕ) (hu : u < 48) (h : v ∈ nb u) : G.Dart :=
  ⟨(⟨u, hu⟩, ⟨v, (nb_ok u hu v h).1⟩), h⟩

theorem dext {d e : G.Dart} (h1 : d.fst.val = e.fst.val) (h2 : d.snd.val = e.snd.val) : d = e :=
  SimpleGraph.Dart.ext _ _ (Prod.ext (Fin.ext h1) (Fin.ext h2))

theorem dok (d : G.Dart) : d.snd.val < 48 ∧ d.snd.val ≠ d.fst.val ∧ d.fst.val ∈ nb d.snd ∧
    nextIn (nb d.fst) d.snd ∈ nb d.fst ∧ prevIn (nb d.fst) d.snd ∈ nb d.fst ∧
    prevIn (nb d.fst) (nextIn (nb d.fst) d.snd) = d.snd ∧
    nextIn (nb d.fst) (prevIn (nb d.fst) d.snd) = d.snd ∧
    fidN d.snd (nextIn (nb d.snd) d.fst) = fidN d.fst d.snd ∧ fidN d.fst d.snd < 28 :=
  nb_ok d.fst d.fst.2 d.snd d.adj

/-- the rotation system given by the cyclic order in `rotTable` -/
def rho : Perm G.Dart where
  toFun d := mkD d.fst (nextIn (nb d.fst) d.snd) d.fst.2 (dok d).2.2.2.1
  invFun d := mkD d.fst (prevIn (nb d.fst) d.snd) d.fst.2 (dok d).2.2.2.2.1
  left_inv d := dext rfl (dok d).2.2.2.2.2.1
  right_inv d := dext rfl (dok d).2.2.2.2.2.2.1

theorem rho_fst (d : G.Dart) : (rho d).fst = d.fst := rfl
theorem rho_snd (d : G.Dart) : (rho d).snd.val = nextIn (nb d.fst) d.snd := rfl

theorem rho_iter (d : G.Dart) (k : ℕ) :
    ((rho ^ k) d).fst = d.fst ∧ ((rho ^ k) d).snd.val = (nextIn (nb d.fst))^[k] d.snd := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', rho_fst, rho_snd, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem rho_rot : IsRotation rho := by
  intro d e
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := h.exists_pow_eq'
    rw [← hk, (rho_iter d k).1]
  · intro h
    have he : e.snd.val ∈ nb d.fst := by rw [h]; exact e.adj
    obtain ⟨k, _, hk⟩ := rot_ok d.fst d.fst.2 d.snd d.adj e.snd he
    refine ⟨k, ?_⟩
    rw [zpow_natCast]
    exact dext (by rw [(rho_iter d k).1, h]) (by rw [(rho_iter d k).2, hk])

def stepN (x : ℕ × ℕ) : ℕ × ℕ := (x.2, nextIn (nb x.2) x.1)

def toN (d : G.Dart) : ℕ × ℕ := (d.fst.val, d.snd.val)

theorem φ_step (d : G.Dart) : toN (facePerm rho d) = stepN (toN d) := rfl

theorem φ_iter (d : G.Dart) (k : ℕ) : toN ((facePerm rho ^ k) d) = stepN^[k] (toN d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', φ_step, ih]

/-- index of the face to which a dart belongs -/
def fid (d : G.Dart) : Fin 28 := ⟨fidN d.fst d.snd, (dok d).2.2.2.2.2.2.2.2⟩

theorem fid_step (d : G.Dart) : fid (facePerm rho d) = fid d :=
  Fin.ext (dok d).2.2.2.2.2.2.2.1

theorem fid_iter (d : G.Dart) (k : ℕ) : fid ((facePerm rho ^ k) d) = fid d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, fid_step, ih]

theorem face_ok : ∀ u < 48, ∀ v ∈ nb u, ∀ u' < 48, ∀ v' ∈ nb u', fidN u v = fidN u' v' →
    ∃ k < 13, stepN^[k] (u, v) = (u', v') := by decide +kernel

theorem same_iff (d e : G.Dart) : (facePerm rho).SameCycle d e ↔ fid d = fid e := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := h.exists_pow_eq'
    rw [← hk, fid_iter]
  · intro h
    obtain ⟨k, _, hk⟩ := face_ok d.fst d.fst.2 d.snd d.adj e.fst e.fst.2 e.snd e.adj
      (congrArg Fin.val h)
    refine ⟨k, ?_⟩
    rw [zpow_natCast]
    have h2 : toN ((facePerm rho ^ k) d) = toN e := (φ_iter d k).trans hk
    exact dext (congrArg Prod.fst h2) (congrArg Prod.snd h2)

theorem fid_card : ∀ k : Fin 28, (Finset.univ.filter fun d : G.Dart => fid d = k).card =
    if k = 0 then 13 else 5 := by decide +kernel

theorem fid_surj (k : Fin 28) : ∃ d, fid d = k := by
  have h : 0 < (Finset.univ.filter fun d : G.Dart => fid d = k).card := by
    rw [fid_card]; split <;> norm_num
  obtain ⟨d, hd⟩ := Finset.card_pos.1 h
  exact ⟨d, (Finset.mem_filter.1 hd).2⟩

def faceIdx : Face rho → Fin 28 :=
  Quotient.lift fid fun d e h => (same_iff d e).1 h

noncomputable def faceEquiv : Face rho ≃ Fin 28 :=
  Equiv.ofBijective faceIdx ⟨by
    intro a b
    induction a using Quotient.inductionOn with | _ d
    induction b using Quotient.inductionOn with | _ e
    intro h
    exact Quotient.sound ((same_iff d e).2 h), fun k => by
      obtain ⟨d, hd⟩ := fid_surj k
      exact ⟨Quotient.mk _ d, hd⟩⟩

theorem length_eq (f : Face rho) : f.length = if faceEquiv f = 0 then 13 else 5 := by
  have e : {d : G.Dart // (Quotient.mk (Perm.SameCycle.setoid (facePerm rho)) d : Face rho) = f} ≃
      {d : G.Dart // fid d = faceEquiv f} :=
    Equiv.subtypeEquivRight fun _ => faceEquiv.apply_eq_iff_eq.symm
  rw [← fid_card (faceEquiv f), Face.length, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem edges : Nat.card G.edgeSet = 74 := by
  have h : Fintype.card G.Dart = 148 := by decide +kernel
  have h2 := G.dart_card_eq_twice_card_edges
  rw [h] at h2
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

/-- A set of vertices is connected if some rank function decreases along a suitable edge from
every vertex except the root. -/
theorem conn_of_rank (S : Finset (Fin 48)) (r : Fin 48) (hr : r ∉ S) (f : Fin 48 → ℕ)
    (h : ∀ v, v ∉ S → v ≠ r → ∃ w, w ∉ S ∧ G.Adj v w ∧ f w < f v) :
    (G.induce {v | v ∉ S}).Connected := by
  have key : ∀ n (v : Fin 48) (hv : v ∉ S), f v = n →
      (G.induce {v | v ∉ S}).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hn
      by_cases hvr : v = r
      · subst hvr; exact SimpleGraph.Reachable.refl _
      · obtain ⟨w, hw, ha, hl⟩ := h v hv hvr
        have h1 : (G.induce {v | v ∉ S}).Adj ⟨v, hv⟩ ⟨w, hw⟩ := ha
        exact h1.reachable.trans (ih (f w) (hn ▸ hl) w hw rfl)
  have : Nonempty {v : Fin 48 | v ∉ S} := ⟨⟨r, hr⟩⟩
  exact ⟨fun a b => (key _ a.1 a.2 rfl).trans (key _ b.1 b.2 rfl).symm⟩

def sOf (a : ℕ) : ℕ := (stTable.getD a (0, 0, [])).1
def tOf (a : ℕ) : ℕ := (stTable.getD a (0, 0, [])).2.1
def pos (a v : ℕ) : ℕ := (stTable.getD a (0, 0, [])).2.2.getD v 0

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- For every vertex `a` the table is an st-numbering of `G - a`. -/
theorem st_ok : ∀ a < 48, sOf a < 48 ∧ tOf a < 48 ∧ sOf a ≠ a ∧ tOf a ≠ a ∧ sOf a ≠ tOf a ∧
    sOf a ∈ nb (tOf a) ∧ (∃ w ∈ nb a, w ≠ a) ∧
    ∀ v < 48, v ≠ a → pos a v < 48 ∧
      (v ≠ sOf a → pos a (sOf a) < pos a v ∧ ∃ w ∈ nb v, w ≠ a ∧ pos a w < pos a v) ∧
      (v ≠ tOf a → pos a v < pos a (tOf a) ∧ ∃ w ∈ nb v, w ≠ a ∧ pos a v < pos a w) := by
  decide +kernel

theorem conn0 : (G.induce {v | v ∉ (∅ : Finset (Fin 48))}).Connected := by
  obtain ⟨hs, -, hsa, -, -, -, ⟨w0, hw0, hw0a⟩, h⟩ := st_ok 0 (by norm_num)
  refine conn_of_rank ∅ ⟨sOf 0, hs⟩ (by simp) (fun v => if v.val = 0 then 100 else pos 0 v) ?_
  intro v _ hv
  have hv' : v.val ≠ sOf 0 := fun h => hv (Fin.ext h)
  by_cases h0 : v.val = 0
  · have hl := (nb_ok 0 (by norm_num) w0 hw0).1
    refine ⟨⟨w0, hl⟩, by simp, ?_, ?_⟩
    · show w0 ∈ nb v.val
      rw [h0]; exact hw0
    · have := (h w0 hl hw0a).1
      simp only [h0, hw0a, ite_true, ite_false]; omega
  · obtain ⟨w, hw, hwa, hlt⟩ := ((h v v.2 h0).2.1 hv').2
    refine ⟨⟨w, (nb_ok v v.2 w hw).1⟩, by simp, hw, ?_⟩
    simpa only [h0, hwa, ite_false] using hlt

theorem conn1 (a : Fin 48) : (G.induce {v | v ∉ ({a} : Finset (Fin 48))}).Connected := by
  obtain ⟨hs, -, hsa, -, -, -, -, h⟩ := st_ok a a.2
  refine conn_of_rank {a} ⟨sOf a, hs⟩ (by simpa [Fin.ext_iff] using hsa) (fun v => pos a v) ?_
  intro v hva hv
  have hv' : v.val ≠ sOf a := fun h => hv (Fin.ext h)
  have hva' : v.val ≠ a.val := by simpa [Fin.ext_iff] using hva
  obtain ⟨w, hw, hwa, hlt⟩ := ((h v v.2 hva').2.1 hv').2
  exact ⟨⟨w, (nb_ok v v.2 w hw).1⟩, by simpa [Fin.ext_iff] using hwa, hw, hlt⟩

theorem conn2 (a b : Fin 48) (hab : a ≠ b) :
    (G.induce {v | v ∉ ({a, b} : Finset (Fin 48))}).Connected := by
  obtain ⟨hs, ht, hsa, hta, hst, hadj, -, h⟩ := st_ok a a.2
  have hba : b.val ≠ a.val := fun h => hab (Fin.ext h.symm)
  have mem : ∀ v : Fin 48, v ∉ ({a, b} : Finset (Fin 48)) ↔ v.val ≠ a.val ∧ v.val ≠ b.val := by
    intro v; simp [Fin.ext_iff]
  by_cases hbs : b.val = sOf a
  · -- the root is `t`, every vertex goes up
    refine conn_of_rank {a, b} ⟨tOf a, ht⟩ ((mem _).2 ⟨hta, by rw [hbs]; exact hst.symm⟩)
      (fun v => 100 - pos a v) ?_
    intro v hvS hv
    have hv' : v.val ≠ tOf a := fun h => hv (Fin.ext h)
    obtain ⟨h1, h2⟩ := (mem v).1 hvS
    obtain ⟨w, hw, hwa, hlt⟩ := ((h v v.2 h1).2.2 hv').2
    have hwl := (nb_ok v v.2 w hw).1
    have hwb : w ≠ b.val := by
      intro e
      have := ((h v v.2 h1).2.1 (by rw [← hbs]; exact h2)).1
      rw [e, hbs] at hlt; omega
    refine ⟨⟨w, hwl⟩, (mem _).2 ⟨hwa, hwb⟩, hw, ?_⟩
    have := (h w hwl hwa).1
    show 100 - pos a w < 100 - pos a v
    omega
  · -- the root is `s`: below `b` go down, above `b` go up to `t` and then to `s`
    refine conn_of_rank {a, b} ⟨sOf a, hs⟩ ((mem _).2 ⟨hsa, fun e => hbs e.symm⟩)
      (fun v => if pos a v ≤ pos a b then pos a v else 200 - pos a v) ?_
    intro v hvS hv
    have hv' : v.val ≠ sOf a := fun h => hv (Fin.ext h)
    obtain ⟨h1, h2⟩ := (mem v).1 hvS
    have hvp := (h v v.2 h1).1
    have hbp := (h b b.2 hba).1
    by_cases hle : pos a v ≤ pos a b
    · obtain ⟨w, hw, hwa, hlt⟩ := ((h v v.2 h1).2.1 hv').2
      refine ⟨⟨w, (nb_ok v v.2 w hw).1⟩, (mem _).2 ⟨hwa, fun e => ?_⟩, hw, ?_⟩
      · rw [show w = b.val from e] at hlt; omega
      · show (if pos a w ≤ pos a b then pos a w else 200 - pos a w) <
          (if pos a v ≤ pos a b then pos a v else 200 - pos a v)
        rw [ite_eq_left hle, ite_eq_left (by omega)]; exact hlt
    · by_cases hvt : v.val = tOf a
      · refine ⟨⟨sOf a, hs⟩, (mem _).2 ⟨hsa, fun e => hbs e.symm⟩, ?_, ?_⟩
        · show sOf a ∈ nb v.val
          rw [hvt]; exact hadj
        · show (if pos a (sOf a) ≤ pos a b then pos a (sOf a) else 200 - pos a (sOf a)) <
            (if pos a v ≤ pos a b then pos a v else 200 - pos a v)
          have := ((h b b.2 hba).2.1 hbs).1
          rw [ite_eq_right hle, ite_eq_left (by omega)]; omega
      · obtain ⟨w, hw, hwa, hlt⟩ := ((h v v.2 h1).2.2 hvt).2
        have hwl := (nb_ok v v.2 w hw).1
        refine ⟨⟨w, hwl⟩, (mem _).2 ⟨hwa, fun e => ?_⟩, hw, ?_⟩
        · rw [show w = b.val from e] at hlt; omega
        · show (if pos a w ≤ pos a b then pos a w else 200 - pos a w) <
            (if pos a v ≤ pos a b then pos a v else 200 - pos a v)
          have := (h w hwl hwa).1
          rw [ite_eq_right hle, ite_eq_right (by omega)]; omega

theorem G_three : ThreeConnected G := by
  refine ⟨by simp, fun S hS => ?_⟩
  have h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases h with h | h | h
  · rw [Finset.card_eq_zero.1 h]; exact conn0
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h; exact conn1 a
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h; exact conn2 a b hab

theorem G_conn : G.Connected := by
  have key : ∀ a b : {v : Fin 48 | v ∉ (∅ : Finset (Fin 48))},
      (G.induce {v | v ∉ (∅ : Finset (Fin 48))}).Reachable a b → G.Reachable a.1 b.1 :=
    fun a b h => h.map (SimpleGraph.Embedding.induce _).toHom
  exact ⟨fun a b => key ⟨a, by simp⟩ ⟨b, by simp⟩ (conn0.preconnected _ _)⟩

theorem solution : Statement := by
  refine ⟨48, G, rho, G_three, ⟨G_conn, rho_rot, ?_⟩, faceEquiv.symm 0, ?_, ?_, ?_⟩
  · rw [edges, Nat.card_congr faceEquiv]; simp
  · rw [length_eq]; simp
  · intro f hf
    rw [length_eq, ite_eq_right]
    intro h; exact hf (by rw [← h]; simp)
  · have e : {f : Face rho // f ≠ faceEquiv.symm 0} ≃ {k : Fin 28 // k ≠ 0} :=
      faceEquiv.subtypeEquiv fun f => not_congr (Equiv.eq_symm_apply _)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide

/-- `Pg(13) ≤ 27`. -/
theorem Pg_thirteen_le : Pg 13 ≤ 27 := Nat.sInf_le solution

/-- With the lower bound of Theorem 1.2 of the paper, `Pg(13) = 27`. -/
theorem Pg_thirteen_of_lower_bound (h : 27 ≤ Pg 13) : Pg 13 = 27 :=
  le_antisymm Pg_thirteen_le h

end Swarm
