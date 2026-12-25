import Mathlib

open Filter Topology Finset

namespace Swarm

/-- The subword of `w` read at the set `P` of positions, in increasing order. -/
def subwordAt (w : List Bool) (P : Finset (Fin w.length)) : List Bool :=
  (P.sort (· ≤ ·)).map w.get

/-- `occ w u` is the number of occurrences of `u` in `w` as a (not necessarily consecutive)
subword, i.e. the number of sets of positions of `w` at which `u` is read. -/
def occ (w u : List Bool) : ℕ :=
  (Finset.univ.filter (fun P : Finset (Fin w.length) => subwordAt w P = u)).card

/-- `maxocc w` is the maximal value of `occ w u` over all binary words `u`. -/
noncomputable def maxocc (w : List Bool) : ℕ := ⨆ u : List Bool, occ w u

#eval occ [false,true,true,false,false,true] [false,true]
#eval (occ [true] [], occ [true] [false], occ [true,true,true,true] [true,true])
end Swarm
