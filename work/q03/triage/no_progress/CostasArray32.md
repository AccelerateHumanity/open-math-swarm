# Arxiv.«1102.5727».costas_array_32

Formal statement: `∃ f : Equiv.Perm (Fin 32), IsCostas f`, where IsCostas says that for i<j, k<l the integer
displacement vectors (j-i, f j - f i) are equal only if (i,j)=(k,l). This is the standard Costas property. No
formalization flaw: the differences are taken in ℤ, so there is no truncation, and the order is fixed at 32.

## Status (literature)
I found no resolution. Drakakis (arXiv 1102.5727 v1, which I read in full) lists 32 and 33 as the smallest orders
with no known Costas array. Gulec–Abolghasemi (arXiv 2602.03407, read in full) say exhaustive enumeration
reaches only order 29. Dumitru–Budala (arXiv 2608.28690, Aug 2026, read in full) is a census of main-diagonal
symmetric arrays of orders 37–42 and says nothing about order 32. The Dumitru–Budala 2026 GPU notes
(cs.unibuc.ro, seen only as a search extract) project about 8 GPU-years for a full order-30 search. I could not
open OEIS A008404 or the Wikipedia page directly. The cloud/prior.py lookup produced no output within its run.

## Computation (consistency check, not new)
Script: work/q03/scratch/Arxiv_1102_5727_CostasArray32/search.py. It builds these seeds:
- every Lempel-Golomb array G(q; α, β) for q ∈ {29, 31, 32, 37}, of orders 27, 29, 30 and 35;
- every Welch array, with all cyclic shifts, for p ∈ {29, 31, 37}, of orders 28, 30 and 36.

That makes 1540 seeds, each verified to be Costas. It then closes the set, up to dihedral equivalence, under
corner-dot removal and corner-dot addition at all four corners, staying within orders 27–37. The closure stops
after two steps and contains no array of order 32 or 33. The orders it reaches are
27, 28, 29, 30, 31, 34, 35 and 36. This agrees with the known picture, where the q=37 Golomb family
reaches 34 but not 33.

## Remaining
The conjecture is still open. Settling it would take a new construction or a search at a scale far beyond
this machine. Tractability: 1.
