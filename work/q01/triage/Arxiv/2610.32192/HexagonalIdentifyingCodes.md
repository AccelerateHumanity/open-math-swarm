# Arxiv.«2610.32192».hex_grid_identifying_code_density: no progress

Statement: `sInf {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} = answer`, on the brick-wall hexagonal grid, `upperDensity` = limsup over boxes [-n,n]^2. An explicit value is required.

## Formalization
No flaw found. The set of densities is nonempty and bounded below by 0, the ratios lie in [0,1], and the brick wall is the hexagonal grid. No junk value enters.

## Known bounds
- Upper: 53/126 = 0.420635 (Salo and Törmä, arXiv 2303.00557; search extracts only). The README of github.com/patators-commits/hexagonal-grid-identifying-code-53-126 (A. Voskresenskii) says this bound is proved in Lean for definitions matching this file. We did not build it.
- Lower: 5/12 (Cukierman and Yu); 23/55 = 0.418182 (Stolee, arXiv 1409.5922; search extract only).
- Claimed in 2026, not checked here: 1427623/3410330 (Tsujimura, doi 10.5281/zenodo.24136377, not opened) and 1385170529343169/3304113120000000 = 0.419226 (github.com/TimurAutomation/mathematical-proofs, research-notes/m07-hex.md, which calls itself "not an independent proof certification").
None of these settles the value.

## Search for a sparser code (heuristic, negative)
For a period lattice of index n in the translation lattice there are 2n vertex classes. Being an identifying code is equivalent to a hitting-set condition: every N[v], and every symmetric difference N[u] Δ N[v] with dist(u,v) in {1,2}, meets C (for distance at least 3 the closed neighbourhoods are disjoint). `ls.cpp` runs a weighted local search over all period lattices of index n up to symmetry, for the largest size K < 53(2n)/126, skipping n where K/(2n) is below 23/55.
- Controls: it finds 22/52 (n=26) and 53/126 (n=63), each within 0.01 s.
- No code sparser than 53/126 was found, with one random start and a limit of 2 to 3 s per lattice, for any eligible n from 7 to 144. The log of the range 111 to 144 was overwritten by an accidental restart; those results were read from its output before that, and the file b.log holds only part of a rerun.
- This is not a proof of nonexistence. The exact solver (`exact.py`, CP-SAT) left 6 of the 7 lattices with n=25 undecided after 70 s each.

## Remaining
Prove the lower bound 53/126, or find a sparser code.
