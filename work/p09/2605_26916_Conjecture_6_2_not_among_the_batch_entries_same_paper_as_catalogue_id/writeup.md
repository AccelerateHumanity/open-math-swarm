# Athanasiadis-Chapoton, Conjecture 6.2: already solved

Source: C. A. Athanasiadis, F. Chapoton, "Polytopes and posets associated to preorders", arXiv:2605.26916v1, Conjecture 6.2.

Statement: for every preorder tau on a finite set E, let R_tau^vee be the convex hull of the vectors -e_e (e in E) and
sum_{e in I} e_e (I a nonempty order ideal of tau). Then h*(R_tau^vee) = h*(R_{tau*}^vee), tau* the opposite preorder.

Verdict: **already solved (true)**. We claim nothing new.

## Who settled it

GitHub repository `1337isnot1337/solved-conjectures`, issue #423 (24 Nov 2026), written proof added by PR #431 (24 Nov 2026) and
Lean formalization by PR #661 (merged 25 Nov 2026).
Read at commit af4504cd3958ea9670ffd8f82d6853a55f626ed8:
- `results/athanasiadis-chapoton-polar-duality/PROOF.md` (proof), `FORMALIZATION.md`, `AUDIT.md`;
- `lean/Conjectures/AthanasiadisChapoton{Chain,Gauge,Transfer,Polar}.lean`; final theorems `latticePointCount_dual`,
  `ehrhartSeries_dual`, `hStarSeries_dual`.

## The argument (theirs, sections 1-3 checked by us)

For z in R^E let a_C = max(0, z_j : [j] >= C) for each equivalence class C, and d_i = a_[i] - z_i >= 0. The gauge of R_tau^vee is
max_C a_C + sum_i d_i. Put b_C = a_C - max(0, a_D : D > C) >= 0 (Stanley's transfer). Then a_C is the maximal b-weight of a chain
starting at C, so max_C a_C is the maximal b-weight of a chain. The map z -> (b,d) is a bijection onto the pairs with b, d >= 0 such
that b_C > 0 implies d_i = 0 for some i in C. This condition, the chain weights and sum d_i do not depend on the direction
of the order. Keeping (b,d) and rebuilding with the opposite order gives a bijection of Z^E that takes the gauge of tau to that of
tau*, so the lattice points of all dilates are equinumerous.

## What we checked

- We compared the statement with section 6 of the paper: it is the same conjecture, for arbitrary finite preorders.
- We read sections 1-3 of the written proof and found no gap.
- We read the definitions and final theorems of the Lean development, the transfer module and the main gauge theorem. The polytope
  is the hull of the paper's vectors (the origin is added, and proved redundant for nonempty E). A text search finds no sorry,
  axiom or native_decide in the four files. We did **not** compile them; the repository reports its own kernel replay.
- `check_bijection.py` (our code) tests the map for all preorders on at most 4 points and all z in a box
  (97294 cases): gauge preserved, inverse given by the same map for the opposite preorder. No failure.

## Not checked

- Zenodo, the Palomar registry and Semantic Scholar could not be opened. The GitHub issue and PR pages were not opened (session
  access), so their dates come from search results; the files were read from a clone. An earlier solution elsewhere is not excluded.
- arXiv:2609.28507 (Luo, Conjecture 5.1 there) restates the general case as open; it predates the solution above.
- The scout's different proof idea (incidence algebra of the ideal lattice) was neither written out nor verified here.
