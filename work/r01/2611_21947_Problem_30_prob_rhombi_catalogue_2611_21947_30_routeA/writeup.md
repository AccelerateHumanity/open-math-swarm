# arXiv:2611.21947, Problem 30, route A: duplicate of route C

**Statement.** Is d^class_BM(C, R^n) <= n for every n and every convex body C in E^n (R^n = rectangular orthoplexes)?

**Verdict.** Duplicate. Route C has an accepted Lean disproof (n = 3, a tetrahedron T_eps), id
`own_arXiv_2611_21947_Problem_30_prob_rhomb_88461245`. Its Lean statement was compared with the paper's text and agrees with it.

## Unfinished observations from this route (numerical, not proofs)

- For a tetrahedron the ratio is always >= 3. In coordinates scaled by the half axes, equality forces the vertices onto the
  boundary of 3B_1, with facet functionals of maximal size on the support of the opposite vertex.
- `eqcases.py` searches all 656 support and sign patterns (up to symmetry) for equality cases, by least squares with 25 random
  starts per pattern. Up to symmetry it found only
  (A) (-1,-1,-1),(-1,1,1),(1,-1,1),(1,1,-1);
  (B) 3e1, 3e2, 3e3, -(a,b,c) with a,b,c >= 0 and a+b+c = 3;
  (C) (-1,-2,0),(-1,2,0),(1,0,-2),(1,0,2).
  This is a numerical search, not a proof that the list is complete.
- After any rescaling of the axes, A, B and C each have an acute-angled face. So IF the list is complete, every tetrahedron
  without an acute-angled face has distance > 3. An explicit example would be conv{(0,0,0),(1,0,0),(1,1,0),(1,1,1)}.
- `pathmin.py` (nonconvex local search, so an upper estimate only) gives about 3.362 for that tetrahedron. The same search
  gave 3.010 for the regular tetrahedron, where the true value is 3, so its accuracy is limited.

## Not searched

Zenodo, the Palomar registry and Semantic Scholar were unreachable. The other lookups and two web searches found no earlier solution.
