# Referee report: arXiv:2303.14899, Problem 1

**Verdict: not refuted.** I re-derived every step and found no gap. The limit exists and equals
6π(ζ(3)/(4ζ(2)))^{1/3} = 10.69563...

## Statement
Read in the paper's text (Section 2, eq. (24)): "Decide whether lim R^{-2/3} log κ(R) exists or not. Determine the
limit of (24) if it exists." Same statement; κ counts classes under x -> Ax+t, A unimodular, t integral.
The paper's bounds (1/2)(6/π)^{1/3} and 11(2π)^{2/3} are quoted correctly, and the constant lies between them.

## Proof
- *Lemma 1.* The k-th term is at most D/k^3 since sup_s s^2 Σ e^{-sc|v|} is finite (also for large s, as v ≠ 0).
  Convexity gives convergence of gradients. Second derivatives: h^2 (1/k)(kh)^2 D'(kh)^{-4} = D'/k^3. Correct.
- *Lemma 2.* AM-GM on C sinθ/(ab) + xa + yb. Correct; 2T = xy sinθ.
- *Lemma 3.* λ·z <= λ·z' since λ is in the dual cone; the δ shift keeps the minimisers in a compact set. Correct.
- *Lemma 4.* Mean R(w+o(1)), covariance h^{-4} Hess F_h = O(R^{4/3}); Chebyshev, the bound on single probabilities
  and pigeonhole over O(R^2) sums are correct.
- *Step 2.* The half-open cones match the choice of the counterclockwise last contact point. Σ(x_i+y_i) is the perimeter
  2 tan(π/M) Σh_i, and h_i <= R also holds when 0 is not in P (negative h_i do no harm). AM-GM, Hölder and limits correct.
- *Step 3, polygons.* The closing vector -z is the same for all tuples, so it can be removed and tuples stay
  distinguishable even if -z is parallel to an edge. Containment in B_R: the chains lie in triangles close to the corner
  triangles of an M-gon of circumradius (1-ε)R. Containment of B_{R/2}: inradius >= 0.9 cos^2(π/8) R = 0.768 R. Correct.
- *Step 3, classes.* 0 in P gives |t| <= R; averaging Au+t and -Au+t gives |Au| <= R for |u| <= R/2, so ||A|| <= 2,
  integer entries in {-2..2}, at most 625(2R+1)^2 maps. Correct.
- *Constants.* Both M-gon bounds evaluated: M=8: 10.1514 / 10.7016; M=128: 10.69349 / 10.695637; M=10^5: both 10.6956365.

Cosmetic only: "|S_i⟩ = p_{i+1} − p_i" in Step 2 is a typo for σ(S_i) = p_{i+1} − p_i.

## Own computations (`referee/`)
- `ref_kappa.py` (vertex chains, Hermite normal form; different method from the author's): N = 9, 861, 78615 and
  κ = 3, 75, 4372 for R = 1, 2, 3. κ(2), κ(3) agree with the paper's Table 4.1.
- `ref_chain.cpp`: convex chains (0,0)->(n,n). Slope of the log count against n^{2/3} is 2.616, 2.648, 2.669, 2.681
  up to n = 800, approaching the predicted 3(ζ(3)/ζ(2))^{1/3} = 2.702. This tests the exponent for one cone.
- `ref_const.py`: constants above. The author's `count.cpp`, rerun, reproduces the quoted values up to R = 24
  (not independently recomputed for R >= 4).
- `draft.lean` was read, not compiled; it contains a sorry and proves nothing.

## Prior art
- **The write-up should cite a source it missed.** I. Bárány, *Random points, convex bodies, lattices*, arXiv:math/0304462,
  Theorem 3.1 (text read): lim n^{-2/3} log|P_n(K)| = 3 (ζ(3)/(4ζ(2)))^{1/3} A(K) for every planar convex body K, where P_n(K)
  is the set of (1/n)Z^2-polygons in K and A(K) the maximal affine perimeter. For the unit disc A = 2π, which gives
  exactly the claimed constant for N(R). So the remark that the form of the constant is known only from search extracts
  can be replaced by this citation; the 1997 paper itself I did not open.
- Hence the asymptotics of N(R) is known; the only new part is the short polynomial bound on class sizes. The result
  should be presented as an easy corollary of Bárány's theorem, with a self-contained proof.
- arXiv:2409.09985 (Cai, Zhang, Liu, 2024; searched by keyword, not read in full) says that known asymptotics concern orders
  "rather than the exact limits". I found no text stating the answer for κ(R).
- Not searchable here: Zenodo, Semantic Scholar, Palomar; GitHub repository search was rate-limited both times.
