# Problem 9(ii), first question, of arXiv:2611.21947: is rad(C^n) > sqrt(n) for n >= 3?

**Source.** *Banach-Mazur distance and related methods of comparing convex bodies*, arXiv:2611.21947, Problem 9(ii)
(text read from the arXiv copy, Section 3, around Problems 8 and 9).

**Statement (checked against the paper).** C^n is the set of convex bodies in R^n modulo affine maps.
d(C,D) = inf{λ : a(D) ⊂ C ⊂ h_λ(a(D))}, with a an affine bijection and h_λ a homothety of ratio λ.
The radius of C^n is min_K max_L d(K,L). The paper says the bounds sqrt(n) ≤ rad(C^n) ≤ n are all that is known for general n.
Problem 9(ii) asks whether rad(C^n) > sqrt(n) for n ≥ 3, and whether rad(C^n) ≫ sqrt(n). Only the first question is treated here.
The brief is accurate.

**Verdict: no progress.** Nothing new is proved. What follows is elementary reductions (correct but close to the paper and the brief),
plus a computer-assisted attempt at n = 3 that did not finish.

## 1. Elementary reductions (rigorous)

(R1) *If rad(C^n) = sqrt(n), then diam(C^n) = n.* Let K be a centre (the minimum exists by compactness). For any L1, L2 the
multiplicative triangle inequality gives d(L1,L2) ≤ d(L1,K) d(K,L2) ≤ n. Since d(T,B) = n, the diameter is exactly n.
So **an affirmative answer to Problem 8(i) in dimension n (a pair with distance > n) gives Problem 9(ii) in dimension n.**
It is enough to find one body C with d(C,T) > n (then use the family {T, B, C}: d(K,T) d(K,C) ≥ d(T,C) > n).

(R2) *Shape of a hypothetical centre K of radius sqrt(n).* From d(K,T)·d(K,B) ≥ n we get d(K,T) = d(K,B) = sqrt(n). From
as(C) ≤ d(C,D) as(D) we get as(K) = sqrt(n). Also d(K,M) = sqrt(n) for every centrally symmetric M, because d(T,M) = n
(Corollary 3 of the paper). Choose positions with K ⊂ B, B/sqrt(n) + a ⊂ K, and a simplex T' ⊂ K ⊂ sqrt(n) T' + b.
Then T' ⊂ B and B/n + (a−b)/sqrt(n) ⊂ T'. A simplex inside the unit ball has inradius ≤ 1/n, with equality only for
the regular simplex inscribed in the sphere, whose inball is B/n (Euler-type inequality R ≥ n r). So T' is regular, its
vertices v_i lie on the unit sphere and in K, and a = b. Hence B/sqrt(n) + a is the inball of sqrt(n)T' + a, the points
a − v_i/sqrt(n) are boundary points of K with outer normals −v_i, and ⟨a, v_i⟩ ≤ 1/sqrt(n) − 1/n for every i.
These conditions can all be met at once (for example by K = conv(T' ∪ B/sqrt(n)) with a = 0), so on their own they give no contradiction.

## 2. Attempt at n = 3 (not finished)

Test body: the square antiprism with rational vertices, A = conv{(±1,0,−1/2), (0,±1,−1/2), (±p,±p,1/2)}, p = 0.7071.
Sequential-LP local search over tetrahedra S ⊂ A, minimising 1 + Σ_i max_{v∈A}(−λ_i(v)) (λ_i are the barycentric
coordinates of S), gives d(A,T) ≈ 3.029305 every time from 150 random starts (scripts `chk.py`, `opt.py`, which use the
scout's `anti.py`). For p = 1/sqrt(2) the value is 3.0293195, as the scout found. **These numbers are upper bounds from local search,
not a proof that d(A,T) > 3.** At the optimum, one vertex of S is a vertex of A, one lies on an edge and two lie in facets.

To make it rigorous, two interval-arithmetic branch-and-bound programs were written (upward rounding, `-frounding-math`):

* `bb.cpp`: parametrises the circumscribed simplex Σ ⊇ A by its four outer normals (8 parameters; WLOG all four facets
  support A, since the smallest homothet of S that contains A touches A on every facet). It refutes r·Σ + x ⊂ A, r ≥ 1/3,
  using an LP dual certificate. It stalled: near the set where the normals stop spanning positively, the vertex intervals blow up.
  A polar test (Σ ⊂ 3 diam(A)·B ⇔ conv(0, u_i/h_A(u_i)) ⊇ B/(3 diam A)) helped only a little.
* `bb2.cpp`: parametrises S by its 12 vertex coordinates. It prunes S ⊄ A, 6 vol S < 6 vol A / 27 (forced when d ≤ 3),
  and uses symmetry (a label order and a centroid wedge, a factor of 192). The certificate is a mean-value-form lower bound
  of Σ_i(−D_i(w_i)) − 2D > 0. After 1.8·10^8 boxes at depth 40 (about 3 halvings per coordinate) most boxes were
  still unresolved. With a margin of 1% in the ratio, a 12-dimensional search of this kind is out of reach of the resources here.

Neither program finished, so **no claim is made about d(A,T) > 3**. Ideas for continuing: reduce the dimension first
(prove the extremal S has vertices on ∂A, or fix the combinatorial type of the active constraints and treat each type
with KKT or Lagrange certificates); or look for a test body with a larger margin than 0.03.

## Prior art

`cloud/prior.py --arxiv 2611.21947` with four phrasings found nothing relevant. The single GitHub hit that names the paper is a PR
about a different problem (judged from its title). Two web searches (radius of the Banach-Mazur compactum, and distances
greater than n in dimension three) gave nothing that settles the question. Not searched (hosts blocked): Zenodo,
Palomar registry, Semantic Scholar. Papers seen only as search extracts: Bizeul-Klartag arXiv:2510.20511,
Kobos arXiv:1710.01170, Brodiuk-Palko-Prymak arXiv:1707.04830.

## Files

`gen.py` (exact integer facets of A, scaled by 10^4; output `facets.txt`), `vol.py` (exact 6·vol A), `bb.cpp`, `bb2.cpp`,
`chk.py`, `opt.py` (numerical upper bound; these need `anti.py` from `work/p01/scratch/c000`).
