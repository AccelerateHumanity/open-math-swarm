# Rectangular orthoplexes: the bound d^class_BM(C, R^n) <= n fails for n = 3

**Source.** "Banach-Mazur distance and related methods of comparing convex bodies", arXiv:2611.21947, Problem 30
(Section 7.4, with Definition 9 and Theorem 33). **Verdict: the answer to the question is no**, already for a tetrahedron in dimension 3.

## Statement

R^n is the class of translates of polars of rectangular parallelotopes centered at 0, i.e. the sets
p + conv{±r_i e_i} with (e_i) an orthonormal basis and r_i > 0. For a convex body C,
d(C) = inf{lam > 0 : R ⊂ C ⊂ h(R), R in R^n, h a homothety of ratio lam}.
Problem 30 asks whether d(C) <= n for every n and every convex body C in E^n (true for n = 2 by Theorem 33 of the survey).

**Theorem.** For all sufficiently small eps > 0 the tetrahedron T_eps = conv(0, eps e3, e1, e1+e2) has d(T_eps) > 3.

(The proof gives, for at least one eps in (0,1], the stronger d(T_eps) >= 3 + eps; run along any sequence eps_k -> 0 it gives this for all small eps.)

## Proof

T_eps = {0 <= y <= x, 0 <= z <= eps(1-x)}. Suppose that for a sequence eps -> 0 there are R = p + conv{±b_i}, b_i pairwise
orthogonal, and lam <= 3 + eps with R ⊂ T_eps ⊂ lam R + t. Divide third coordinates by eps, so T_eps becomes the fixed tetrahedron
T = T_1 with vertices O=(0,0,0), Z=(0,0,1), A=(1,0,0), B=(1,1,0). Write b_i = (x_i, y_i, z_i) after rescaling.

**1. Inequalities.** Put mB = p_y, mA = p_x - p_y, mZ = p_z, mO = 1 - p_x - p_z; they sum to 1. Then R ⊂ T is equivalent to
|y_i| <= mB, |x_i-y_i| <= mA, |z_i| <= mZ, |x_i+z_i| <= mO. The outer inclusion gives, for each vertex V, coefficients c_V in R^3 with
|c_V|_1 <= 1 and V - O = lam Σ_i (c_Vi - c_Oi) b_i. Orthogonality reads x_i x_k + y_i y_k + eps² z_i z_k = 0 (i ≠ k).
All quantities are bounded and all conditions closed, so there is a limit configuration with eps = 0 and lam <= 3.
Replacing c by (lam/3)c we may take lam = 3. (Half-axes that tend to 0 are allowed; nothing below assumes r_i > 0.)

**2. One axis is vertical.** The planar vectors β_i = (x_i, y_i) are pairwise orthogonal, so one of them, say β_3, is 0; b_3 = (0,0,t).
The A and B equations force β_1, β_2 to be independent. The planar part of the Z equation then gives c_Zi = c_Oi =: o_i for i = 1,2, and its third
coordinate gives 3(c_Z3 - c_O3)t = 1. Let s = |o_1|+|o_2| and K = 3(mZ+mO). As |c_Z3|, |c_O3| <= 1-s and |t| <= min(mZ, mO),
we get K(1-s) >= 1. Also |x_i| <= mZ+mO = K/3.

**3. Equality.** Let α_i = 3(x_i-y_i), γ_i = 3y_i, MA = 3mA, MB = 3mB, a = (c_A1,c_A2), b = (c_B1,c_B2). Then
|α_i| <= MA, |γ_i| <= MB, |α_i+γ_i| <= K, MA+MB+K = 3, |a|_1, |b|_1 <= 1, and
(a-o)·α = 1, (a-o)·γ = 0, (b-o)·α = 0, (b-o)·γ = 1. Hence
2 = a·α + b·γ - o·(α+γ) <= MA + MB + sK = 3 - (1-s)K <= 2.
So equality holds throughout: K(1-s) = 1; a_iα_i = |a_i|MA; b_iγ_i = |b_i|MB; o_i(α_i+γ_i) = -|o_i|K; |a|_1 = |b|_1 = 1
(MA, MB > 0 by the four equations); a·α = MA, b·γ = MB, o·α = b·α = MA-1, o·γ = a·γ = MB-1. As |b·α| <= MA and |a·γ| <= MB, MA, MB >= 1/2.
The remaining condition β_1·β_2 = 0 is (α_1+γ_1)(α_2+γ_2) + γ_1γ_2 = 0. Signs of each index can be flipped and the two indices swapped.

**4. Case o = 0.** K = 1 and MA = MB = 1, a·γ = b·α = 0. If both a_i ≠ 0, then |α_i| = 1; b·α = 0 forces both b_i ≠ 0, so |γ_i| = 1, and |α_i+γ_i| <= 1
gives γ = -α, b·α = -b·γ = -1, a contradiction. So a is ± a unit vector, say a_2 = 0; then γ_1 = 0, b = ±(0,1), |γ_2| = 1, α_2 = 0, |α_1| = 1,
and orthogonality reads α_1γ_2 = 0, a contradiction. (Here the triangle would have a right angle at O.)

**5. Case o_1 > 0** (all other cases by symmetry). Now s > 0, K > 1 and α_1+γ_1 = -K. If a_1 > 0 then α_1 = MA and γ_1 = -K-MA >= -MB = K+MA-3,
so 2MA <= 3-2K < 1, impossible; so a_1 <= 0, and likewise b_1 <= 0.

* *o_2 ≠ 0*, say o_2 > 0. Then also a_2, b_2 <= 0 and α_2+γ_2 = -K, so K = a·(α+γ) = MA+MB-1 = 2-K, K = 1, a contradiction.
* *o_2 = 0*, o_1 = s < 1. Then sα_1 = MA-1 and sγ_1 = MB-1.
  - a_1 = b_1 = 0: a_2, b_2 = ±1, so |MB-1| = |γ_2| = MB, MB = 1/2, likewise MA = 1/2; K = 2, s = 1/2, α_1 = -1, but |α_1| <= 1/2.
  - a_1 = 0 > b_1: γ_1 = -MB. If b_2 ≠ 0, then |γ_2| = MB and |γ_2| = |MB-1| give MB = 1/2, and sγ_1 = MB-1 gives s = 1, impossible.
    If b_2 = 0, then b_1 = -1 and -α_1 = MA-1 = sα_1, so α_1 = 0, MA = 1, K = 2-MB with MB = 1/(1+s), and K(1-s) = 1 gives s = 0, impossible.
    The case b_1 = 0 > a_1 is the same with the roles of (a, α, MA) and (b, γ, MB) exchanged.
  - a_1, b_1 < 0: α_1 = -MA, γ_1 = -MB, so MA = MB = 1/(1+s), K = 3-2/(1+s) = 1/(1-s), hence s = 1/3, MA = MB = 3/4, K = 3/2.
    If a_2 = 0 then a·γ = 3/4 ≠ -1/4 = MB-1, so a_2 ≠ 0; likewise b_2 ≠ 0. So |α_2| = |γ_2| = 3/4. Orthogonality gives 2α_2 + 3γ_2 = 0, impossible.
    (Here the triangle would be isosceles with apex O.)

So no limit configuration exists. In particular for some eps in (0,1] there is no sandwich of ratio <= 3+eps, i.e. d(T_eps) >= 3+eps > 3. ∎

The idea behind the choice: for a very flat tetrahedron with a vertical edge over the vertex O of a triangle OAB, ratio 3 is possible in the limit only if
OAB has a right angle at O or |OA| = |OB|; the triangle (0,0),(1,0),(1,1) has neither.

## Verification

* Lean 4: `draft.lean` in this folder states the problem (`Swarm.Statement`) and proves its negation. It compiles without errors and without sorry in probe mode; it was not submitted, because route C had already been accepted.
* Numerics (`flat.py`, `minratio.py`; SLSQP from random starts, so only upper estimates of the minimum): about 3.333, 3.253, 3.236, 3.234
  for eps = 1, 0.3, 0.1, 0.03; 3.000 (to solver precision) for the regular tetrahedron and 3.264 for conv(0,e1,e2,e3). `sample_ext.py` samples the affine positions with ratio 3.

## Relation to route C

Route C of this project settled the same problem first, with an accepted Lean disproof
(own_arXiv_2611_21947_Problem_30_prob_rhomb_88461245). It uses other tetrahedra, (0,0,0),(0,eps,0),(1,0,eps),(2,0,0), and another case analysis; the
compactness step eps -> 0 is the same. The present proof was found independently and serves as a second check. The result should be credited once.

## What is not settled

No explicit eps is certified, and the best constant for n = 3 and the cases n >= 4 are not treated. The question as posed (every n and every C) is answered.

## Prior art

Searched GitHub and public trackers through our lookup and the web; nothing beyond the survey was found. Zenodo, the Palomar registry and Semantic Scholar
could not be reached from this machine. The planar paper cited by the survey as [171] was not opened.
