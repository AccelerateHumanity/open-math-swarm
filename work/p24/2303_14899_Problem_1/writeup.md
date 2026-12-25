# The number of classes of convex lattice polygons in a disc: the limit exists

**Source.** Q. Liu, Y. Zhang, Z. Cai, *Classification and enumeration of lattice polygons in a disc*, arXiv:2303.14899v1, Problem 1 (Section 2).

**Definitions.** A convex lattice polygon is P = K ∩ Z² (K a convex body) whose convex hull is 2-dimensional; it is determined by conv P. P ~ Q if Q = AP + t with A in GL(2,Z), t in Z². B_R is the closed disc of radius R about the origin, κ(R) the number of classes having a member contained in B_R. "log" is the natural logarithm.

**Problem 1.** Decide whether lim R^{-2/3} log κ(R) (R → ∞) exists, and determine it if it does. (Known from the paper: liminf ≥ (1/2)(6/π)^{1/3}, limsup ≤ 11(2π)^{2/3}.)

**Verdict.** It exists:

> **Theorem.** lim_{R→∞} R^{-2/3} log κ(R) = 6π (ζ(3)/(4ζ(2)))^{1/3} = 10.6956...

**What is new here, and what is not.** The hard part is known. For every planar convex body K the number N(nK) of convex lattice polygons in nK satisfies n^{-2/3} log N(nK) → 3(ζ(3)/(4ζ(2)))^{1/3} A(K), where A(K) is the largest affine perimeter of a convex set in K: I. Bárány, *Random points, convex bodies, lattices*, arXiv:math/0304462, Theorem 3.1, which refers to his papers of 1995 and 1997 and to Vershik and Sinai (1994). For the unit disc A = 2π, which gives exactly the constant above for all polygons in B_R. The only addition here is the short observation that a class has at most polynomially many members of the relevant kind (end of Step 3), so that κ(R) has the same limit. **The result is an easy corollary of Bárány's theorem.** For convenience the write-up gives a self-contained proof of the asymptotics as well, by the standard generating function (Gibbs measure) method.

## Notation

C = ζ(3)/ζ(2), and c* = 3π(2C)^{1/3} = 6π(ζ(3)/(4ζ(2)))^{1/3}. For M ≥ 8 let θ = 2π/M, u_i = (cos iθ, sin iθ), e_i = (−sin iθ, cos iθ), indices mod M. Let V_i be the set of primitive vectors of Z² in the half-open cone {s e_i + t e_{i+1} : s ≥ 0, t > 0}. The V_i partition the primitive vectors. A finite multiset S in V_i has a sum σ(S) := Σ_{v∈S} v. "Multiset" below always means finite multiset.

Coding: a convex polygon with lattice vertices, traversed counterclockwise, gives the multiset of its edge vectors, an edge g·v with v primitive counted as g copies of v. The multiset determines the polygon up to translation; conversely every multiset of primitive vectors with sum 0 that is not contained in a line is the edge multiset of a polygon (put the vectors in angular order).

## Step 1. The partition function

Fix M and i, write e = e_i, e' = e_{i+1}, V = V_i. For λ in the open dual cone Λ = {λ : λ·e > 0, λ·e' > 0} put

Z(λ) = Σ_{S} e^{−λ·σ(S)} = Π_{v∈V} (1 − e^{−λ·v})^{−1}, so log Z(λ) = Σ_{k≥1} (1/k) Σ_{v∈V} e^{−kλ·v}.

For μ in Λ let F(μ) = C sin θ / ((μ·e)(μ·e')).

**Lemma 1.** For h → 0+, F_h(μ) := h² log Z(hμ) → F(μ) for every μ in Λ, and ∇F_h(μ) → ∇F(μ), uniformly on compact subsets of Λ. Moreover the second derivatives of F_h are bounded, uniformly in h in (0,1], on compact subsets of Λ.

*Proof.* Fix a compact Q in Λ; there is c > 0 with μ·v ≥ c|v| for μ in Q and v in the closed cone. For fixed k, primitive vectors have density 1/ζ(2) in every Jordan measurable set, so (kh)² Σ_{v∈V} e^{−khμ·v} → (1/ζ(2)) ∫_{cone} e^{−μ·x}dx = sin θ/(ζ(2)(μ·e)(μ·e')) as h → 0. Also D := sup_{s>0} s² Σ_{0≠v∈Z²} e^{−sc|v|} < ∞, so the k-th term of F_h(μ) is at most D/k³. Dominated convergence gives F_h(μ) → Σ_k k^{−3} · sin θ/(ζ(2)(μ·e)(μ·e')) = F(μ). The F_h are convex (a log-Laplace transform is convex) and F is smooth and convex, so pointwise convergence implies locally uniform convergence of F_h and of ∇F_h. Finally the second derivatives of F_h at μ are at most h² Σ_k (1/k) Σ_v (kh)²|v|² e^{−khc|v|}, and Σ_{v≠0} |v|² e^{−sc|v|} ≤ D' s^{−4}, which gives at most D' Σ_k k^{−3}. ∎

**Lemma 2.** Let x, y > 0, w = x e + y e'. The minimum over Λ of F(μ) + μ·w is G(x,y) := 3(C sin θ · xy)^{1/3} = 3(2CT)^{1/3}, T = (xy/2) sin θ being the area of the triangle 0, xe, w. It is attained at a unique μ* = μ*(x,y), continuous in (x,y), and there −∇F(μ*) = w.

*Proof.* With a = μ·e, b = μ·e' (coordinates on Λ) the function is C sin θ/(ab) + xa + yb; by AM-GM it is ≥ 3(C sin θ · xy)^{1/3}, with equality iff xa = yb = C sin θ/(ab), which has exactly one solution. The gradient vanishes there. ∎

**Lemma 3 (upper count).** Let L > δ > 0. As R → ∞, uniformly over all lattice vectors z = R(xe + ye') with 0 ≤ x, y ≤ L, the number of multisets S in V with σ(S) = z is at most exp(R^{2/3}(G(x+δ, y+δ) + o(1))).

*Proof.* For every λ in Λ the number is ≤ Z(λ)e^{λ·z} ≤ Z(λ) e^{λ·z'}, z' = R((x+δ)e + (y+δ)e'). Take λ = R^{−1/3}μ*(x+δ, y+δ). These μ* stay in a compact set, so log Z(λ) = R^{2/3}(F(μ*) + o(1)) uniformly by Lemma 1, and λ·z' = R^{2/3} μ*·((x+δ)e + (y+δ)e'). Add, using Lemma 2. ∎

**Lemma 4 (lower count).** Let x, y > 0, w = xe + ye', η > 0. For R large there is a lattice vector w' with |w' − Rw| ≤ ηR such that at least exp(R^{2/3}(G(x,y) − K η)) multisets S in V have σ(S) = w'. Here K depends only on M, x, y.

*Proof.* Let μ = μ*(x,y), λ = R^{−1/3}μ, and choose S at random with probability e^{−λ·σ(S)}/Z(λ). Put h = R^{−1/3}. The mean of σ(S) is −∇log Z(λ) = −h^{−3}∇F_h(μ) = R(w + o(1)) by Lemmas 1 and 2. The covariance matrix is the Hessian of log Z at λ, equal to h^{−4}·Hess F_h(μ) = O(R^{4/3}) = o(R²). By Chebyshev, for R large |σ(S) − Rw| ≤ ηR holds with probability at least 1/2. Each S with this property has probability at most Z(λ)^{−1} e^{−λ·Rw + |λ|ηR}, so there are at least (1/2) Z(λ) e^{λ·Rw − |μ|ηR^{2/3}} = exp(R^{2/3}(G(x,y) − |μ|η + o(1))) of them. Their sums take at most (2ηR+1)² values; choose the most frequent one. The polynomial factor and o(1) are absorbed by taking K = |μ| + 1. ∎

## Step 2. Upper bound: limsup R^{-2/3} log κ(R) ≤ c*

Obviously κ(R) ≤ N(R), the number of convex lattice polygons in B_R. Let P be one, regarded as its convex hull. For each i let p_i be the counterclockwise last vertex of P on the support line ℓ_i with outer normal u_i. The edges of P from p_i to p_{i+1} have outer normals in the angular interval (iθ, (i+1)θ], so their directions lie in the half-open cone of V_i, and p_{i+1} − p_i = R(x_i e_i + y_i e_{i+1}) with x_i, y_i ≥ 0. The p_i and the M edge multisets S_i in V_i, σ(S_i) = p_{i+1} − p_i, determine P.

Let q_i = p_i + R x_i e_i, the intersection of ℓ_i and ℓ_{i+1}. The circumscribed polygon with the support lines ℓ_i has perimeter Σ|p_i q_i| + |q_i p_{i+1}| = R Σ(x_i + y_i). If h_i is the support number of ℓ_i, its i-th side has length (h_{i−1} + h_{i+1} − 2h_i cos θ)/sin θ, so the perimeter equals 2 tan(θ/2) Σ h_i ≤ 2MR tan(π/M), as h_i ≤ R. Hence

(1) Σ(x_i + y_i) ≤ 2M tan(π/M).

In particular x_i, y_i ≤ L := 2M tan(π/M). There are at most (2R+1)^{2M} choices of the points p_i. By Lemma 3, for fixed M and δ,

log N(R) ≤ R^{2/3} ( max Σ_i 3(C sin θ (x_i+δ)(y_i+δ))^{1/3} + o(1) ) + O(log R),

the maximum being over x_i, y_i ≥ 0 satisfying (1). Write s_i = x_i + y_i + 2δ. Then (x_i+δ)(y_i+δ) ≤ s_i²/4, and by Hölder Σ s_i^{2/3} ≤ M^{1/3}(Σ s_i)^{2/3}. So the maximum is at most

3 (C sin(2π/M)/4)^{1/3} M^{1/3} (2M tan(π/M) + 2Mδ)^{2/3}.

Let R → ∞, then δ → 0, then M → ∞: M sin(2π/M) → 2π and 2M tan(π/M) → 2π, and the bound tends to 3(C·2π/4)^{1/3}(2π)^{2/3} = 3(2π³C)^{1/3} = 3π(2C)^{1/3} = c*.

## Step 3. Lower bound: liminf R^{-2/3} log κ(R) ≥ c*

**Many polygons.** Fix M ≥ 8 and ε in (0, 1/10). Put r = (1−ε)cos(π/M) and x = r tan(π/M). The regular M-gon circumscribed about the disc of radius rR touches it at the points rRu_i, and rRu_{i+1} − rRu_i = R w_i, w_i = x(e_i + e_{i+1}); its vertices have norm rR/cos(π/M) = (1−ε)R. Let η > 0 be small (depending on M, ε). For R large, Lemma 4 gives for each i a lattice vector w_i' with |w_i' − Rw_i| ≤ ηR and a set 𝒮_i of multisets in V_i with sum w_i', where |𝒮_i| ≥ exp(R^{2/3}(3(C sin θ · x²)^{1/3} − Kη)).

Let z = Σ w_i'. As Σ w_i = 0, |z| ≤ MηR. For (S_1,...,S_M) in Π𝒮_i take the multiset S_1 ∪ ... ∪ S_M, and add the vector −z (as g copies of a primitive vector, if −z = g·primitive) when z ≠ 0. It has sum 0, so it is the edge multiset of a convex lattice polygon. The vector z is the same for all tuples and the V_i are disjoint, so different tuples give different multisets.

*Position.* Place the polygon so that the chain of edges from V_1, V_2, ... (−z being inserted in its angular place) begins at the lattice point p_1' nearest to rRu_1. The endpoints p_i' of the chains then satisfy |p_i' − rRu_i| ≤ 2MηR + 1. The part of the boundary belonging to V_i consists of partial sums of vectors of V_i with total w_i' = R(x'e_i + y'e_{i+1}), where |x'−x|, |y'−x| ≤ η/sin θ; so it lies in p_i' plus the parallelogram {R(se_i + te_{i+1}) : 0 ≤ s ≤ x', 0 ≤ t ≤ y'}, and, the directions being in angular order, on the side of its chord p_i'p_{i+1}' that contains p_i' + Rx'e_i, that is in the triangle p_i', p_i' + Rx'e_i, p_{i+1}'. Inserting −z moves points by at most MηR more. Hence the polygon lies within distance K'(ηR + 1), K' = K'(M), of the regular M-gon, thus in the disc of radius (1−ε)R + K'(ηR + 1) ≤ R if η is small and then R is large. It contains the points p_i', which are within K'(ηR+1) of rRu_i; the hull of the rRu_i contains the disc of radius rR cos(π/M) ≥ (9/10)cos²(π/8)R > (3/4)R. So the polygon contains B_{R/2} for η small and R large (support function). In particular it is 2-dimensional.

All these polygons, 𝒫 say, are distinct, lie in B_R and contain B_{R/2}, and

(2) log|𝒫| ≥ R^{2/3}(3M(C sin(2π/M) x²)^{1/3} − MKη).

**Few of them are equivalent.** Let P, Q in 𝒫 with Q = AP + t, A in GL(2,Z), t in Z² (as lattice polygons, hence also for the convex hulls). As 0 is in P, t is in Q, so |t| ≤ R. For |u| ≤ R/2 both Au + t and −Au + t are in Q, a subset of B_R, so |Au| ≤ R. Hence ‖A‖ ≤ 2 and the entries of A lie in {−2,...,2}. So for given P there are at most 5⁴(2R+1)² pairs (A,t), and each class contains at most 625(2R+1)² elements of 𝒫. Therefore κ(R) ≥ |𝒫|/(625(2R+1)²), and with (2)

liminf R^{−2/3} log κ(R) ≥ 3M(C sin(2π/M) x²)^{1/3} − MKη.

Let η → 0 (M, ε fixed), then ε → 0 and M → ∞. Then x = (1−ε) sin(π/M), and M (sin(2π/M) sin²(π/M))^{1/3} → (2π·π²)^{1/3} = 2^{1/3}π. The right side tends to 3(2C)^{1/3}π = c*. Together with Step 2 the theorem is proved. ∎

## Remarks

* The proof gives as well log N(R) ~ c* R^{2/3} for the number of all convex lattice polygons in B_R. No statement about a limit shape is needed.
* A calibration trap: exp(3(ζ(3)/ζ(2))^{1/3} n^{2/3}) counts convex *chains* from (0,0) to (n,n), whose triangle has area n²/2; Lemma 2 gives 3(C n²)^{1/3}, in agreement (cf. Bureaux–Enriquez, arXiv:1606.05062). The number of all convex lattice *polygons* in [0,n]² has exponent four times that of a triangle with legs n/2, i.e. 12(ζ(3)/(4ζ(2)))^{1/3} n^{2/3}. Calibrating the disc with the chain count as if it counted polygons in the square gives the wrong value 4.24.

## Numerical checks (not used in the proof)

* `kappa_small.py` enumerates by shaving vertices and canonical forms: κ(1) = 3, κ(2) = 75, κ(3) = 4372, the last two agreeing with Table 4.1 of the source; N(1), N(2), N(3) = 9, 861, 78615.
* `count.cpp` computes N(R) by adding primitive edges in angular order (long double, so large values are rounded). It reproduces the three values above, and log N(R)/R^{2/3} = 6.03, 7.41, 8.43, 8.86 for R = 4, 8, 16, 24. The ratios increase towards c*, and the slope of log N(R) against R^{2/3} between R = 16 and R = 24 is 10.24. This is consistent with c* = 10.70 but is not strong evidence by itself, since the convergence is slow.
* `check_formulas.py` tests Lemma 1 in an oblique cone and the limit of the sum over the M triangles.

## What remains uncertain

* The papers of 1994, 1995 and 1997 behind Bárány's theorem were not opened; the theorem is quoted from arXiv:math/0304462, whose text was read.
* A search (web, GitHub trackers) found no treatment of κ(R) after the source paper; Zenodo, Semantic Scholar and the Palomar registry could not be searched from this machine, and the GitHub search was partly rate-limited.
* The proof has not been formalized; `draft.lean` contains the statement only, with the proof left open.

## References

1. Q. Liu, Y. Zhang, Z. Cai, arXiv:2303.14899.
2. I. Bárány, *Affine perimeter and limit shape*, J. reine angew. Math. 484 (1997) (not opened; extracts only).
3. I. Bárány, *The limit shape of convex lattice polygons*, Discrete Comput. Geom. 13 (1995) (not opened; extracts only).
4. J. Bureaux, N. Enriquez, *Convex lattice polygonal lines with a constrained number of vertices*, arXiv:1606.05062 (Section 2 and Theorem 1 with its remarks read).
5. I. Bárány, *Random points, convex bodies, lattices*, arXiv:math/0304462 (Theorem 3.1 read; found by the referee).
