# Conjecture 7.1 of arXiv:2610.00549 is false

**Source.** R. A. Çiçeksiz, M. Ravichandran, *Negative Correlations for Forests and the q<1 Random Cluster Model*, arXiv:2610.00549, Conjecture 7.1 (Section 7).

**Statement.** M is a finite matroid on E, e ≠ f in E, H = M − e − f, z_g ≥ 0. An independent set A of H is sampled with probability proportional to ∏_{g∈A} z_g. Claim: Cov(1[e ∈ cl_M(A)], 1[f ∈ cl_M(A)]) ≥ 0.

**Verdict: false.** A binary matroid on 54 elements, of rank 27, with all weights 1, has covariance ≈ −1.02·10⁻⁷ (exact numbers below).

**Credit.** The counterexample family was first found by the agent on route A of this project (its file `verify_spike.py`). The proof below, the per-leg weighted formula, and both scripts were done separately here.

## The matroid

Let P, Q be disjoint sets of "legs", |P| = p, |Q| = q. Over GF(2) take the basis d_l (l ∈ P∪Q) and t, and the vectors

x_l = d_l, y_l = d_l + t (l ∈ P∪Q), e = Σ_{l∈P} d_l, f = Σ_{l∈Q} d_l.

The 2(p+q) elements x_l, y_l form H. Both elements of leg l get weight z_l > 0. For A ⊆ H call a leg *empty*, *single* or *full* if A contains 0, 1 or 2 of its elements.

**Independence.** A linear relation in A uses both elements of a leg or neither (coefficient of d_l). Each full leg contributes x_l + y_l = t. So the relations are the even sets of full legs, and A is independent iff it has at most one full leg.

**Closure, no full leg.** If e = Σ_{B} for some B ⊆ A, then B meets each leg of P in its one element of A and no leg of Q. So e ∈ cl(A) iff every leg of P is single and the number of y's chosen on P is even. The same holds for f and Q.

**Closure, one full leg.** Now t ∈ cl(A), so e ∈ cl(A) iff no leg of P is empty, and f ∈ cl(A) iff no leg of Q is empty.

## Counting

Leg l has weight 1 when empty, 2z_l when single, z_l² when full. Put

- u_P = ∏_{P} 2z_l/(1+2z_l), and u_Q likewise;
- a_P = Σ_P z_l²/(1+2z_l), h_P = Σ_P z_l²/(2z_l) = Σ_P z_l/2, and likewise a_Q, h_Q.

Half of the all-single choices on a block have even parity, by swapping x and y on one leg (p, q ≥ 1, equal weights in a leg). Dividing every sum by ∏_l (1+2z_l):

- Z = 1 + a_P + a_Q,
- N_e = u_P (1/2 + h_P + a_Q),
- N_f = u_Q (1/2 + h_Q + a_P),
- N_ef = u_P u_Q (1/4 + h_P + h_Q).

(The three terms of N_e are: no full leg; the full leg in P; the full leg in Q.) With S = h_P + h_Q and T = a_P + a_Q,

(Z·N_ef − N_e·N_f)/(u_P u_Q) = (1+T)(1/4+S) − (1/2+h_P+a_Q)(1/2+h_Q+a_P)
= S/2 − T/4 + TS − (h_P+a_Q)(h_Q+a_P)
= **(h_P+h_Q)/2 − (a_P+a_Q)/4 − (h_P−a_P)(h_Q−a_Q)**,

since (a_P+a_Q)(h_P+h_Q) − (h_P+a_Q)(h_Q+a_P) = a_P h_Q + a_Q h_P − h_P h_Q − a_P a_Q.

The covariance is (Z·N_ef − N_e·N_f)/Z², so it has the sign of the bold expression. The first two terms grow linearly in the number of legs and the product grows quadratically, so it is negative for many legs.

**All weights 1, p = q = m.** h = m/2, a = m/3, and the bold expression is m/2 − m/6 − m²/36 = m(12−m)/36. It is negative for every m ≥ 13. For m = 13 the exact counts are

| quantity | value |
|---|---|
| Z | 24571369673847 |
| I11 | 889192448 |
| I10 = I01 | 147132006400 |
| I00 | 24276216468599 |
| I11·I00 − I10·I01 | −61598957398181019648 |

**A little smaller, with weights.** For p = q = m and all weights z the expression is negative iff m > 2(1+z)(1+2z)/z. The right side is least at z = 1/√2, where it is 6+4√2 ≈ 11.66. So m = 12 with z = 7/10 also works (50 elements, rank 25).

Consequently the stronger statement, that every coefficient of I11·I00 − I10·I01 is nonnegative, is false too.

## Verification

- `verify.py`: brute force over all subsets, using GF(2) ranks only, agrees with a leg-by-leg count for m = 1, 2, 3; that count gives the table and confirms 36·Γ = 6^{2m}·m(12−m) for m ≤ 15. Here Γ = I11·I00 − I10·I01.
- `weighted.py`: the weighted formula agrees with brute force for (p,q) = (1,1), (1,2), (2,2), (2,3) with random rational weights.

## What this does not settle

- The matroid is not graphic when p ≥ 3, so this says nothing against Conjecture 6.2 (connection events in random forests). Reason: H is the cycle matroid of p+q ≥ 3 internally disjoint paths of length 2 between two hubs, and by Whitney's 2-isomorphism theorem every graph without isolated vertices representing H is, up to splitting at cut vertices (there are none here), of this form. In it, edges from distinct legs meet only at the hubs, so a path uses at most 2 legs in exactly one edge each and no others; but {e} ∪ {x_l : l ∈ P} is a circuit, which needs a path made of one edge from each of p ≥ 3 legs.
- I do not claim that 50 elements is smallest. A coarse grid search inside this family, with one weight per block, found no negative value with 20 to 23 legs.

## Prior art

`cloud/prior.py` and web searches found no earlier proof or counterexample of the matroid statement. Zenodo, Palomar and Semantic Scholar were blocked, one GitHub query was rate limited, and physics-commons issues 4507 and 4589 (forest case, known by title) could not be opened.
