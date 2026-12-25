# Counterexample to the generalized Markov uniqueness conjecture (Chen–Jia, arXiv:2511.03428, Conjecture 8.2 = Conjecture 1.6)

## Source and exact statement
Z. Chen, Z. Jia, *Tropicalization and cluster asymptotic phenomenon of generalized Markov equations*, arXiv:2511.03428 (v2), Section 8.1.

For λ1, λ2, λ3 ∈ N, the generalized Markov equation (3.1) is

  X1² + X2² + X3² + λ3 X1X2 + λ1 X2X3 + λ2 X3X1 = (3 + λ1 + λ2 + λ3) X1X2X3.

**Conjecture 8.2.** If (a,b,c) and (a,b',c') are two positive integer solutions with a ≥ b ≥ c and a ≥ b' ≥ c', then b = b' and c = c'.

The authors state explicitly (Remark 8.3) that the conjecture is meant for arbitrary λ1, λ2, λ3 ∈ N.

## Verdict: false (disproved)
Take (λ1, λ2, λ3) = (2, 0, 4). The equation becomes

  X1² + X2² + X3² + 4 X1X2 + 2 X2X3 = 9 X1X2X3.

- (1849, 386, 1): LHS = 3418801 + 148996 + 1 + 2854856 + 772 = 6423426, and RHS = 9·1849·386·1 = 6423426.
- (1849, 37, 6): LHS = 3418801 + 1369 + 36 + 273652 + 444 = 3694302, and RHS = 9·1849·37·6 = 3694302.

Both triples are ordered (1849 ≥ 386 ≥ 1 and 1849 ≥ 37 ≥ 6), but (386, 1) ≠ (37, 6). So the conjecture fails.

Other counterexamples, found by exhaustive Vieta-jump enumeration from (1,1,1) (complete by Gyoda–Matsushita, Thm 1) over all λi ≤ 6 with entries ≤ 10^5. These are all of them in that range:
- λ=(2,3,0): (2209,281,1), (2209,139,2)
- λ=(2,1,5): (4096,703,1), (4096,57,7)
- λ=(2,0,1): (4489,937,1), (4489,265,3)
- λ=(2,2,6): (7921,1156,1), (7921,81,8)

Script: `search.py` in this folder (`python3 search.py 100000 6`). It asserts that every generated triple satisfies the equation. The verification itself does not depend on the enumeration: plugging in the two triples is enough.

## Relation to prior work
- Gyoda–Matsushita (arXiv:2201.10919, Remark 2.8): for (k1,k2,k3)=(1,2,0), (1,81,17) and (7,81,2) are solutions sharing the maximum 81. In both of them the maximum sits in the middle position, and they are not ordered a ≥ b ≥ c in the same positional pattern: (1,81,17) has pattern X2 > X3 > X1, while (7,81,2) has X2 > X1 > X3. So they do not refute the positional Conjecture 8.2 (nor its equivalent forms in Remark 8.3).
- Chen–Huang (arXiv:2608.10551, Aug 2026, Section 7) restate the ordered conjecture only for k1=k2=k3 and note that "without this assumption, the analogous statements may fail". Their illustration, however, uses a different equation, x²+y²+z²+2yz = 3xyz, which is not of the form (3.1). We found no explicit counterexample to Conjecture 8.2 itself in the literature.
- Gyoda (arXiv:2512.04547) and the 2609.28097 notes give counterexamples to injectivity questions for fixed trees (for example (0,0,6), n_{1/5} = n_{2/3} = 89). Those are a different formulation, and we did not check whether they give positional counterexamples.
- The prior-art search was incomplete. GitHub was rate-limited, and Zenodo and the Palomar registry are blocked from this machine. We used web-search extracts plus full texts of the arXiv papers listed above.

## Lean
`solution.lean` proves `¬ Statement`, where Statement quantifies over λ ∈ ℕ³ and integer a, b, c, b', c' > 0. The checker accepted it: PASS, id own_arXiv_2511_03428_Conjecture_8_2_8f26a1d3.

## Uncertainty
Essentially none for the counterexample, which is a finite arithmetic check. The equation was transcribed from the paper's (1.3)/(3.1): the coefficient λ3 goes with X1X2, λ1 with X2X3, and λ2 with X3X1. Any other assignment of the λi to the monomials only relabels the parameter triple, and the conjecture is claimed for all triples. So the same equation, with coefficient 4 on X1X2, 2 on X2X3 and 0 on X3X1, is still covered, and the counterexample stands.
