# Correctness referee report: Green78.green_78.variants.strong_breuillard_green (partial claim)

Verdict: NOT refuted. Both special cases are correctly proved. The general statement remains open; nothing is in Lean.

## Steps checked by hand
- Reduction: mu(A) > 1/2 gives A^2 = G; mu = 1/2 is covered (theta = pi/2); empty set trivial. A left-invariant
  probability measure on SO(3) is Haar, so the paper statement matches the Lean one for these classes.
- Prop 1 (TAT = A): angle range [|a-b|, min(a+b, 2pi-a-b)] correct; invariance under S -> pi-S correct;
  x+z <= 1/2 needs a+c <= pi/2, which is exactly the remaining case; identity
  4x(1-x)+4z(1-z) = 4(x+z)(1-x-z)+8xz correct; monotonicity used on [0,1/2] only. (2a = pi-2c is fine too.)
- Prop 2 (A connected, AT = A): both inclusions of A^2 <-> Y correct; Y contains Omega_alpha \ W by the
  intermediate value theorem; W is inside Omega_alpha; both uses of Levy's inequality and the antipodal
  complement are correct; the product formula sin(alpha)sin(theta) is correct; limits in cases 2 and 3 use only
  alpha in D near the endpoint, and D has that endpoint because |Omega| = cap(theta). The three cases are exhaustive
  because D is an interval. Inversion transfers the result to TA = A.
- Remark on JTZ23: the set with radius arccos(1-mu) has measure mu/2, so the radius should be arccos(1-2mu).
  Nw = {angle(u,gu) > pi-theta}, (Nw)^2 = N^2, does not contain the identity, so it is not of the printed form. Correct.

## Independent computation (own code, scratch/verify/g78_check.py, g78_search.py, g78_search_small.py)
- Prop 1: 60,000 random interval unions, closed-form measures; minimum of mu(A^2)-bound = -4e-16 (rounding).
- Prop 2: 892 random connected cap chains, 400,000-point spherical grid; min difference -7e-5 (grid error at
  equality cases); inequality (*) never violated. (A first run with 100,000 random points gave -0.0026, sampling noise.)
- Search over unions of 2-5 balls/tubes, about 750 climbs (about 380 of them distinct ones with mu < 0.3): no counterexample.
  Final ratios below 1 at 300,000 samples (down to 0.990) occurred. Every such case in the recheck runs
  rose above 1 at 10^7 samples (1.0009 to 1.0086).

## Limits / minor remarks
- The author's search output is not saved, so "about 600 runs" and "only single tubes below 1" cannot be confirmed
  from files; the product formulas in their script are correct. The conclusion agrees with my own search.
- In my runs, near-equality sets are one dominant tube plus small or nearly absorbed pieces, not only literal single tubes.
- "No counterexample" is weak evidence; sampling cannot see violations below about 1e-3.

## Sources
Read in part: arXiv:2304.09619v1 (Conj. 1.3, all of Section 3), arXiv:2401.14062v5 (introduction, Section 5.1). They say
what is claimed: v5 is dated 29 Oct 2026, says the error bound of expected order "remains open in the present
argument", and states the minimiser statement as Conjecture 5.1. The file in current fc-main still tags the target open.
WebSearch (two queries, extracts only) showed no resolution. Not opened: issue 1733, Zenodo, Palomar, Semantic Scholar;
GitHub search for the arXiv number was rate-limited. No statement about novelty is made.
