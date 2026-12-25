# FrobergConjecture (Wikipedia/FrobergConjecture.lean): triage notes

Targets: FrobergConjecture.froberg_conjecture (over C) and
FrobergConjecture.froberg_conjecture.variants.infinite_field (over any infinite field K).
Both say: for n >= 1 and degrees d_j >= 1 there are homogeneous f_j of degree d_j with
dim (R/(f))_t = frobergTruncatedCoeff n d t for every t.

## How the formal statement was checked
- frobergRawCoeff is the coefficient of z^t in prod_j(1 - z^{d_j}) / (1-z)^n, using
  C(n+s-1, s) for s = t - sum_S d. Since n >= 1 there is no truncated-subtraction problem.
- The truncation at the first nonpositive coefficient matches Fröberg's [S]_+.
- MvPolynomial.hilbertFunction I t = finrank (I ∩ R_t), so quotientHilbertFunction is
  dim R_t - dim I_t, which is right.
- I found no edge-case flaw: r = 0 is fine, and d_j >= 1 is assumed.
- The current fc-main file is identical to the local copy.

## Prior art (no resolution found)
- Known cases: r <= n; n = 2 (Fröberg); n = 3 (Anick); r = n+1 in characteristic 0
  (Stanley, Watanabe); partial results by Trung (arXiv 1803.04997), Nicklasson
  (arXiv 1502.06762) and Nenashev.
- Boij–Dannetun–Lundqvist, arXiv 2605.03872 (2026): the conjecture holds in the second
  nontrivial degree when d > 2. This is a partial result. I fetched the paper but saw only its
  abstract, through search extracts.
- I did not open the merged PR lefttosolve2/open-math-agents#11191
  ("wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms"). Access was denied and
  the GitHub API was rate-limited. From its title it is probably a write-up and not a resolution,
  but that is unverified.
- prior.py could not search Zenodo or Palomar, which are blocked here.

## Computation (characteristic-p sanity check of the infinite_field variant)
Script: work/q04/scratch/Wikipedia_FrobergConjecture/charp.py.
It builds random forms over GF(2^8) and GF(3^5) and computes the exact rank of the degree-t
multiplication matrices. Cases covered:
- n = 3: r = 4..6 with degrees in 1..4;
- n = 4: r = 5..7 with degrees in 1..3;
- t up to sum(d) + 2, but only while dim R_t <= 400.
For every case tested, at least one of two random trials matched Fröberg's prediction, so no
characteristic-p counterexample turned up. This is evidence only, not a proof.

Verdict: no_progress. This is a famous open problem; tractability 1.
