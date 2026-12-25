# Conjecture 5.4 of arXiv:2605.12822, remaining parts: already solved

Verdict: **already_solved** (nothing here is claimed as new).

## Statement
r >= 2, k >= 1, a_1..a_k, b positive integers, P = [a_1]_q...[a_k]_q [b]_{q^r}.
- (i) If r | a_i for some i, or b <= 1 + sum floor(a_i/r), then P is unimodal.
- (ii) "Moreover, if k <= 3 or r <= 3, this condition is also necessary."

Clause (ii) as printed is false: r=3, k=6, a_i=2, b=2 (trureturing PR 6805). The remaining parts were (i) for the
floor condition, and (ii) for k <= 3.

## Who settled what
- (ii), k <= 3: github.com/the-omega-institute/trureturing, PR 35975 (merged 2026-11-29), Lean theorem
  `D5.S3.Combinatorics.Polynomials.QProductSmallNecessity.result`. We read the statement and its definitions, which match
  the paper, and the whole source file, which has no `sorry`. We did not recompile it.
- (i): credited to Pacheco, MathDB problem 374707, by that repository's problem file
  (Problems/connelly-2026-q-fibonomial-small-factor-necessity.md). mathdb.com cannot be opened from this machine, so
  the submission itself was NOT read. The repository quotes its key identity; the proof below is our completion of it.

## Proof of (i) from the quoted identity
For A >= r and b >= 2, with [0]_q = 0,

    [A]_q [b]_{q^r} = [A + r(b-1)]_q + q^r [A-r]_q [b-1]_{q^r}.      (*)

Proof: [b]_{q^r} = 1 + q^r [b-1]_{q^r}, so LHS - q^r [A-r]_q [b-1]_{q^r} = [A]_q + sum_{j=1}^{b-1} q^{rj}([A]_q-[A-r]_q)
= [A]_q + sum_{j=1}^{b-1} q^{rj+A-r}[r]_q = [A]_q + q^A [r(b-1)]_q = [A + r(b-1)]_q.

If r | a_i, P is unimodal by Corollary 4.3 of the paper. Otherwise induct on b. For b = 1, P is a product of
symmetric unimodal polynomials with nonnegative coefficients, hence symmetric unimodal. For b >= 2 the hypothesis gives
sum floor(a_i/r) >= 1, so some A = a_i >= r, and A > r as r does not divide A. Multiply (*) by R, the product of the other [a_j]_q.
The first term is again a product of ordinary q-integers, so symmetric unimodal. The second is q^r times a product of
the same form with b-1 in place of b and A-r in place of A: b and the floor sum both drop by 1, so the condition persists,
and r still divides no length; it is symmetric unimodal by induction. Both terms are symmetric about the same centre:
twice the centre is deg R + A + r(b-1) - 1 for the first, and 2r + deg R + (A-r-1) + r(b-2), the same number, for the second.
A sum of symmetric unimodal polynomials with a common centre is symmetric unimodal. QED

## Idea of (ii) for k <= 3 (trureturing)
Pad to three factors with [1]_q. Let u <= v <= w be the residues mod r and Q the floor sum, b >= Q+2. At N = rQ+u+w-1,
coeff_{N-1} - coeff_N = min(u, r-w) > 0. As 2N <= deg P, this drop is before the centre, and symmetry gives a later rise.

## Check
`check.py` (exact integers) verifies (*) and the common centre in 1820 cases, sufficiency in 17111 cases, and the exact drop, 2N <= deg P and
non-unimodality in 8115 cases with k <= 3 (r = 2..7; a_i <= 30/22/14/9 for k = 1/2/3/4). No failure.

## Not settled by these sources
A classification of necessity for k >= 4, including r = 2; the printed joint claim for r <= 3 is false.

## References
- Connelly, Ito, Martinez, Shevchenko, Yang, arXiv:2605.12822v1.
- the-omega-institute/trureturing, PRs 6805 and 35975 (repository read at commit fdea015c).
- MathDB 374707 (cited second-hand, not opened).
