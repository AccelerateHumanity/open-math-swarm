# Verify (correctness lens): OeisA113010.conjecture

Verdict: NOT REFUTED. The partial claim holds.

## Formal statement
`∃ n, a n = n ∧ n ≠ 1 ∧ n ≠ 32`, where `a n = (digits 10 n).length ^ (digits 10 n).sum`.
For n = 0 the digit list is [], so a 0 = 0^0 = 1 ≠ 0, which matches the `a_0` test in the file. So 0 is not a fixed point. The statement matches the OEIS question. I found no formalization flaw.

## Reduction
Suppose a(n) = n, where n has d digits and digit sum s. Then n = d^s, and since n has d digits, 10^(d-1) ≤ d^s < 10^d.
- d = 1 forces n = 1.
- For d ≥ 2 the candidates for s form an interval of length 1/log10 d, so there are at most two.

Each step is correct.

## Independent computation
Script: /home/user/open-math-swarm/work/q05/scratch/verify/a113010_check.py (written from scratch; I did not reuse theirs).
- **Brute force:** every n < 10^6.
- **Exact enumeration for 2 ≤ d ≤ 20000:** I start from an exponent that is asserted to give d^s < 10^(d-1), then step up by multiplying by d. Every comparison is an exact big-integer comparison, so float rounding cannot drop a candidate. For every s with 10^(d-1) ≤ d^s < 10^d, the script asserts that d^s has exactly d digits and tests whether its digit sum equals s.
- **Output:** `[('brute', 1), ('brute', 32), (2, 5, 32)]`. The only fixed points are 1 and 32, so there are none others below 10^20000. This confirms the claimed bound below 10^19999.

## Sources
- I could not open OEIS A113010, so the "checked to 10^1000" attribution rests on a search extract. The write-up labels it honestly as an extract.
- A WebSearch extract mentions the GitHub repo AuraFamerCode/oeis-open-problems, which reports checking every n < 10^300 with no refutation. I saw only the extract.
- No source I could reach shows a resolution.

## Status
The conjecture is unresolved. The partial result (no further fixed point below 10^20000, and the heuristic that none exist) is correct. The statement as formalized (that another fixed point exists) is expected to be false, but that is not proved.
