# Arxiv.«2110.04263».multiplicative_persistence_conjecture: status note

Formal statement: `∀ n : ℕ, ∃ k ≤ 11, (digitProduct^[k]) n < 10`. Here `digitProduct 0 = 0` and `digitProduct (n+1) = (Nat.digits 10 (n+1)).prod`.

## Formalization check
The statement is faithful to Sloane's conjecture P10(n) ≤ 11.
- n = 0 is fine: k = 0 works.
- A digit 0 sends n to 0, and 0 is a fixed point.
- Reaching a value < 10 within k ≤ 11 steps is the same as persistence ≤ 11. Values below 10 are fixed points (`digit_product_eq_of_lt_ten`), so "some k ≤ 11" is equivalent to "the persistence is ≤ 11".
- The bound is sharp: 277777788888899 has persistence 11, and the file's test lemmas check this.
- No flaw found.

## Prior art (as of 2026-12-25)
- Brier–Clavier–Gutsche–Naccache, arXiv:2110.04263 (read, v1). They prove the conjecture for odd targets only. Their Conjecture 2 (bounded 2-adic valuation on the families dec[1* 2^n2 ... 9^n9]) was left open.
- P. Nyadjo Fonga, arXiv:2608.27802 (Aug 2026; read the first part of the text, v1). It proves BCGN Conjecture 2 with an explicit bound in every base b ≥ 3, which gives "a finite algorithm for a further analysis of each nonzero even terminal digit". It does NOT prove the full conjecture: the even targets are not completed there.
- OEIS A003001 (seen only as a search extract): any counterexample must exceed about 2.67*10^30000.
- lefttosolve2/open-math-agents (cloned, read): these are reduction files only.
  - R1 reduces the target to two statements: H1, `∀ a b c, digitProduct^[10] (2^a*3^b*7^c) < 10`, and H2, the odd case with a factor 5.
  - Sub-hypotheses on the H2 side are proved, but the H1 side is still open.
  - No complete proof exists.
- formal-conjectures issue 7184 and PR 7200 only add the statement. GitHub search was rate-limited during this run.

## Verdict
The problem is open; this run made no progress. Tractability 0. An unconditional proof needs control over the decimal digits of 2^a 3^b 7^c for every exponent. That is far beyond present methods; it is the kind of question Erdős considered hopeless.
