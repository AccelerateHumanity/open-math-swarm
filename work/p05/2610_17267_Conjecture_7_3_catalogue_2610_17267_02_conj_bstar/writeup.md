# Counterexample to Conjecture 7.3 of arXiv:2610.17267

**Source.** G. N. Jaffe, *Denominators in the Farey Sequence, the Stern Sequence, and the Frobenius
Problem with Relatively Prime Multipliers*, arXiv:2610.17267, Conjecture 7.3.

**Definitions (paper, Section 3).** For coprime positive integers a, b, g(a,b) is the largest integer
that cannot be written as ax + by with x, y non-negative and gcd(x,y) = 1. The paper proves that g is
finite (Theorem 4.3).

**Conjecture 7.3 (verbatim).** "For all a, b ≥ 3 relatively prime and for c(a,b) the minimum integer
satisfying both c(a,b) > b and gcd(c(a,b),a) = 1, we have g(a,c(a,b))/g(a,b) ≤ 5."
The paper says it was checked for all a, b ≤ 200, and that range includes pairs with a > b (Figure 5:
"all pairs a, b ≤ 200").

**Verdict: false.** Take a = 1939938 = 2·3·7·11·13·17·19 and b = 5.

1. gcd(a,5) = 1, and a, b ≥ 3.
2. c(a,5) = 23. Each of 6, …, 22 is divisible by one of 2, 3, 7, 11, 13, 17 or 19, and 23 does not divide a.
3. **g(a,23) ≥ 895859370.** The number n = 895859370 is not representable for (a,23): the only
   candidates are x ≤ ⌊n/a⌋ = 461 with 23 | n − ax, and for each of them gcd(x, (n − ax)/23) > 1.
   This is a finite check. Python (`verify.py`) and C++ (`verify.cpp`) do it independently, and Lean
   checks it too (`not_rep_23` in `draft.lean`, proved without sorry). Because g(a,23) is finite
   (Theorem 4.3), g(a,23) ≥ 895859370.
4. **g(a,5) = 148826202.** The two directions are shown separately.
   * Lower bound: 148826202 is not representable (finite check, also done in Lean as `not_rep_5`).
   * Upper bound: every n > 148826202 is representable. The proof is below.

   Then g(a,c(a,5))/g(a,5) ≥ 895859370/148826202 = 6.0195… > 5.

## Proof that every n > 148826202 is representable for (a, b) = (1939938, 5)

**Lemma 1 (each prime removes one residue class).** Let gcd(a,b) = 1 and n > 0. Let x₀ ∈ [0, b) be
the residue with a·x₀ ≡ n (mod b). The non-negative solutions of ax + by = n are
x_t = x₀ + bt and y_t = (n − a x₀)/b − at, for t = 0, 1, …, T − 1. Here
T = ⌊(⌊n/a⌋ − x₀)/b⌋ + 1 is the number of t with x_t ≤ n/a.

If a prime p divides both x_t and y_t, then p | a·x_t + b·y_t = n. Fix a prime p | n.
* If p ∤ b: p | x_t implies p | b·y_t, so p | y_t. The bad t are therefore exactly those with
  x₀ + bt ≡ 0 (mod p), which is one residue class mod p.
* If p | b: then p ∤ a, and p | y_t implies p | a·x_t, so p | x_t. The bad t are those with
  y_t ≡ 0 (mod p), which is again one residue class, since a is invertible mod p.

By the Chinese remainder theorem choose m with m ≡ r_p (mod p) for every p | n, where r_p is the bad
class of p. Then t is good, meaning gcd(x_t, y_t) = 1, exactly when gcd(t − m, n) = 1. So if
T ≥ j(n), where j is Jacobsthal's function, some t in [0, T) is good and n is representable.

**Lemma 2 (Kanold, Math. Ann. 170 (1967), Satz 4).** j(n) ≤ 2^{ω(n)}.

**Count.** T ≥ ⌊(n/a − (b−1))/b⌋ + 1 > n/(ab) − 1. Note that ab = 9699690 = p₈#, the product of the
first 8 primes. Since T is an integer, T ≥ 2^ω holds as soon as n ≥ ab·2^ω.

* Suppose 1024·ab ≤ n < p₁₁#. Then ω(n) ≤ 10, so T ≥ 1024 ≥ j(n).
* Suppose p_r# ≤ n < p_{r+1}# with r ≥ 11. Then ω(n) ≤ r and n/(ab) ≥ p_r#/p₈# = p₉⋯p_r. For r = 11
  this is 23·29·31 = 20677 ≥ 2^11, and each further step multiplies the left side by a prime ≥ 37 and
  the right side by 2. So T ≥ 2^r ≥ j(n).

This leaves the range 148826202 < n < 1024·ab = 9932482560. A direct computer check covers it:
`verify.cpp` mode 1 tests every n in [148826203, 9932482561) by brute force over x and reports
`bad=0`. The run took about 6 minutes.

## Verification code (in this folder)
* `verify.cpp`: `./verify 0` checks c(a,5) = 23 and the two non-representabilities.
  `./verify 1 148826203 9932482561` runs the range check.
* `verify.py`: an independent pure-Python brute force. It also reproduces the paper's g(5,7) = 156
  and g(2,9) = 34 as sanity checks.
* `draft.lean`: the Lean statement and the full reduction. The following are proved without sorry:
  c(a,5) = 23, non-representability of 148826202 for (a,5) and of 895859370 for (a,23), and the
  final contradiction. Two lemmas are left as `sorry`:
  * `rep_large_5`: every n > 148826202 is representable for (a,5). This needs Kanold's bound and a
    check of about 10^10 cases, so it cannot be done by kernel computation as it stands.
  * `rep_large_23`: g(a,23) is finite (Theorem 4.3 of the paper).

## Mechanism
When b is small, a can be chosen as a product of small primes so that c(a,b)/b is large: here
23/5 = 4.6. The normalised value g/(ab) also grows: 15.34 for (a,5) and ≥ 20.08 for (a,23). Smaller
pairs found during the search approach 5 without exceeding it:
(70,3) → 3.97, (102102,5) → 4.66, (277134,7) → 4.86.

## Uncertainties
* The upper bound on g(a,5) relies on Kanold's published theorem j(n) ≤ 2^{ω(n)} and on the computer
  range check. The paper's own Theorem 6.5 (g ≤ ab·j(N(a,b)) = 58ab here) gives an alternative
  justification for starting the scan below 1024ab.
* The paper's data set K in Section 7 uses a < b. If the conjecture was meant only for a < b, this
  example (a > b) does not apply. The statement as printed says "for all a, b ≥ 3", and the authors'
  check covered all a, b ≤ 200.
* Prior art: prior.py (GitHub search partly rate-limited; Zenodo, Palomar and Semantic Scholar were
  blocked) and a WebSearch found no resolution. The catalogued PR lefttosolve2/open-math-agents#97761
  was read. It contains only a statement of Proposition 5.2 (g(2,b) = 4b − 2), with sorry, and is
  unrelated to Conjecture 7.3.

## References
* G. N. Jaffe, arXiv:2610.17267.
* H.-J. Kanold, Über eine zahlentheoretische Funktion von Jacobsthal, Math. Ann. 170 (1967), 314–326,
  Satz 4. Seen only through citations in search extracts, e.g. Costello–Watts arXiv:1306.1064.
