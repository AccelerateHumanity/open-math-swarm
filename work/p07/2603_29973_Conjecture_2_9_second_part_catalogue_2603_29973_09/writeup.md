# arXiv:2603.29973 (Z.-W. Sun, "Various conjectural series identities", v3), Conjecture 2.9, second part

## Statement (as printed)
T_n(b,c) is the coefficient of x^n in (x^2+bx+c)^n. "Also, for any prime p ≡ 3 (mod 4) we have
sum_{k=0}^{p-1} k binom(2k,k) T_k(13,12) T_{2k}(7,3) / 74^{2k} ≡ 0 (mod p)."
The paper excludes no prime (unlike the sister Conjecture 2.10, part (2.14), which requires p > 3).

## Verdict: false as printed; the counterexample is p = 3. This is the ill_posed case: almost certainly an oversight, and the p > 3 statement stays open.
At p = 3, 74 ≡ 2 is a unit mod 3 and 74^2 ≡ 1 mod 3.
- k = 0: the term has the factor k = 0.
- k = 1: 1 * binom(2,1) * T_1(13,12) * T_2(7,3) / 74^2 = 2 * 13 * 55 / 74^2 ≡ 1430 ≡ 2 (mod 3).
  Here T_1(13,12) = 13 and T_2(7,3) = 7^2 + 2*3 = 55.
- k = 2: binom(4,2) = 6 ≡ 0 (mod 3).
So the sum is ≡ 2, not 0, mod 3.

## Numerical check (check.py)
The sum is ≡ 0 mod p for every prime p ≡ 3 (mod 4) with 7 ≤ p < 400. Our earlier check went up to 900. At p = 3 the residue is 2.

## Lean
solution.lean (checker PASS, id own_arXiv_2603_29973_Conjecture_2_9_second_1e99176b, mode disproof) proves ¬Statement.
Statement: for every prime p with p % 4 = 3, the sum in ZMod p of k*binom(2k,k)*T_k(13,12)*T_{2k}(7,3)*(74^{2k})^{-1} is 0.
This is equivalent to the Z_(p) reading because 74 = 2*37 is a unit mod every such p (p is odd, and 37 ≡ 1 mod 4).

## Remaining
For primes p > 3 with p ≡ 3 (mod 4) the conjecture is untouched (open).
Prior-art lookups could not reach the GitHub search (rate-limited), Zenodo, Semantic Scholar or the Palomar registry.
The open-math-agents PRs 270092 and 301090 could not be opened: the repository was not accessible.
