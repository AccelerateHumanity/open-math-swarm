# Referee report: arXiv:2408.03836, Remark 2.11

**Outcome.** The proof stands (given published theorems), but the result is very probably not new, and one remark in the write-up is false and must be corrected.

## Statement
Read in the arXiv v1 text (Remark 2.11, Lemma 5.3): matches, p an odd prime, r >= 2.

## Proof, re-derived
- n even: y^2-1 = 2F^2, F = 2f, (y-1)/2 * (y+1)/2 = 2f^2, so y = 4c^2 -+ 1. The case (2c-1)(2c+1) = p^r forces y = 3; the case (2c)^2+1 = p^r is Lebesgue 1850. Correct.
- n odd: p^(2r) + 1 = 2F^2. This is excluded by Bennett-Skinner with exponent 2r >= 4 and C = 2; the listed exceptions do not match. Correct.
- Independent route for n odd that does not need the unread text of the composite-exponent theorem:
  - r has a prime factor q >= 5: X = p^(2r/q) gives X^q + 1 = 2F^2. Excluded by Lemma 3.1 of arXiv:0707.0593 (which I read; it cites Bennett-Skinner and Bruin): X^n + Y^n = 2Z^2, n >= 5 prime, has no nonzero pairwise coprime solutions with XY != +-1.
  - 3 | r: X = p^(r/3) gives (X^2+1)(X^4-X^2+1) = 2F^2. The gcd divides 3 and 3 does not divide X^2+1, so the factors are coprime; the second is odd, hence a square b^2. Then (2b)^2 = (2X^2-1)^2 + 3 forces X^2 <= 1. Contradiction.
  - r a power of 2: X = p^(r/2) gives F^4 - X^4 = ((X^4-1)/2)^2, excluded by Fermat.

## Error in the write-up (does not affect the main proof)
The "second pass" section says that Darmon-Merel proves x^n + y^n = 2z^2 has no primitive solutions with |xy| > 1 for n >= 3, so Bennett-Skinner is not needed. This is false:
- 5^3 + (-3)^3 = 98 = 2*7^2 and 23^3 + 1 = 12168 = 2*78^2 are counterexamples for n = 3; 3^5 - 1 = 2*11^2 is one for n = 5.
- According to search extracts, Darmon-Merel treat x^n+y^n = 2z^n, z^2 and z^3, not 2z^2.
Delete the remark, and the similar phrase "or Darmon-Merel for prime exponents" in the odd case. Bennett-Skinner (or the lemma above) is needed.

## Computation
referee/ref.py (own code): no G_n with 2 <= n <= 1500 is a perfect power. For 3 <= m <= 12 and |y| <= x <= 300, the only solutions of x^m+y^m = 2z^2 with |xy| > 1 are (m,x,y) = (5,3,-1) and several with m = 3.

## Prior art
- Sahukar, Siar, Keskin, Panda, "Perfect squares in the sum and difference of balancing-like numbers", Notes Number Theory Discrete Math. 28(2) (2022) 286-301: a search extract says that the only perfect power term of the associated Pell sequence is Q_1 = 1, citing "[5], Theorem 2.6". The associated Pell numbers are the G_n, so this is the full conjecture and more. Seen only as an extract; reference [5] was not identified.
- Bravo, Das, Guzman, Laishram, Int. J. Number Theory 11 (2015) 1259-1274, "Powers in products of terms of Pell's and Pell-Lucas sequences": related, not opened. Its "no perfect powers among Pell-Lucas numbers" (as reported in arXiv:2605.31114) concerns 2G_n, which is trivial because G_n is odd, so that sentence alone does not settle the conjecture.
- Cohn 1996 concerns y^2+1 = 2z^k (powers among the F_n), not this statement.
- open-math-agents PRs 94712 and 292161 name the paper; the statement file is the class number conjecture after Theorem 1.2, not Remark 2.11.
- google-deepmind/formal-papers (PaperLib) states Lebesgue's theorem as proved in Lean (Nat.sq_add_one_ne_pow); I did not compile it. It could help with the even case.

Not opened: Bennett-Skinner, Darmon-Merel, Bravo et al., the NNTDM paper. Not searched: Zenodo, Palomar, Semantic Scholar; one GitHub phrase hit the rate limit.

**Recommendation.** Do not present this as a new result. Fix the false remark and cite the associated Pell theorem once its source is identified.
