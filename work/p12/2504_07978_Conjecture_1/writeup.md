# Kalinin's Conjecture 1 (arXiv:2504.07978) is false

**Source.** N. Kalinin, *Wolstenholme's theorem over Gaussian integers*, arXiv:2504.07978 (Functiones et Approximatio, 2025), Conjecture 1 (Section 3).

**Statement (as printed).** For a prime p and an integer k >= 1 let

S_p^(k) = sum over 1 <= n, m <= p-1 with (p, n^2+m^2) = 1 of 1/(mi+n)^k, an element of Q(i).

Conjecture: for every k >= 1 and every prime p > 17, S_p^(k) ≡ 0 (mod p^{m(k)}), where m(k) = 4, 3, 2, 1 for k ≡ 1, 2, 3, 0 (mod 4).

Here "z ≡ 0 mod p^e" for z in Q(i) means that z/p^e lies in Z[i] localised at p, i.e. z = p^e (a+bi)/d with a, b, d in Z and p ∤ d. This is the same as being integral at every prime of Z[i] above p, because an element of Z[i] prime to p has norm prime to p.

The paper itself says (after the conjecture) that "a lower bound of the form p > ck may be required, but our experiments do not suggest this". Its experiments cover only k <= 12 and p < 1000.

**Verdict.** The conjecture is false. For every prime p > 17 it fails at k = p^2 - 1, and the smallest instance found is p = 19, k = 36. The Lean checker accepted the disproof (`¬ Statement`), id `own_arXiv_2504_07978_Conjecture_1_9a59ab70`; see `solution.lean`.

## Reduction mod p

Write x = n + mi and N(x) = n^2 + m^2, with p ∤ N(x). Then 1/x^k = conj(x)^k / N(x)^k. Let w_x be an integer with w_x N(x)^k ≡ 1 (mod p); for example w_x = N(x)^{k(p-2)}. Put T = sum of conj(x)^k w_x, which lies in Z[i].

**Lemma.** There are integers e and A + Bi in Z[i] with p ∤ e, e·S_p^(k) = A + Bi, and A + Bi ≡ e·T (mod p Z[i]).

*Proof.* Induction over the terms. If eS = G, add the term 1/x^k and take e' = e N^k and G' = N^k G + e conj(x)^k. Then G' - e'(T + conj(x)^k w_x) = N^k (G - eT) - e conj(x)^k (N^k w_x - 1), and p divides N^k w_x - 1 by Fermat's little theorem. ∎

**Consequence.** If S_p^(k) ≡ 0 (mod p), that is d S = p(a+bi) with p ∤ d, then d(A+Bi) = e p (a+bi). Hence p | A and p | B, so p | eT in Z[i], so p | T. In short: **if T ≢ 0 (mod p), then S_p^(k) has p-adic valuation 0.**

## The infinite family k = p^2 - 1

Take k = p^2 - 1. Note k ≡ 0 (mod 8), so m(k) = 1. Also N(x)^k ≡ 1 (mod p), so we may take w_x = 1. Since N(x) is a unit mod p, conj(x) is a unit of R = Z[i]/pZ[i].

- If p ≡ 3 (mod 4), then R = F_{p^2}, whose unit group has order p^2 - 1.
- If p ≡ 1 (mod 4), then R ≅ F_p × F_p, whose unit group has exponent p - 1, which divides p^2 - 1.

In both cases conj(x)^{p^2-1} ≡ 1, so T ≡ #(index set) (mod p).

- If p ≡ 3 (mod 4), no n^2 + m^2 with 1 <= n, m <= p-1 is divisible by p. The count is (p-1)^2 ≡ 1.
- If p ≡ 1 (mod 4), each n has exactly two m with m^2 ≡ -n^2. The count is (p-1)^2 - 2(p-1) ≡ 3, which is nonzero mod p for p > 3.

So for **every prime p > 17**, S_p^(p^2-1) is not even ≡ 0 (mod p), although m(p^2-1) = 1. ∎

For p ≡ 1 (mod 4) the same argument also works with k = p - 1, since p - 1 ≡ 0 (mod 4) and x^{p-1} ≡ 1 in F_p × F_p.

## Computations (scripts in this folder)

- `modp.py` computes T mod p. In the ranges it scanned, T ≢ 0 (mod p) exactly when:
  - 2(p-1) | k, for p = 19, 23, 31;
  - (p-1) | k, for p = 29, 37, 41.

  The smallest failing k are 36 (p = 19), 44 (23), 28 (29), 60 (31), 36 (37) and 40 (41). All of these exceed 12, which is why the paper's Table 1 (k <= 12) does not see them.
- `exact.py` computes exact rational valuations of S_p^(k):

  | p | k | m(k) | valuation |
  |---|---|---|---|
  | 19 | 1 | 4 | 4 |
  | 19 | 5 | 4 | 4 |
  | 19 | 33 | 4 | 3 (fails) |
  | 19 | 36 | 1 | 0 (fails) |
  | 19 | 360 | 1 | 0 (fails) |
  | 23 | 41 | 4 | 3 (fails) |
  | 23 | 44 | 1 | 0 (fails) |

  So there are also failures of the higher congruences mod p^4 near multiples of p - 1. These were checked only numerically, not in Lean.

## Lean formalisation (`solution.lean`, accepted)

The definitions are:

- `mExp k` is m(k).
- `idx p` is the filtered index set {(n, m) : 1 <= n, m <= p-1, p ∤ n^2 + m^2}.
- `S p k : ℂ` is the sum of 1/(m·I + n)^k over `idx p`.
- `DivByPrimePow z p e` means: there exist d, a, b in ℤ with p ∤ d and d·z = p^e (a + b I).
- `Statement` is: for all k >= 1 and all primes p > 17, `DivByPrimePow (S p k) p (mExp k)`.

The proof follows the Lemma above (`key`, by Finset induction, with the weight w_x = N^{k(p-2)}). It reduces the coordinates mod p in ℕ (`gpowN_spec`, `reduce_re`, `reduce_im`). The final finite check, that T mod 19 is nonzero for p = 19, k = 36, is done by `decide +kernel` on natural-number arithmetic (no native_decide). Only the standard axioms are used.

## What remains uncertain or open

- The Lean file proves the single counterexample p = 19, k = 36. The infinite family k = p^2 - 1 is proved above on paper but is not formalised.
- A corrected conjecture, for example restricted to k < p - 1 or to k not divisible by p - 1, is not addressed.
- The mod p^4 failures, such as (19, 33), are numerical only.

## Prior art

- `prior.py` found:
  - formal-conjectures issue #9991 and PR #9992, which add this conjecture. The PR is closed; its comments could not be read because of a GitHub access restriction.
  - An issue in open-math-agents about Wolstenholme congruences over quadratic orders, which I could not open.
- A web search found no refutation.
- Related papers do not address Conjecture 1:
  - arXiv:2504.12242 (Jiang–Sun) settles Kalinin's Conjecture 2.
  - arXiv:2608.00347 studies Gaussian factorial ratios.
  - arXiv:2602.00206 (Kalinin–Zottor) studies positive Gaussian power sums at k = p and k = r(p-1).
- Semantic Scholar and Zenodo were blocked and could not be searched.
