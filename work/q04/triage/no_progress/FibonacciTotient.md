# Arxiv.«2604.17847».exists_prime_rankOfApparition_dvd_pisanoPeriod

## Formal statement
For a prime q ≠ 2 with (totientClasses q).Nonempty, there is a prime p with p ≡ 1 [MOD q] and
rankOfApparition p ∣ pisanoPeriod q. Here totientClasses q = {r < π(q) | ∀ m > 0, m % π(q) = r → q ∣ φ(F_m)}.
This is Conjecture 4.4 of Goel, arXiv 2604.17847 (v3 read locally).

## Faithfulness
For a prime q both sInf sets are nonempty, so π(q) > 0 and z(p) > 0 for every prime p. The restriction m > 0
makes no difference. The formalization matches the paper.

## Prior art
prior.py found only the formal-conjectures file itself. The GitHub search hit rate limits, and Zenodo, Palomar
and citing-papers lookups are blocked on this machine. A web search showed only the paper. Issue 9858 / PR 9859
add the statement and do not resolve it. Sources I could not open: Zenodo, Palomar, Semantic Scholar, and
GitHub issue search (rate limited).

## Reformulation (elementary, checked by hand)
Let N = π(q).
(a) If the conclusion holds with prime p, then for every m with N | m we have z(p) | m, so p | F_m and
    q | p − 1 | φ(F_m). So 0 ∈ S(q).
(b) Suppose 0 ∈ S(q) and q is not a Wall–Sun–Sun prime, i.e. z(q²) = q·z(q). Take m = N. Then q | φ(F_N).
    So either q² | F_N, or some prime p | F_N has q | p − 1.
    - q² | F_N would mean q·z(q) | N. But q ∤ N: for q ≠ 5, N | q² − 1; and π(5) = 20 is not divisible by 25.
      Contradiction.
    - So there is a prime p | F_N with p ≡ 1 (mod q), and z(p) | N. That is the conclusion.
Hence, for q not Wall–Sun–Sun, the conclusion ⇔ 0 ∈ S(q) ⇔ q | φ(F_{π(q)}).
The statement is therefore equivalent to: if S(q) ≠ ∅, then 0 ∈ S(q).

To prove it, one would have to show the following. For every class r ≠ 0 that is not "aligned" (all p ≡ 1 mod q
have z(p) ∤ π(q)), some m ≡ r has F_m with no prime factor ≡ 1 (mod q). That is a claim about the full
factorization of F_m along a progression, and no current technique gives it.

A random-integer heuristic expects roughly (1/(q−1)) log log F_m prime factors ≡ 1 mod q. The chance that there
are none decays only like a power of log m, so along a progression there should be infinitely many such m.
The conjecture is therefore heuristically true but out of reach.

For a Wall–Sun–Sun prime q, 0 ∈ S(q) holds automatically, since q² | F_m whenever π(q) | m. The conjecture then
asserts that F_{π(q)} has a prime factor ≡ 1 mod q. No argument for this is known, and no such q is known.

Remark: the paper's "verified for q ≤ 50,000" must rely on factorizations of F_m to show S(q) is empty. Its
rigor is not assessed here.

## Verdict
no_progress. Tractability 1.
