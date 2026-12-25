# Correctness check: Arxiv.1601.03081 crystals_components_unique (partial claim)

Verdict: not refuted. The claim is "not proved, no counterexample up to 1e36", and it holds up when I check it independently.

## Formal statement
I read UniqueCrystalComponents.lean. `IsCrystalWithComponents n a b` is: Odd n, 1<a, 1<b, n=ab, and 2(a+1)(b+1) | (a+b)^2+(ab+1)^2. The target asks for {a,b}={c,d} as Finsets. This matches the paper's uniqueness conjecture. I found no formalization flaw.

## Math checked by hand
- With a=2u-1 and b=2v-1, the API-equivalent condition (a+1)(b+1) | (a+b)^2 becomes 4uv | 4(u+v-1)^2, that is, uv | (u+v-1)^2. Correct.
- Vieta: v^2-((k-2)u+2)v+(u-1)^2=0. So v' = (k-2)u+2-v = (u-1)^2/v, and v' < u when u < v. Correct.
- k<=2 is impossible, since it forces (u-1)^2+(v-1)^2<=1, so u=v=2, and then 9=4k fails. u=v is impossible, since u does not divide (2u-1)^2. Correct.
- The chain base is (1,k). For k=3 the chain is 1,3,4,3,1, which gives only 35. For k=4, u_j=j^2. Correct.
- (F1+1)/2 = k(k-1)(2k-3), and for the m=2 family, (n+1)/2 = v(v-1)(v-2)(2v^2-6v+3). I verified this identity with sympy. The genus-4 claim is consistent with a degree (3,5) superelliptic-type curve. I did not compute it rigorously, but no conclusion depends on it.
- The monotonicity claims are not needed for the computational result, because all values are sorted or inverted exactly.

## Independent computation (my own code, in scratch/verify/uc/)
- brute.c checks the original definition with 128-bit arithmetic over all odd a<=b with ab<=1e8. It finds 402 pairs and no n with two decompositions. The set equals the chain classification (chain.py, exact Python integers).
- big.c is my own design. It uses an exact u128 enumeration of the k>=5, m>=2 chains, sorts them, and checks for duplicates. It checks membership in F1 (m=1, k>=3) and in F2 (k=4, j>=3) by long-double estimate plus exact adjustment, with the inversion self-tested. It scans every F2 value against F1. Result up to N=1e36: 12,136,596 values in the k>=5, m>=2 class, which matches their count exactly and is cross-checked by a pure-Python bigint count (cnt.py). There are 0 duplicates, 0 G-in-F1, 0 G-in-F2 and 0 F2-in-F1.
- Pitfalls I hit and fixed in my own code, which I note so the count can be trusted: the m=1 pair must be excluded from G, F2 must start at j=3 (j=2 gives 119, which is F1(4) and the same decomposition), and u128 overflow when forming the product must be guarded. Before the overflow guard my count was 12,171,663, so the count is sensitive to this bug. With the guard it matches theirs.

## Sources
I read PR 10585 locally from the git diff of refs/pull/10585/head. It adds only variants (same_ratio, ratio_three, card_primeFactors_le_two, card_mod8_le_one), and the main theorem is still `sorry`. This is consistent with the claim. I did not open lefttosolve2/open-math-agents, arXiv, Zenodo, Palomar or Semantic Scholar.
