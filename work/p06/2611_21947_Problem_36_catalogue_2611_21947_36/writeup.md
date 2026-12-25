# Problem 36 of arXiv:2611.21947: already settled by known determinant bounds

**Verdict: already solved in substance** by R. P. Brent and J. H. Osborn (2013), sharpened by Brent, Osborn and W. D. Smith.
Those papers bound the maximal determinant and do not mention volume ratios. The translation is identity (72) of the
source itself. No new mathematics is claimed here.

## Statement
T is an n-simplex, P an n-parallelotope, vr(P,T)^n = inf vol(P)/vol(a(T)) over affine a with a(T) in P, and
delta(n) = (n+1)^((n+1)/2) / (2^n n!). Problem 36: "Find an upper bound for vr(P,T) when n+1 is not a Hadamard number,
which nearly matches the delta(n)^(-1/n), for example in the spirit of Theorem 27. At the very least, show that
vr(P,T) ~ delta(n)^(-1/n)." In the source f ~ g means f/g -> 1 (Definition 2).

## Translation
Let g_m be the maximal determinant of an m x m matrix with entries +-1, and R(m) = g_m / m^(m/2) <= 1 (Hadamard).
A largest simplex in [0,1]^n can be taken with vertices at cube vertices, one of them 0 (the volume is convex in each
vertex; then use the symmetry of the cube). So its volume is f_n/n!, where f_n is the maximal 0/1 determinant of order n,
and g_{n+1} = 2^n f_n (equation (72)). Hence vr(P,T)^n = 2^n n!/g_{n+1}, and

    vr(P,T) / delta(n)^(-1/n) = R(n+1)^(-1/n) >= 1.        (*)

(The source prints "delta(n) = f_n/n!"; that equality holds only when n+1 is a Hadamard number.)

## What the literature gives
1. Brent-Osborn, arXiv:1208.1805, Corollary 13: 0 <= m ln m - 2 ln g_m = O(m^(21/40) ln m).
   With m = n+1, (*) gives vr(P,T) = delta(n)^(-1/n) (1 + O(n^(-19/40) ln n)). This is the requested asymptotic, with a
   rate resting on the same prime-gap theorem as Theorem 27 of the source.
2. Brent-Osborn-Smith, arXiv:1211.3248, Theorem 4: R(m) > 3^(-(d+3)) for every m, where d = m - h and h is the largest
   Hadamard order <= m. By (*), vr(P,T) < 3^((d+3)/n) delta(n)^(-1/n) for every n, with d taken for m = n+1. The same
   paper derives d = O(m^(1/6)) from Livinskyi's results (its equation (2)), so
   vr(P,T) = delta(n)^(-1/n) (1 + O(n^(-5/6))).
   The proof of Theorem 4 there uses computer calculations; its Lemma 15 has only a sketched proof.
3. Under the Hadamard conjecture d <= 3, and the factor is 1 + O(1/n) (same papers; also arXiv:1402.6817).

## Short check of the asymptotic claim
Let h <= m be a Hadamard order and d = m - h. Bordering the 0/1 matrix of order h-1 by an identity block of size d gives
g_m >= 2^d h^(h/2) (Lemma 7 of arXiv:1208.1805). Hence, for h >= 1,

    0 <= m ln m - 2 ln g_m <= m ln m - h ln h <= d (1 + ln m),

by the mean value theorem for x ln x. Orders 2(q+1), q an odd prime, are Hadamard (Paley), so prime gaps O(x^(21/40))
(Baker-Harman-Pintz) give d = O(m^(21/40)). Dividing by 2n and using (*) gives the rate in item 1. For the bare
asymptotic, d = o(m/ln m) suffices.

## Limits of this check
- Read: the relevant passages of arXiv:2611.21947, 1208.1805, 1211.3248 and 1402.6817, not every proof in them.
- Livinskyi's thesis, Paley, and Baker-Harman-Pintz were not opened; they are cited through the papers above.
- GitHub issue searches by content were rate-limited; Zenodo, the Palomar registry and Semantic Scholar were unreachable.
  This does not affect the verdict.
- No Lean formalization was made.

## References
- arXiv:2611.21947, Problem 36, Theorems 27 and 43, equations (69)-(72).
- R. P. Brent, J. H. Osborn, General lower bounds on maximal determinants of binary matrices, Electron. J. Combin. 20(2) (2013) P15, arXiv:1208.1805.
- R. P. Brent, J. H. Osborn, W. D. Smith, Lower bounds on maximal determinants of +-1 matrices via the probabilistic method, arXiv:1211.3248.
- R. P. Brent, J. H. Osborn, W. D. Smith, Lower bounds on maximal determinants of binary matrices via the probabilistic method, arXiv:1402.6817.
