# Conjecture 7.7 of arXiv:2604.02964: part (a) is false, part (b) is true

**Source.** A. Hardt, R. Hodges, H. Yin, *The record statistic and forward stability of Schubert products*, arXiv:2604.02964 (v2 read), Conjecture 7.7 (record-dense regime).

**Statement.** For a permutation w, chi_j(w) = 1 if position j is not a left-to-right maximum of w, and 0 otherwise; Lambda_i(w) = sum_{j>=i} chi_j(w); FS(w) = min{n >= 1 : w in S_n}. By the Hardt-Wallach formula, equation (1.2) of the paper,

FS(u,v) = max_{1<=i<=1+max(FS(u),FS(v))} Y_i, where Y_i = Lambda_i(u)+Lambda_i(v)+i-1.

As n tends to infinity, for u, v independent and uniform:

- (a) in B_n (Boolean): E[FS(u,v)] = n + 3 + o(1);
- (b) in CoGr_n (w^{-1} Grassmannian): E[FS(u,v)] = n + sqrt(n/pi) + O(1);
- (c) in Av_n(321): E[FS(u,v)] = n + c sqrt(n) + O(1) for some c in [0.92, 0.94].

**Verdict.**

- (a) is **false**: liminf (E[FS(u,v)] - n) <= 5/2. The proof is below and in `solution.lean`, accepted by the checker as a disproof of (a). Hence Conjecture 7.7, read as the conjunction of (a), (b), (c), is false.
- (b) is **true**. The proof is below; it is not formalized.
- (c) is **not settled** here.

Numerically E[FS(u,v)] - n tends to about 1.68225 in case (a). This value is a floating-point computation, not a theorem.

## 1. Disproof of (a)

### 1.1 The recursion for B_n

B_n is the set of products of simple transpositions s_1, ..., s_{n-1} with no generator repeated. For n >= 1, B_{n+1} is the disjoint union of

1. B_n;
2. { s_n c : c in B_n };
3. { c s_n : c in B_n, c(n) != n }.

*Covering.* Suppose a word contains s_n once, w = a s_n b. The generator s_{n-1} is missing from a or from b, and that factor commutes with s_n. So w = s_n(ab) or w = (ab)s_n, with ab in B_n. If c(n) = n, then c fixes n and n+1, so c s_n = s_n c.

*Disjointness.* The value w(n+1) is n+1 in family 1, n in family 2, and c(n), which is neither n nor n+1, in family 3. Within each family the map from c is injective.

*Records.* Let c be in B_n. All values c(1), ..., c(n) are at most n.

- For w = c: the indicators at positions up to n are those of c, and chi_{n+1} = 0.
- For w = s_n c: the value n becomes n+1, so relative order in positions up to n is unchanged. The last value is n and n+1 occurs earlier, so chi_{n+1} = 1.
- For w = c s_n: positions below n are unchanged, w(n) = n+1 gives chi_n = 0, and chi_{n+1} = 1.

Also chi_n(c) = 1 exactly when c(n) != n.

So put p = chi_n(c). Passing from c to its successors replaces p by a pair (final value a of chi_n, new value p' of chi_{n+1}), where (a,p') runs over

T(0) = {(0,0),(0,1)}, T(1) = {(1,0),(1,1),(0,1)},

and chi_1, ..., chi_{n-1} do not change.

### 1.2 The reflected walk

For u, v in S_n let W_0 = 0 and W_k = max(0, W_{k-1} + chi_k(u) + chi_k(v) - 1). By induction on k, W_k >= sum_{j=i}^k (chi_j(u)+chi_j(v)-1) for 1 <= i <= k+1. Since FS(u), FS(v) <= n, every index i in (1.2) is at most n+1, and Y_i = n + sum_{j=i}^n (chi_j(u)+chi_j(v)-1). Hence

FS(u,v) <= n + W_n(u,v).   (1)

### 1.3 The certificate

Let phi = (1+sqrt 5)/2, so phi^2 = phi+1. For r >= 0 define

- G(0,0,r) = r(r+1)/2 - r + 1/4,
- G(0,1,r) = G(1,0,r) = phi r(r+1)/2 - 3r/4 + 1/2,
- G(1,1,r) = phi^2 r(r+1)/2 + r/2 + 2.

G is nonnegative for r >= 0. (For the first, G = (r^2-r)/2+1/4 >= 1/8. For the second, the discriminant of (phi/2)r^2+(phi/2-3/4)r+1/2 is negative. The third is clear.)

**Lemma.** For p, q in {0,1} and every integer r >= 0,

sum_{(a,p') in T(p), (b,q') in T(q)} G(p', q', max(0, r+a+b-1)) <= phi^4 G(p,q,r) - max(0, r+p+q-1) + 5/2.

*Proof.* Put h(0) = 1, h(1) = phi. Then sum_{(a,p') in T(p)} h(p') = phi^2 h(p): 1+phi = phi^2 and 1+2phi = phi^3. The r^2 terms of G are h(p)h(q)r^2/2, so they cancel, and for r >= 1 (where no reflection occurs, since r+a+b-1 >= 0) right side minus left side is linear in r. It is therefore enough to check r = 0, r = 1 and the slope. The exact values lie in Q(sqrt 5) and `verify.py` checks their signs exactly; rounded they are

| (p,q) | r = 0 | r = 1 | slope for r >= 1 |
|---|---|---|---|
| (0,0) | 0.9635 | 0.9635 | 1.0000 |
| (0,1), (1,0) | 0.1771 | 0.2725 | 0.3455 |
| (1,1) | 0.1041 | 0.7951 | 0.1910 |

All are positive. QED

### 1.4 Conclusion

Let N_n = |B_n|, and sum over (u,v) in B_n x B_n:

U_n = sum G(chi_n(u), chi_n(v), W_{n-1}(u,v)) >= 0, R_n = sum W_n(u,v).

By 1.1, and the Lemma with r = W_{n-1}(u,v),

U_{n+1} <= phi^4 U_n - R_n + (5/2) N_n^2.   (2)

By 1.1 also sum_{w in B_{n+1}} h(chi_{n+1}(w)) = phi^2 sum_{w in B_n} h(chi_n(w)), with value 1 at n = 1. Since h <= phi, this gives phi N_n >= phi^{2(n-1)}, so N_n^2 >= phi^{4(n-1)-2}.

Suppose E[FS(u,v)] - n >= 5/2 + delta for all n >= n_0, with delta > 0. By (1), R_n >= (5/2+delta) N_n^2 for n >= n_0, and (2) gives

U_{n+1}/phi^{4(n+1)} <= U_n/phi^{4n} - delta phi^{-10}  for n >= n_0.

So U_n/phi^{4n} is eventually negative, contradicting U_n >= 0. Hence liminf (E[FS(u,v)] - n) <= 5/2, and E[FS(u,v)] = n + 3 + o(1) is false. QED

### 1.5 Numerical value

A transfer-matrix recursion in floating point, which agrees with brute force from the definitions for n <= 7, gives

| n | E[FS(u,v)] - n | E[max_{i<=n+1} Y_i] - n |
|---|---|---|
| 200 | 1.677550 | 1.720076 |
| 500 | 1.682230 | 1.724718 |
| 1000 | 1.682246837 | 1.724734380 |
| 2000 | 1.682246840 | 1.724734383 |

So neither reading of the range of i gives 3.

## 2. Proof of (b)

A coGrassmannian permutation is a shuffle of 1, ..., k and k+1, ..., n, both in increasing order. Encode it by a word in {L,H}^n (L for values at most k). The n+1 words L^k H^{n-k} all give the identity; every other permutation in CoGr_n comes from exactly one word, so |CoGr_n| = 2^n - n. Position j is a non-record exactly when its letter is L and some earlier letter is H.

**Step 1: independent uniform words.** Conditioned on being different from the identity, the permutation of a uniform word and a uniform element of CoGr_n have the same law, and the identity has probability O(n 2^{-n}) under both. As 0 <= FS(u,v) <= 2n+1, replacing the uniform pair by the pair coming from independent uniform words changes E[FS(u,v)] by o(1).

**Step 2: extending the range to i <= n+1.** Let F = max_{1<=i<=n+1} Y_i and m = max(FS(u),FS(v)). Then F >= FS(u,v). If they differ, F is attained at some i > m+1, where Y_i = i-1 <= n, while FS(u,v) >= Y_{m+1} = m. So 0 <= F - FS(u,v) <= n - m <= n - FS(u). For 1 <= t <= n-1, FS(u) <= n-t forces u to be the identity or its word to end in H^t, so P(FS(u) <= n-t) <= 2^{-t} + (n+1)2^{-n}. Summing over t, E[F - FS(u,v)] = O(1).

**Step 3: a simple walk.** Let x_j = chi_j(u)+chi_j(v)-1 and x'_j = 1{letter j of u is L} + 1{letter j of v is L} - 1. The x'_j are i.i.d. with values -1, 0, 1 and probabilities 1/4, 1/2, 1/4. Let tau be the first index by which both words contain an H, or n if there is none. Then x_j = x'_j for j > tau and |x_j - x'_j| <= 2 for all j, so

|max_{1<=i<=n+1} sum_{j=i}^n x_j - max_{1<=i<=n+1} sum_{j=i}^n x'_j| <= 2 tau,

and E[tau] is bounded, tau being at most the maximum of two geometric variables. Since F - n is the first maximum, reversing the order of the x'_j gives

E[FS(u,v)] = n + E[max_{0<=k<=n} S_k] + O(1),

where S_k is a sum of k i.i.d. copies of x'_1.

**Step 4: the maximum.** We have S_k = T_{2k}/2 in law, jointly in k, where T is simple symmetric random walk. The maximum of T over even times up to 2n differs from its maximum M over all times up to 2n by at most 1. By the reflection principle P(M >= r) = P(T_{2n} >= r) + P(T_{2n} > r) for r >= 1, so E[M] = E|T_{2n}| - P(T_{2n} > 0). Finally E|T_{2n}| = 2n C(2n,n)/4^n = 2 sqrt(n/pi) + O(n^{-1/2}). Hence E[max_k S_k] = sqrt(n/pi) + O(1), and

E[FS(u,v)] = n + sqrt(n/pi) + O(1). QED

Check: for i.i.d. words, E[F] - n - sqrt(n/pi) = -0.5545, -0.5271, -0.5135 at n = 100, 400, 1600.

## 3. What remains uncertain

- **Part (c) is open here.** Floating-point recursions made before this work (not re-run for this note) suggest c = 3 sqrt(2 pi)/8 = 0.93999, inside the conjectured interval, with an error term that looks bounded up to n = 800. None of this is proved.
- **The limit in (a).** Existence of the limit and the value 1.68225 are numerical. What is proved is liminf <= 5/2.
- **The formal statement.** `solution.lean` defines FS(u,v) by formula (1.2), a theorem of Hardt and Wallach, and not by Schubert structure constants. The proof above rests on that theorem in the same way. The authors' repository (reference 3) says that it contains a Lean proof of (1.2); that proof was not re-checked here.
- **Prior art.** Web searches found no earlier resolution of any part. The authors' repository, last commit dated 20 October 2026, lists Conjecture 7.7 as stated and not proved. GitHub issue search was rate-limited, and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so those were not searched. The emergentmind pages on 7.7 were seen only as search extracts.

## 4. Files

- `solution.lean`: statement of (a) and its disproof, accepted by the checker (id `own_arXiv_2604_02964_Conjecture_7_7_a_ddeaeea0`; axioms propext, Classical.choice, Quot.sound).
- `verify.py`: brute force from the definitions for Boolean and coGrassmannian permutations (n <= 7), exact check of the certificate in Q(sqrt 5), and the numerical tables. Run with `python3 verify.py` (needs numpy).

## References

1. A. Hardt, R. Hodges, H. Yin, *The record statistic and forward stability of Schubert products*, arXiv:2604.02964.
2. A. Hardt, D. Wallach, *When do Schubert polynomial products stabilize?*, arXiv:2412.06976 (source of formula (1.2), used as quoted in reference 1).
3. R. Hodges, Lean formalization of reference 1, https://github.com/rhodges-math/schubert-forward-stability.
