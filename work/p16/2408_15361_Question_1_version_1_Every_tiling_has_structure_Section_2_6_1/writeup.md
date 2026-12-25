# Not every translation/reflection tiling of Z has Property S

**Source.** M. Kolountzakis, *Orthogonal Fourier Analysis on Domains*, arXiv:2408.15361v3, Section 2.6.1, Question 1, version (1).

**Question.** Let A be a finite set of integers and T a tiling of Z by translates of A and of -A. Is it true that
"there is a translational tile A' ⊆ Z which tiles Z by a set of translates B', such that every translate A'+b', b' in B',
is tiled (with translations and reflections) by A in the tiling T"?

**Reading.** A' is taken finite. The paper does not write the word, but it presents A' as the analogue of {0,...,8}, and
with A' = Z, B' = {0} the property would hold for every tiling. Infinite A' other than Z are not treated here.

**Verdict.** No. The counterexample is a tiling by the paper's own set A = {0,1,5}. The proof is checked in Lean 4
(`solution.lean`, checker id `own_arXiv_2408_15361_Question_1_version_1_989e3046`).

## The tiling

Write R = {0,4,5} = 5 - A. Then
- [0,9) = A ∪ (R+2) ∪ (A+3) = {0,1,5} ∪ {2,6,7} ∪ {3,4,8};
- [0,12) = A ∪ (A+2) ∪ (R+4) ∪ (R+6) = {0,1,5} ∪ {2,3,7} ∪ {4,8,9} ∪ {6,10,11}.

T consists of the tiled block [0,9)+9i for every i < 0, the tiled block [0,12), and the tiled block [0,9)+12+9i for every i ≥ 0.

## Proof that T does not have Property S

Suppose A' is finite, A' ⊕ B' = Z, and every A'+b (b in B') is a union of copies in T. Let l = min A', u = max A'.

**Step 1: B' is periodic to the right from points arbitrarily far left.** An integer m is in B' if and only if m+l is not in A'+b for
any b in B' with m-(u-l) ≤ b < m. (If m+l = a+b, then b ≤ m, and b = m exactly when a = l; the sum is unique.) So
B' ∩ [m-(u-l), m) determines whether m is in B'. There are finitely many patterns of B' on windows of length u-l, so two windows
starting at n < n+p, both as far left as we like, carry the same pattern, and by induction m in B' ⇔ m+p in B' for all m ≥ n.

**Step 2: a translate on the left and one on the right.** Take n very negative and x ≡ 2 (mod 9) with n+u ≤ x ≤ n+u+9. Then x is in
A'+b for some b in B' with b ≥ n, and X = A'+b lies far inside the negative half-line. By Step 1, b+9kp is in B' for
every k ≥ 0. For k large, X+9q (q = kp) lies in [12,∞). So X and X+9q are both unions of copies of T.

**Step 3: contradiction.** Let y be in X with y ≡ 2 (mod 9). On the left the copy containing y is y+{0,4,5}, so y+4 is in X. On the
right, y+4+9q ≡ 6 (mod 9), and the copy containing it is y+4+9q+{0,1,5}, because the right blocks start at residue 3 and
contain a translate of A at residue 6. So y+9+9q is in X+9q, that is, y+9 is in X, and y+9 ≡ 2 (mod 9). Starting from x, the
finite set X contains x+9k for all k ≥ 0, which is impossible. ∎

`check.py` checks on a finite window that T is a tiling and that the copies used in Step 3 are as stated.

## The companion questions

These remarks are not formalised in Lean.

**Version (2) is true: every A that tiles has a tiling with Property S.** Normalise A and its reflection R to have minimum 0, let D = max A, and
build the tiling from left to right, always covering the first free integer. The state is the set s ⊆ [1,D] of occupied positions relative to the first
free integer. A tiling of Z gives an infinite walk on finitely many states, so some state s is repeated. Going round that closed
walk enough times, the frontier advances by some L > D from s back to s. The copies placed tile A' = ([0,L) \ s) ∪ (L+s), and
1_{A'} = 1_{[0,L)} + 1_{L+s} - 1_s, so the translates A'+LZ tile Z by telescoping. Repeating the closed walk gives a tiling with Property S.

**Does a non-periodic tiling force a translational tile A' that A tiles in two ways? This stays open here.** If some state lies on two closed walks W1, W2
that are not powers of a common walk, then W1W2 and W2W1 tile the same A' (by the formula above) in different ways, so the
answer is yes for that A. Conversely, an A' tiled in two ways gives exponentially many tilings of long windows, hence such a state.
So the question is equivalent to this: if the trimmed state graph has a branching state, does it have a strongly connected component with
two different cycles? `search.cpp` checks this for all A with min 0 and max at most 17 (up to reflection): it holds in every case. This is evidence, not a proof.

## Uncertainty

- The reading "A' finite", explained above.
- Prior art: a tracker lookup and web searches found nothing on this question. GitHub issue search was rate-limited, and
  Zenodo, the Palomar registry and Semantic Scholar could not be opened, so an earlier answer may exist.

## References

- M. Kolountzakis, *Orthogonal Fourier Analysis on Domains*, arXiv:2408.15361.
- [LW96], as cited there, for the two tilings of {0,...,8} by {0,1,5} (not read by us).
- Periodicity of translational tilings of Z by a finite set is classical (Newman); the part needed is proved in Step 1.
