# arXiv:2510.24280v2, Conjecture 15: already solved (by others), with a second proof

**Source.** A. Bhagat, T. Kulkarni, U. Larsson, D. Murali, *Tie-breaking in self interest cumulative
subtraction games*, arXiv:2510.24280v2, Section 5, Conjecture 15; outcome function: Definition 2.

**Statement.** Let S = {a, b} with 0 < a < b (the paper writes s2 = a, s1 = b). For every heap h >= 0,
ozs(h) = o1_AvA(h) - o2_AvA(h).

Here ozs(h) = max{ s - ozs(h-s) : s in S, s <= h } (0 if h < a). For AvA the outcome o = (o1, o2) is (0,0) if h < a;
otherwise o1(h) = max{ s + o2(h-s) } and o2(h) = least o1(h-s) among the maximising s.

**Verdict: already solved (true), by others.** A Lean 4 proof by the GitHub user AlyciaBHZ (commit 2c96c52,
17 December 2026) was merged on 22 December 2026 as pull request 3 of
https://github.com/lean4human/L4H-20261211-061833-6285-TwoMoveZeroSumScoresEqualAntagonisticPayoffDifferences
(`lean/proofs/proposition/Solution.lean`; statement in `lean/targets/proposition/Target.lean`). We read both files: the
target is Conjecture 15 (S = {smaller, larger}, all heaps, antagonistic tie-breaking), and a text search of the
repository's Lean files finds no `sorry`, added axiom or `native_decide`. We did not compile it. **We claim no priority.**

We found that repository only after finishing the proof below, which was obtained without it (`solution.lean`,
accepted by our Lean checker). Both proofs split at 2a <= b and use blocks of length 2b; theirs is organised around
a monotonicity condition on o(h) and o(h+b-a), ours around explicit values on each block.

## Proof

Write d = b - a, o = (f, g). For an option s of h put P_s(h) = (s + g(h-s), f(h-s)); so o(h) is the option
with the largest first coordinate and, on a tie, the smallest second coordinate. Write D(x,y) = x - y.
If ozs = f - g at the smaller heaps, then ozs(h) = max_s D(P_s(h)). So it suffices, at each h, that
the chosen option also has the largest D (*). With one legal option (a <= h < b) this is automatic.
Every heap is uniquely h = 2kb + r or h = 2kb + b + r with k >= 0, 0 <= r < b. Put K = kb.
Removing a from residual r leads, in the notation below, to:

- from the first half (h = 2kb + r, k >= 1): second half of block k-1, residual r+d, if r < a; first half of block k,
  residual r-a, if r >= a;
- from the second half (h = 2kb + b + r): first half of block k, residual r+d, if r < a; second half of block k,
  residual r-a, if r >= a.

Removing b keeps the residual r and goes to the preceding half.

### Case 1: b < 2a

Claim, for all k and 0 <= r < b:

1. o(2kb + r) = (K + e, K), where e = e_k(r) satisfies 0 <= e <= r; e = a if r >= a;
   and e_k(r) <= e_k(r+d) + d if r < a;
2. o(2kb + b + r) = (K + b, K + e_k(r));
3. (*) holds at these heaps.

*Block 0, first half.* For r < a: (0,0). For a <= r < b: r - a < a, so o = (a, 0). Hence e_0(r) = 0 or a. The
last clause of 1 holds as e_0(r) = 0 for r < a.

*First half of k implies second half of k* (induction on r). P_b = (b + K, K + e_k(r)).
- r < a: P_a = (a + K, K + e_k(r+d)). First coordinate of P_b is larger, and
  D(P_b) - D(P_a) = d - e_k(r) + e_k(r+d) >= 0 by 1.
- r >= a: P_a = (a + K + e', K + b) with e' = e_k(r-a) <= r - a < d. So a + e' < b and P_b is chosen;
  D(P_b) = b - a > 0 > a + e' - b = D(P_a).

*Block k-1 implies first half of k, k >= 1* (induction on r). P_b = (K + e_{k-1}(r), K).
- r < a: after removing a the outcome is (K, K - b + e_{k-1}(r+d)) (second half of block k-1), so
  P_a = (K - d + e_{k-1}(r+d), K). Both options have second coordinate K, so (*) is clear and
  e_k(r) = max(e_{k-1}(r), e_{k-1}(r+d) - d). This lies in [0, r].
- r >= a: P_b = (K + a, K), P_a = (a + K, K + e_k(r-a)). A tie; the antagonistic mover takes P_b (second
  coordinate K is least), which also has the larger D. So e_k(r) = a.
- Last clause of 1, r < a: first e_k(r+d) >= e_{k-1}(r+d) (from the two formulas above). Then
  e_{k-1}(r) <= e_{k-1}(r+d) + d <= e_k(r+d) + d, and e_{k-1}(r+d) - d <= e_k(r+d) + d. So e_k(r) <= e_k(r+d) + d.

### Case 2: 2a <= b (greedy play)

Let (p(r), q(r)) = o(r) for 0 <= r < b. Here only a can be removed, so p = q = 0 for r < a and
p(r) = a + q(r-a), q(r) = p(r-a) for a <= r < b. By induction: q <= p <= q + a, p + q <= r, and p <= a or q >= a.
Hence **p(r) <= d** (and q(r) <= d): if p <= a use a <= d; otherwise q >= a and p <= r - q < b - a.

Claim: o(2kb + r) = (K + p(r), K + q(r)), o(2kb + b + r) = (K + b + q(r), K + p(r)), and (*) holds.
P_b gives exactly these values in each step, so compare P_a with it (block 0, first half, is the definition).

- Second half, r < a: P_b = (K + b, K), P_a = (K + a + q(r+d), K + p(r+d)). As q(r+d) <= d and p(r+d) >= 0,
  P_a is not larger in the first coordinate and not smaller in the second.
- Second half, r >= a: P_a = (a + K + p(r-a), K + b + q(r-a)) = (K + a + q(r), K + b + p(r) - a), i.e. P_b with d
  subtracted from the first and added to the second coordinate.
- First half, k >= 1, r < a: P_b = (K, K), P_a = (K - d + p(r+d), K + q(r+d)). As p(r+d) <= d, same conclusion.
- First half, k >= 1, r >= a: P_a = (a + K + q(r-a), K + p(r-a)) = (K + p(r), K + q(r)) = P_b.

In all four cases P_b has first coordinate >= and second coordinate <= those of P_a, so it is chosen and has the
larger D. This proves (*) and the theorem. QED

## Checks

- `check_proof.py 45 12` tests all the formulas above and the conjecture for all a < b <= 45, all heaps below 24b:
  no violation. (`explore.py` holds the recursion.) The scout had tested the conjecture for b <= 120, h <= 1200.
- `solution.lean` formalises the statement with the general outcome function (all four conventions, any finite set) and
  proves it along the same lines: `First`/`Second` are Case 1, `Block` is Case 2.

## Prior art and what remains uncertain

The statement is settled by the repository above. The authors announce *Discrepancies in various 2-player self-interest cumulative
subtraction games* (Kulkarni, Larsson) as in preparation; a search extract suggests that version 1 of the paper may
say that this follow-up treats |S| = 2; we could not open version 1 or find the follow-up. Not searched: Zenodo, the
Palomar registry, Semantic Scholar (blocked); GitHub issue search hit a rate limit.

**References.** arXiv:2510.24280v2; G. Cohensius, U. Larsson, R. Meir, D. Wahlstedt, *Cumulative subtraction games*,
Electron. J. Combin. 26(4) (2019), P4.52 (background, not used).
