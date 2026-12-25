# Conjecture 2 of arXiv:2502.14543 is false for every n >= 3

**Source.** A. Valyuzhenich, K. Vorob'ev, *On strong nodal domains for eigenfunctions of Hamming graphs*, arXiv:2502.14543v1, Section 9.

**Conjecture 2 (as printed).** For any eigenfunction f of H(n,3), n >= 1, with eigenvalue 3n we have SND(f) >= n+1.

Here H(n,3) has vertex set Z_3^n, with adjacency = differing in exactly one coordinate. Eigenvalues are those of the Laplacian D-A. SND(f) is the number of components of the subgraph induced on {f>0} plus the number for {f<0}. The authors' experiments for n = 2, 3, 4 found 3, 4, 5.

**Verdict.** False.

**Theorem.** For every n >= 2 the minimum of SND(f) over eigenfunctions of H(n,3) with eigenvalue 3n is exactly 3.

So the conjecture holds for n = 1, 2 (for n = 1, a nonzero f with sum zero has both signs) and fails for all n >= 3. This also answers the case q = 3, i = n that the paper leaves open in its Problem 3.

## Explicit counterexample, n = 3

Values on Z_3^3 in lexicographic order:

    -16 15 1 | 4 -7 3 | 12 -8 -4
      4 -5 1 | 4 -2 -2 | -8 7 1
     12 -10 -2 | -8 9 -1 | -4 1 3

Every line sums to zero. The 14 positive vertices are connected; the 13 negative ones form the isolated vertex 000 and a connected set of 12. So SND = 3 < 4.

## Line sums

Let L_i f(x) be the sum of f over the line through x in direction i. The eigenvalue equation for 3n reads sum_i L_i f = 0. Since <f, L_i f> = (1/3)||L_i f||^2, pairing with f gives sum_i ||L_i f||^2 = 0. So f is an eigenfunction iff f is nonzero and sums to zero on every line.

## Lower bound: SND(f) >= 3 for n >= 2

Let |f| attain its maximum M > 0 at v; replacing f by -f, assume f(v) = M. If a neighbour w of v had f(w) > 0, the third point of their line would have value -M - f(w) < -M, a contradiction. So {v} is a positive domain by itself.

The line through v in direction 1 contains u with f(u) < 0. The line through u in direction 2 contains a point p with f(p) > 0, and p differs from v in coordinate 1. So there are at least two positive domains and at least one negative one.

## Construction: SND = 3 for every n >= 2

Call f *good* if

1. f has no zero and sums to zero on every line;
2. P = {f>0} is connected;
3. {f<0} = {v} ∪ N, where v is isolated in {f<0} and N is connected;
4. for some direction i and some z, both z and Tz are negative, where T is translation by the unit vector e_i.

A good f has SND(f) <= 3, hence = 3.

**Base, n = 2.** Rows (-4,1,3), (1,1,-2), (3,-2,-1), with v = (0,0), z = (2,1), i = the second coordinate.

**Step.** Let f be good on H(n,3) and let ε > 0 satisfy ε|f(Tx)| < |f(x)| for all x. Define F on H(n+1,3) by its layers in the new coordinate:

    F(0,x) = f(x),   F(1,x) = -f(x) - ε f(Tx),   F(2,x) = ε f(Tx).

F sums to zero on all lines and has no zero. Layer 1 has the sign of -f.

*Facts used.* All neighbours of v are positive. So z and Tz, which are negative and adjacent, both differ from v and lie in N. The line through them sums to zero, so T²z is in P. Also Tv and T²v are in P.

*Positive set.* It is P in layer 0, N ∪ {v} in layer 1 and T^{-1}P in layer 2.

- T^{-1}P is connected and contains v, Tv and Tz.
- P×0 is connected and joined to layer 2 at Tv.
- N×1 is connected and joined to layer 2 at Tz.
- (1,v) is joined to (2,v).

So the positive set is connected.

*Negative set.* It is N ∪ {v} in layer 0, P in layer 1 and T^{-1}N ∪ {T^{-1}v} in layer 2.

- T^{-1}N is connected and contains z and T²z.
- N×0 is joined to it at z, and P×1 at T²z.
- (2,T^{-1}v) is joined to (1,T^{-1}v), since T^{-1}v is a neighbour of v and hence in P.
- (0,v) has only positive neighbours: those in layer 0 by goodness, (1,v) because f(v) < 0, and (2,v) because Tv is in P.

So the negative set is an isolated vertex plus one connected set. Condition 4 persists with (0,z) and the same direction. So F is good. ∎

Taking K = 1/ε an integer and scaling by K gives integer examples.

## Verification

- `solution.lean` proves both `min_SND` (the theorem above, for all n >= 2) and `solution : ¬ Statement`. The checker printed PASS, id `own_arXiv_2502_14543_Conjecture_2_82dde5d1`, using only the axioms propext, Classical.choice and Quot.sound.
- `verify.py` builds the functions in exact integers for n = 2,...,8 and checks the eigenvalue equation and the domain count: 3 each time. It also confirms an independent n = 3 witness found earlier by simulated annealing.

## What remains uncertain

Only novelty. Web searches, a local copy of trackers and GitHub searches by arXiv number found no earlier disproof. GitHub keyword searches were refused by rate limits, and Zenodo, the Palomar registry and Semantic Scholar could not be reached.

## Reference

A. Valyuzhenich, K. Vorob'ev, arXiv:2502.14543 (2025).

## Correction (December 25, 2026): not first

S. Patel, MathDB, 21 August 2026, https://mathdb.com/p/pa4abe1fe0ce/conjecture-on-strong-nodal-domains-of-ternary-hamming-graphs , refutes the conjecture with an explicit eigenfunction on H(5,3). Our file proves more: the minimum is exactly 3 for every n >= 2.

Our work was found independently and is checked in Lean, but it is not the first.
