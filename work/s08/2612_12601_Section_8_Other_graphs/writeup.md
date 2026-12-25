# Prime labelings of cylinders and tori

## Source and statement

Source: K. Serraj, *Every planar grid graph admits a prime labeling*, arXiv:2612.12601v1, Section 8, "Other graphs". Called [S] below.

A graph on N vertices is **prime** if its vertices can be labeled bijectively by {1,...,N} so that adjacent vertices get coprime labels. Section 8 of [S] says that the method "should therefore apply" to the cylinders P_m □ C_{2n} and the tori C_{2m} □ C_{2n}, that all sufficiently large ones are prime by Haxell, Pikhurko and Taraz, and that "the problem is again to obtain a statement for all of them". The literal all-sizes statement examined here is

> (*) Every cylinder P_m □ C_{2n} (m, n ≥ 1) and every torus C_{2m} □ C_{2n} (m, n ≥ 2) is prime.

[S] does not assert (*); it asks for a statement covering all sizes. (*) is the form in which the problem was handed to us.

## Verdict

**(*) is false: C_4 □ C_4 is not prime.** This is Theorem 1. It has a short proof by hand and is formalized in `solution.lean`.

**It is the only exception.** This is Theorem 2:

> Let n ≥ 2 and m ≥ 1. Every cylinder P_m □ C_{2n} is prime. For m, n ≥ 2 the torus C_{2m} □ C_{2n} is prime if and only if (m,n) ≠ (2,2).

Theorem 2 is proved on paper with computer assistance. It relies on lemmas of [S], quoted below, and on two computations: `small.cpp` for N < 60000 and `certs.py` for 60000 ≤ N ≤ 2^84. **Theorem 2 is not formalized in Lean; only Theorem 1 is.**

The case m = 2 of the cylinder statement is the prism C_{2n} □ P_2. Its primality for all n was a conjecture in the literature (see References).

The non-primality of the hypercube Q_4 = C_4 □ C_4 appears to be known: a CREU project report states it. We saw only a search extract of that report. We claim no novelty for Theorem 1 as a fact about Q_4.

C_2 is not a simple graph. If it is read as a single edge, P_m □ C_2 is a ladder and is prime by [S, Theorem 3.8].

## 1. C_4 □ C_4 is not prime

**Theorem 1.** C_4 □ C_4 has no prime labeling.

*Proof.* The graph has N = 16 vertices, so 8 labels are even, and no two of them are adjacent. In each of the four perfect matchings {(i,j),(i,j+1)} with j even, the same with j odd, and the two analogous ones in the other direction, there are 8 edges, each containing at most one even label. So each edge contains exactly one. These matchings cover all edges, so the parity of the labels alternates along every edge. The even labels therefore fill one class X of the bipartition by i+j mod 2, and the odd labels fill the other class Y, with |X| = |Y| = 8.

Let q, r be distinct vertices of X. They are at distance 2 or 4. At distance 2 they have exactly two common neighbors, so |N(q) ∪ N(r)| = 4+4−2 = 6. At distance 4 they have none, and the union has 8 elements. So at most 2 vertices of Y are adjacent to neither q nor r. Take q, r to be the vertices labeled 6 and 12. The three vertices labeled 3, 9, 15 lie in Y and are adjacent to neither. This is a contradiction. ∎

An exhaustive backtracking search (`checks.py`) confirms this. The Lean file proves `¬ Statement` through the theorem `torus_four_four_not_prime`.

## 2. Plan of the proof of Theorem 2

P_1 □ C_{2n} = C_{2n} is labeled 1,2,...,2n around the cycle. From now on G is one of

* a torus C_s □ C_t with s, t ≥ 4 even, or
* a cylinder P_m □ C_t with m ≥ 2 and t ≥ 4 even.

N is the number of vertices, which is even, and h = N/2. There are three ranges:

| range | method |
|---|---|
| N < 60000 | explicit labelings by computer (Section 6) |
| 60000 ≤ N ≤ 2^84 | the deterministic method of [S, Section 5] with a new layout and new certificates (Section 4) |
| N ≥ 10^25 | the probabilistic method of [S, Section 6] with the new layout (Section 5) |

Since 10^25 < 2^84, the ranges cover everything.

## 3. The layout

**Lemma 3.1.** Let G be as above. There are a bipartition V(G) = U ⊔ V with |U| = |V| = h, a bijection pos: V(G) → {0,...,N−1}, and an integer B with 4 ≤ B ≤ 2√N such that

* (L1) |pos(w) − pos(w')| ≤ B for adjacent w, w';
* (L2) writing U[a,b) and V[a,b) for the sets of elements of U and V with position in [a,b), we have ||U[a,b)| − |V[a,b)|| ≤ 2 for all 0 ≤ a ≤ b ≤ N. In particular both sets have at most ⌊(b−a)/2⌋+1 elements.

Moreover every vertex has between 1 and 4 neighbors, and every edge joins U and V.

*Proof.* Let U and V be the classes of i+j mod 2. This is a proper coloring because all cycles have even length.

*Case (a): the j-direction is a cycle C_t and the i-direction has size s ≤ t.* This covers tori with s ≤ t and cylinders with m = s ≤ t. Fold the cycle: put p(j) = 2j for j < t/2 and p(j) = 2(t−1−j)+1 for j ≥ t/2. This is a permutation of {0,...,t−1}, and cyclically adjacent j, j' satisfy |p(j)−p(j')| ≤ 2. Indeed the difference is 2 inside each half, and it is 1 for the pairs {0,t−1} and {t/2−1,t/2}. Put pos(i,j) = i + s·p(j) and B = 2s. Edges in the i-direction change pos by at most s−1, and the others by at most 2s. Finally s ≤ √N.

*Case (b): a cylinder P_m □ C_t with t < m.* Let the columns be the cycles, pos = (index on the cycle) + t·(index on the path), and B = 2t. Edges in the cycle direction change pos by at most t−1, and the others by t. Again t ≤ √N.

For (L2), let δ(k) = |U[0,k)| − |V[0,k)|. We show δ(k) ∈ {−1,0,1}; then (L2) follows since |U[a,b)| − |V[a,b)| = δ(b) − δ(a). Colors alternate along a column. If the column size is even, complete columns contribute 0 and an initial piece of a column contributes 0 or ±1. If it is odd, we are in case (a) with a path as column. The column with cycle index j has excess (−1)^j, and an initial piece of it has excess 0 or (−1)^j. In the order 0, t−1, 1, t−2, 2, ... the signs are +,−,−,+,+,−,−,..., so the sums over complete columns run through 0,1,0,−1,0,1,0,.... The next sign is + after −1, − after 1, and after 0 any sign is harmless. So δ(k) ∈ {−1,0,1} always. With k = N we get δ(N) = 0, because t is even, hence |U| = |V|. The last assertion of (L2) follows from |U[a,b)| + |V[a,b)| = b−a. ∎

The lemma is also tested on 330 graphs by `checks.py`.

**What is reused from [S].** Theorem 2.4 of [S] (the flow reduction to Hall's theorem) is stated for grids. Its proof uses only that G is bipartite with classes of sizes ⌈N/2⌉ and ⌊N/2⌋ and that all degrees are at most 4. So it holds for our G verbatim, and we use it with the notation of [S, Section 2.3]: masks, O′(A), E′(D), μ, μ̃, reserves W_O and W_E of size W, ε(A,D), σ, N_σ. We re-read this proof and the proofs in Sections 5 and 6 of [S] line by line for this purpose.

## 4. The range 60000 ≤ N ≤ 2^84

We follow [S, Section 5], with P_0 = {3,5}. The number m of [S], which there bounds the bandwidth and is at most √N, is replaced by B ≤ 2√N. Everything that changes is listed here.

**Parameters.** On an interval N_lo ≤ N ≤ N_hi put s_lo = ⌊√N_lo⌋, W = ⌊ωh⌋, and let β_B be a rational number with 2/√N_lo ≤ β_B. Then B/N ≤ 2/√N ≤ β_B; this replaces (5.1) of [S], where m/N ≤ 1/s_lo. The sets O^w, E^w, E^hi are as in [S, Section 5.2]. ϑ_1, ϑ_2, β denote the prime-counting bounds from the Chebyshev estimates [S, Lemma 5.2]:

* π(h) ≥ ϑ_1 h,
* π(N) ≥ ϑ_2 h,
* π(N/32) ≤ βh.

The program checks

* (4.2) N_hi < 1009^{b_∞+1}, and N_hi is less than the product of the b_Q+1 smallest primes ≥ 11;
* (4.3) ω ≤ 0.1999, ω s_lo ≥ 10, ω⌊N_lo/2⌋ ≥ 65;
* (4.4) ω + 1/s_lo + 2/N_lo ≤ ϑ_1;
* (4.5) ω + β ≤ ϑ_2;
* (4.6) 2β_B + 4/N_lo + β ≤ ϑ_1.

**Reserves.** The facts needed are 65 ≤ W ≤ N/10, B+2 ≤ W, W ≤ |O^w|, W ≤ |E^w|, B+2 ≤ |E^hi|.

* The first is clear from (4.3).
* ωN ≥ ωs_lo√N ≥ 10√N ≥ 5B gives W > ωN/2 − 1 ≥ 2.5B − 1 ≥ B+2.
* π(√N) ≤ √N/2 + 1 ≤ h(1/s_lo + 2/N_lo), so |E^w| ≥ π(h) − π(√N) ≥ ωh by (4.4).
* |O^w| ≥ π(N) − π(N/32) ≥ ωh by (4.5).
* |E^hi| = π(h) − π(N/32) ≥ (ϑ_1−β)h ≥ 2(B/N)h + (4/N)h = B+2 by (4.6).

**The bijection σ.** Define cuts c_1 ≤ c_2 ≤ c_3 ≤ c_4 in the order pos as in [S, (2.6)], with strips for the masks (0,1), safe, (0,0), (1,0), (1,1). Define σ as in [S, Lemma 5.4] with m replaced by B:

* in each strip the multiples of 7 come first, up to the cut d_D;
* the first and last B positions of the safe strip carry labels from a set E_bd ⊆ E^hi with |E_bd| = B+2;
* the last B positions of the strips (0,0) and (1,0) carry labels of smallest weight w_Q.

The proof needs c_1+2B ≤ c_2, c_D^−+B ≤ d_D and d_D+2B ≤ c_D^+. By (L2), |V[a,b)| ≥ B+1 implies b−a ≥ 2B, and |V[a,b)| ≥ (B+3)/2 implies b−a ≥ B. It therefore suffices that:

* W ≥ B+2, shown above;
* |E′_7(D)| ≥ ⌊N/210⌋ ≥ √N + 3/2 ≥ (B+3)/2, true for N ≥ 60000 (at 60000: 285 ≥ 246.5; and x²/210 − 1 − x − 3/2 is increasing for x ≥ 105);
* |E′_{7̄}(D)| ≥ 6(N/210 − 1) ≥ B+1 for D ≠ (0,0), and ≥ 9N/70 − 48 ≥ B+1 for D = (0,0). Both hold for N ≥ 60000.

**The sets U_D.** Put U_(0,1) = U[0,c_1), U_(0,0) = U[c_2,c_3−B), U_(1,0) = U[c_3,c_4−B), U_(1,1) = U[c_4,N), and U_safe = U[c_1+B,c_2−B). By (L1) and (L2), exactly as in [S, Corollary 2.5]:

* |E′(D)| − |U_D| ≤ 2 for D ∈ {(0,1),(1,1)}, and ≤ ⌊B/2⌋+3 for the other two masks;
* |U_safe| ≥ W − B − 4, and all neighbors of U_safe carry reserve labels.

So Theorem 2.4 of [S] applies (with b = 15) as soon as

(4.7) Σ ε(A,D) μ̃(A,D) + 2B + 48 ≤ W.

Since W > ωN/2 − 1 and ε ≤ 1, (4.7) follows from

(4.8) Σ_{A⊥D} ε(A,D) μ(A,D) − ω ε(00,00) + 4β_B + 104/N_lo ≤ ω.

Indeed the left side of (4.7) is at most (N/2)(ω − 4β_B − 104/N_lo) + 1 + 2B + 48 ≤ ωN/2 − 3 < W, using (N/2)·4β_B ≥ 2B and (N/2)·104/N_lo ≥ 52.

**The constants of [S, Sections 5.4–5.8].** The proofs of Lemmas 5.5–5.13 of [S] go through with the following changes.

1. In χ_U, κ, λ every 1/s_lo comes from m/N and becomes β_B. The 1/s_lo in the second moment bound of ξ_k comes from √N and stays as it is.
2. In a folded layout a vertex of U_D may have up to four neighbors in the adjacent strip, not just two as in [S, Lemma 2.2(c)]. This number enters only in the term 124ρ(A)/N_lo of ψ_X, which counts two border neighbors, each excluding at most a proportion 62ρ(A)/N_lo of O′(A). It becomes 248ρ(A)/N_lo.
3. In ψ_Y the term 120ρ_U(D)/(c(D)N_lo) stays. It counts the at most four vertices adjacent to one single vertex of the border set.

Lemma 5.5(b),(c) uses only (L1). Lemma 5.6 uses only (L2) and the size bounds above. Lemmas 5.7–5.10 are statements about integers. Proposition 5.11 uses only that degrees are at most 4 on both sides. Lemma 5.12 and Proposition 5.13 are formal.

**Certificates.** `certificates.json` contains 8 intervals covering [60000, 2^84]. For each interval it gives ω, the thresholds t of bound (C), and for each of the nine compatible pairs (A,D) the number ε(A,D) and a chain of steps X_k, Y_{k,r}, C_t of the first or second kind, as in [S, Section 5.8]. `python3 certs.py check certificates.json` recomputes all constants from the formulas, including the moment table, in integer and rational arithmetic with directed rounding (unit 10^−12). It checks (4.2)–(4.6), all chains and (4.8). The recomputed moment table agrees with [S, Table 5.2] in every entry. The program is written from the formulas in the paper and shares no code with the programs accompanying [S]. Output:

```
[60000, 90000] omega=0.0604 (limit 0.06048) bQ=4 binf=1 chains 9/9 steps 170 budget 0.058344 ok
[90000, 360000] omega=0.0538 (limit 0.05387) bQ=4 binf=1 chains 9/9 steps 104 budget 0.052594 ok
[360000, 5760000] omega=0.0449 (limit 0.04490) bQ=5 binf=2 chains 9/9 steps 119 budget 0.044056 ok
[5760000, 23592960000] omega=0.0294 (limit 0.02946) bQ=7 binf=3 chains 9/9 steps 111 budget 0.027653 ok
[23592960000, 1546188226560000] omega=0.0202 (limit 0.02021) bQ=10 binf=5 chains 9/9 steps 111 budget 0.011902 ok
[1546188226560000, 101330991615836160000] omega=0.0152 (limit 0.01527) bQ=13 binf=6 chains 9/9 steps 109 budget 0.010436 ok
[101330991615836160000, 6640827866535438581760000] omega=0.0122 (limit 0.01227) bQ=16 binf=8 chains 9/9 steps 107 budget 0.010760 ok
[6640827866535438581760000, 19342813113834066795298816] omega=0.0120 (limit 0.01205) bQ=16 binf=8 chains 9/9 steps 112 budget 0.010723 ok
ALL CHECKS PASSED
```

So G is prime for 60000 ≤ N ≤ 2^84.

## 5. The range N ≥ 10^25

We follow [S, Section 6] with P_0 = {3,5,7}, W = ⌊N/(30⌊log_2 N⌋)⌋ and ε = W/N. Instead of diagonal strips we use intervals in the order pos. Cut V into consecutive intervals: V_safe of size W, then V_D of size |E′(D)| for the eight masks D. For an interval V_* = V[a,b) let U_* = U[a+B, b−B), which is empty if b−a < 2B. By (L1) all neighbors of U_* lie in V_*; the sets U_* are disjoint; and by (L2)

|U_*| ≥ |V_*| − 2(⌊B/2⌋+1) − 2 ≥ |V_*| − B − 4.

If b−a < 2B this also holds, since then |V_*| ≤ B+1.

* **Budget.** In [S, Theorem 2.4] with b = 3, take Δ_safe = Δ_D = B+4 and ε(A,D) = W/N. The left side of (H4) is at most W/2 + 9(B+4) + 4 + 210 ≤ W/2 + 18√N + 250. This is at most W, since W ≥ 80√N + 4000: this is what the proof of [S, Lemma 6.2] shows before it uses √N ≥ m.
* **Sizes.** 2√N + 4 ≤ 10^{−6}·N/211 for N ≥ 10^25, so [S, (6.3)] holds: |V_D| ≥ N/211, |U_D| ≥ N/220, |V_D| ≤ 1.001|U_D|.
* **The rest.** Lemmas 6.2–6.6 of [S] are statements about integers. Lemmas 6.7–6.9 use only (6.3), that N_G(u) ⊆ V_D for u ∈ U_D, and that all degrees are at most 4 (so that at most 16 vertices u_2 share a neighbor with a given u_1). They give bijections σ_D: V_D → E′(D) for which hypothesis (H3) holds with ε(A,D) = W/N.

Theorem 2.4 of [S] then gives a prime labeling. We rechecked the numerical constants in Lemmas 6.4–6.9, and the two finite products of Lemma 6.6 are recomputed in `checks.py`.

## 6. The range N < 60000

If m ≥ 4 is even, P_m □ C_t is a spanning subgraph of the torus C_m □ C_t. For t = m = 4 this torus is not prime, so P_4 □ C_4 needs its own labeling, given below. It therefore suffices to label

* all tori C_s □ C_t, 4 ≤ s ≤ t even, except (4,4);
* all cylinders P_m □ C_t with m ≥ 3 odd, t ≥ 4 even;
* all prisms P_2 □ C_t, t ≥ 4 even;
* P_4 □ C_4.

P_4 □ C_4 has the following prime labeling (rows are the copies of C_4, columns the copies of P_4; checked in `checks.py`):

```
 6  7 12  5
 1 10 11  2
 4  3  8  9
15 14 13 16
```

`small.cpp` finds a labeling for each graph of the first three kinds with N < 60000. It starts from a snake labeling: each column is a block of consecutive integers, and the blocks are ordered along the cycle of [S, Lemma 4.3], so that most or all sums on horizontal edges are prime. It then removes the remaining bad edges by exchanging labels of equal parity. How a labeling is found does not matter for the proof. Every labeling is passed to a separate function `verify`, which checks directly that it is a bijection onto {1,...,N} and that all edges, including the wrap-around edges, have coprime labels.

RUNRESULT

## 7. What remains uncertain

* Theorem 1 is checked by the Lean kernel.
* Theorem 2 depends on Theorem 2.4, Sections 5.4–5.8 and Section 6 of [S], a recent preprint. Its author reports a Lean formalization for grids. We re-read the parts used but did not re-run that Lean code, and our modified version is not formalized.
* Theorem 2 also depends on the correctness of `certs.py` and `small.cpp`. The labelings found by `small.cpp` are not stored, but the program is deterministic and prints a hash.
* Prior art: arXiv full-text search, Zenodo, MathOverflow and Gallian's survey could not be opened, and most GitHub searches were refused by a rate limit. Web searches found no proof for cylinders or tori.

## References

* K. Serraj, Every planar grid graph admits a prime labeling, arXiv:2612.12601v1 (2026). Read in full text for the sections used; ancillary files at github.com/passhatk/grid-prime-labeling.
* P. Haxell, O. Pikhurko, A. Taraz, Primality of trees (cited from [S]): all sufficiently large bipartite graphs without a K_h-minor are prime.
* CREU Team Final Report 1 (cra.org): states that Q_4 is not prime. Only a search extract was seen.
* Prime vertex labelings of several families of graphs (arXiv:1503.08386; Involve 10 (2017)): prisms C_n □ P_2, partial results and the conjecture for even n. Only search extracts were seen.
