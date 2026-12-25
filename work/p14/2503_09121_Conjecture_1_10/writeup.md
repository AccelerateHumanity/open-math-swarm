# arXiv:2503.09121 (M. Ouyang, "On restricted sumsets with bounded degree relations"), Conjecture 1.10

## Statement (checked against the paper, v3)

Let Δ ≥ 1 be an integer, A, B finite subsets of Z with |B| ≤ |A|, and R ⊆ A × B with
deg_R(b) = |{a : (a,b) ∈ R}| ≤ Δ for every b ∈ B. Then

  |A +_R B| ≥ |A| + |B| − 1 − ⌊5Δ/2⌋,  where A +_R B = {a + b : a ∈ A, b ∈ B, (a,b) ∉ R}.

The paper does not say "nonempty", but B must be nonempty or the statement is false for trivial reasons (B = ∅ gives 0 ≥ |A| − 1 − ⌊5Δ/2⌋, which fails for large |A|). So we assume A, B ≠ ∅, as the brief does.
Known results: Theorem 1.5(i) gives |A +_R B| ≥ |A|+|B| − 3Δ. This settles Δ = 1, 2, since there ⌊5Δ/2⌋ = 3Δ − 1. The first open cases are Δ = 3 and Δ = 4, where ⌊5Δ/2⌋ = 3Δ − 2.

**Verdict: partial.** The conjecture is neither proved nor disproved. Below are (1) a rigorous necessary condition for a counterexample at Δ = 3, 4, (2) a correction to the paper's Theorem 1.9 (the tightness construction), and (3) exhaustive computer checks that go beyond what the brief reports.

## Reformulation (used throughout)

Let m = |A|, n = |B|, and δ := m + n − 1 − |A +_R B| (the "deficiency"). Put F := (A+B) \ (A +_R B). A sum s lies in F iff every representation s = a + b has (a,b) ∈ R. Hence |F ∩ (A+b)| ≤ deg(b) ≤ Δ. Conversely, any F ⊆ A+B with |F ∩ (A+b)| ≤ Δ for all b arises from R = {(a,b) : a+b ∈ F}. Therefore

  min_R |A +_R B| = |A+B| − max{|F| : F ⊆ A+B, |F ∩ (A+b)| ≤ Δ for all b ∈ B},

and the conjecture says δ ≤ ⌊5Δ/2⌋.

## 1. A necessary condition for δ ≥ 3Δ − 1

**Lemma.** Let m ≥ n ≥ 2 and Δ ≥ 1. If δ ≥ 3Δ − 1, then Δ ≤ m and

  (n − 2)Δ ≥ m(Δ − 1) + Δ(Δ − 1).

In particular m ≥ Δ(Δ + 1).

*Proof.* Write A = {a_1 < … < a_m} and B = {b_1 < … < b_n}. Call the cell (i,j) bad if a_i + b_j ∈ F. Each row j (fixed b_j) has at most Δ bad cells. For 1 ≤ i ≤ m let P(i) be the staircase made of row 1 (columns 1..i), column i (rows 1..n) and row n (columns i..m). Its m + n − 1 sums are pairwise distinct, so |A +_R B| ≥ (m+n−1) − bad(P(i)). This gives bad(P(i)) ≥ δ ≥ 3Δ − 1.

Decompose bad(P(i)) = L_i + c'_i + U_i, where:
- L_i = number of bad cells in row 1 with column ≤ i;
- U_i = number of bad cells in row n with column ≥ i;
- c'_i = number of bad cells in column i, rows 2..n−1.

Rows 1 and n are distinct because n ≥ 2. Summing over i gives Σ_i c'_i = Σ_{j=2}^{n−1} (bad cells of row j) ≤ (n−2)Δ.

Next, Σ_i L_i = Σ_p (m − p + 1), where p runs over the α ≤ min(Δ,m) distinct bad columns of row 1. This is at most Σ_{t=0}^{α−1} (m − t), and the right side increases with α for α ≤ m. The same bound holds for Σ_i U_i = Σ_q q.

- If Δ ≤ m: Σ_i (L_i + U_i) ≤ 2Δm − Δ(Δ−1). So (n−2)Δ ≥ Σ c'_i ≥ m(3Δ−1) − 2Δm + Δ(Δ−1) = m(Δ−1) + Δ(Δ−1).
- If Δ > m: Σ(L_i + U_i) ≤ m(m+1). So (m−2)Δ ≥ (n−2)Δ ≥ m(3Δ−1) − m(m+1), i.e. 2Δ(m+1) ≤ m(m+2) < (m+1)². Then Δ < (m+1)/2, which contradicts Δ > m.

Finally, with n ≤ m the inequality gives mΔ − 2Δ ≥ mΔ − m + Δ² − Δ, i.e. m ≥ Δ(Δ+1). ∎

**Corollary (new partial result).** For Δ ∈ {3, 4}, ⌊5Δ/2⌋ = 3Δ − 2. So Conjecture 1.10 holds for Δ = 3, 4 whenever (|B| − 2)Δ < |A|(Δ − 1) + Δ(Δ − 1). In particular it holds:
- for Δ = 3 unless 3|B| ≥ 2|A| + 12 (which forces |A| ≥ |B| ≥ 12);
- for Δ = 4 unless 4|B| ≥ 3|A| + 20 (which forces |A| ≥ |B| ≥ 20).

The lemma is sharp at Δ = 2. Exhaustive search over A, B ⊆ [0,12] finds instances with δ = 5 = 3Δ − 1 exactly at (m,n) = (8,7), (10,8), (12,9), …, where the inequality holds with equality. A random test (1866 instances with δ ≥ 3Δ − 1, Δ ∈ {1,2}) found no violation (`check_lemma.py`).

*Limitation.* The lemma uses only the path family P(i) and row counts. A pure 0/1-grid model (no additive structure) shows that path and row counting alone cannot rule out δ = 3Δ − 1 when n ≳ m(Δ−1)/Δ + 2Δ. Any full proof must use the additive structure of the bad cells (or the sums off the staircase).

## 2. Theorem 1.9 of the paper is incorrect for even Δ; corrected construction

Theorem 1.9 claims that for every Δ ≥ 1 and n ≥ 2Δ there are A, B with |A| = |B| = n and δ = ⌊5Δ/2⌋. The proof uses r = ⌊Δ/2⌋, A = {1..n−Δ} ∪ {n−Δ+r+1..n+r}, B = {1..n} and F = C ∪ D.

**For every even Δ (checked for Δ ≤ 30 and n from 2Δ to 2Δ+39) some row of that F has load Δ + 1.** For example, Δ = 4, n = 11, row b = 8 meets F in {9,10,19,20,21}. The reason: for even Δ, C has 2r = Δ elements, and a row containing all of C also meets D. The exact optimum for this A, B is δ = 5Δ/2 − 1. The construction is fine for odd Δ.

**The statement of Theorem 1.9 itself is false for Δ = 2, n ∈ {4, 5}.** By the Lemma, δ = 5 = 3Δ − 1 needs 2(n−2) ≥ n + 2, i.e. n ≥ 6. Exhaustive search agrees: in [0,12] every Δ = 2 instance with δ = 5 has n ≥ 6.

**Corrected construction (proved).** Let Δ ≥ 1, r = ⌊Δ/2⌋, n ≥ 2Δ + r + 2. Define
- B = [0, n−1];
- G = [Δ+1, Δ+r] and A = [0, n+r−1] \ G, so |A| = n;
- F = [0, Δ−1] ∪ G ∪ (G + n − 1) ∪ [2n+r−1−Δ, 2n+r−2].

Then A + B = [0, 2n+r−2] and the four parts of F are disjoint, so |F| = 2Δ + 2r. That gives δ = |F| − r = 2Δ + r = ⌊5Δ/2⌋. Write b' = n − 1 − b. The row load of b is

  max(0, Δ−b) + #{g ∈ G : g ≤ Δ+b, g ≥ b} + #{g ∈ G : g ≥ Δ+r+1−b', g ≤ r+b} + max(0, Δ−b').

A case check (b ≤ Δ; Δ < b < n−1−Δ; b ≥ n−1−Δ, using n ≥ 2Δ+r+2) gives the following loads:
- b ≤ r: load Δ;
- r < b ≤ Δ: load max(Δ − b + r, 2r);
- middle b: load ≤ 2r;
- b' ≤ r: load Δ;
- r < b' < Δ: load Δ − b' + r;
- b' ≥ Δ: load r.

All of these are ≤ Δ. This was also verified by computer for Δ ≤ 40 and 60 values of n each (`verify_constructions.py`). So the conjectured bound would still be tight for every Δ (for n ≥ 2Δ + ⌊Δ/2⌋ + 2; computations show n ≥ 2Δ + 2 already suffices for Δ ≤ 8 within this family).

## 3. Computations (no counterexample)

`exhaust.cpp` enumerates all A, B ⊆ [0, N−1] with min A = min B = 0 and 1 ≤ |B| ≤ |A|. It first discards pairs using two proved necessary conditions:
- |F| ≤ Δ + |A+B| − |A|;
- |F| ≤ 2Δ + |A+B| − |A + {b,b'}| for every pair b, b' ∈ B.

It then decides exactly, by DFS, whether some admissible F has |F| ≥ |A+B| − (m+n−1) + ⌊5Δ/2⌋ + 1.

The program is sanity-checked: with threshold lowered by one it finds the tight examples, e.g. A = {0,1,2,3,5,6}, B = [0,5] for Δ = 3, and A = [0,4] ∪ [7,11], B = [0,9] for Δ = 4.

Results (no counterexample in any case):
- Δ = 3: all A, B ⊆ [0,16] (N = 17; 351244 pairs survive the filters, all decided exactly; see `exh.log`);
- Δ = 4 and Δ = 5: all A, B ⊆ [0,15];
- Δ = 6: all A, B ⊆ [0,14].

This extends the brief's exhaustive range [0,10] for Δ = 3. For Δ ≥ 6 at these N the filters leave no survivors. A simulated-annealing script (`anneal.py`) was written but not run at scale (no compute slot).

## What remains open

The conjecture for every Δ ≥ 3 in general. For Δ = 3, 4 a counterexample must have 3|B| ≥ 2|A| + 12 (Δ = 3) or 4|B| ≥ 3|A| + 20 (Δ = 4), and |A + {b,b'}| ≤ |A| + |B| − 2 − ⌊Δ/2⌋ for all pairs b, b' ∈ B.

## Prior-art check

- cloud/prior.py returned no hits. GitHub issue search hit the API rate limit; Zenodo, the Palomar registry and Semantic Scholar are blocked and were NOT searched.
- Two web searches found nothing settling the conjecture. They surfaced 2612.06900 and 2602.10402 as extracts only (different problems).
- No Lean formalization was attempted. The partial results are not the conjecture, so there is no Statement to formalize.

## References

- M. Ouyang, On restricted sumsets with bounded degree relations, arXiv:2503.09121v3 (Mathematika, accepted).
- B. Bollobás, I. Leader, M. Tiba, Large sumsets from small subsets, Israel J. Math. 2025.
- V. F. Lev, Restricted set addition in groups II, Electron. J. Combin. 7 (2000).
