# Conjecture 5.1 of arXiv:2611.12951 is true

**Source.** "On the average eccentricity of Eulerian and bipartite Eulerian digraphs", arXiv:2611.12951, Conjecture 5.1.

**Statement.** There is a constant c such that every bipartite Eulerian digraph D of order n and minimum degree δ ≥ 3 satisfies avec(D) ≤ 2n/(δ+1) + c.

Conventions of the paper: finite digraphs, no loops or multiple arcs, opposite arcs allowed; Eulerian = strong and deg⁺(v) = deg⁻(v) for all v; δ = min over v of min(deg⁺, deg⁻); ecc(v) = max_x d(v,x); avec = mean of ecc; bipartite = the underlying graph is bipartite.

**Verdict.** Proved, with c = 20 (not optimised). `solution.lean` contains a complete Lean 4 proof, accepted by the checker (id `own_arXiv_2611_12951_Conjecture_5_1_78e20007`; axioms propext, Classical.choice, Quot.sound only). The coefficient 2/(δ+1) is best possible by Proposition 5.1/5.2 of the paper.

Below, O(δ) means at most an absolute constant times δ+1. |·| is cardinality, and e(S,T) is the number of arcs from S to T. The Eulerian condition gives e(U,U^c) = e(U^c,U) for every U.

## 1. Tight cuts

A *tight cut* X→S→Y is a partition V = X ∪ S ∪ Y into nonempty sets such that

- there are no arcs between X and Y in either direction;
- if x in X has an arc to one vertex of S, it has an arc to all of S; if one vertex of S has an arc to y in Y, all of S do;
- every s in S has an in-neighbour and an out-neighbour in X, and likewise in Y.

A *cut* {X,Y} is a tight cut in either direction. "Tight" is preserved under reversing all arcs and swapping X and Y.

**Level lemma.** Let U ⊊ V, U = F ∪ G (disjoint), with no arcs inside F and F, G nonempty. Suppose every arc from U^c to U goes from a set P ⊆ U^c to F, and every arc from F to G ends in Q ⊆ G. Then |P|+|Q| ≥ δ, and equality implies that U^c→F→G is a tight cut.

*Proof.* δ|F| ≤ e(F,G) + e(F,U^c) = e(F,G) + e(U^c,U) − e(G,U^c) ≤ |F||Q| + |P||F| − e(G,U^c). By strong connectivity F is entered from P, so F ≠ ∅ also follows if only U ≠ ∅ is assumed. If equality holds, then e(G,U^c) = 0, all arcs P×F and F×Q are present, and |P|, |Q| ≥ 1 (strongness). Each s in F has |Q| < δ out-neighbours in G, hence one in U^c; it has |P| < δ in-neighbours in U^c, hence one in G. ∎

Applied to consecutive distance levels L_{r-1}, L_r, L_{r+1} this gives |L_{r-1}|+|L_{r+1}| ≥ δ, and ≥ δ+1 unless level r is a tight cut. Bipartiteness gives that a level contains no arcs.

**Counting.** Take consecutive levels of total size M. If no level is tight, their number ℓ satisfies (δ+1)ℓ ≤ 2M + O(δ). If the first tight level is followed by levels of total size at most a, use δ+1 before it and δ after it. Because δ ≥ 3 gives (δ+1)/δ ≤ 4/3,

  3(δ+1)ℓ ≤ 6M + 2 min(a,M) + O(δ).   (1)

The same holds if the levels *before* the last tight one have total size at most a.

## 2. The extremal cut

If there is no cut, (1) with a = 0 gives (δ+1) ecc(v) ≤ 2n + O(δ) for every v, and we are done.

Otherwise |X|+|Y| < n for each cut, so some side has size ≤ n/2. Choose a cut {A,B} with separator S such that |A| =: a ≤ n/2 is maximal among all sides of cuts having size ≤ n/2. Then for every cut {X',Y'}: if |X'| > a then |X'| > n/2, so |Y'| < n/2 and |Y'| ≤ a. Consequently, for Y in {A,B}:

  (*) if {X',Y'} is a cut with Y' ⊆ Y and Y^c ⊆ X', then |Y'| ≤ a.

(For Y = A trivial; for Y = B, X' ⊇ A ∪ S has more than a elements.)

Let {X,Y} = {A,B} in either order. Write h(w) for the distance from w to the set S.

**(In)** For w in X let p = #{x in X : h(x) ≥ h(w)}. Then 3(δ+1)h(w) ≤ 6(|X|−p) + 2(a−p)^+ + O(δ).

*Proof.* Use the in-levels {x in X : h(x) = r}, 2 ≤ r < h(w) (the level lemma in the reversed digraph). They have total size at most |X|−p. If level r is tight, {x in X : h(x) > r} is a side as in (*), so it has at most a elements, at least p of which have h ≥ h(w). Use (1). ∎

**(Cross)** For w not in Y and z in Y: 3(δ+1)d(w,z) ≤ 3(δ+1)h(w) + 6|Y| + 2a + O(δ).

*Proof.* Let Y_r be the vertices of Y at distance r from w, and h = h(w).
- *Direction X→S→Y.* The first vertex s of S reached has arcs to every vertex of Y that S has arcs to. So every arc entering Y ends at level ≤ h+1. For r ≥ h+2 the level lemma applies to U = Y_{≥r}, tight levels satisfy (*), and (1) finishes.
- *Direction Y→S→X.* Let P_Y be the set of vertices of Y with an arc into S (each is then joined to all of S), and let π = d(w,P_Y). All of S is reached by level π+1, so every arc entering Y ends at level ≤ π+2, and levels r ≥ π+3 are handled as before. For h+2 ≤ r < π put U = Y_{≥r}, G = Y_{>r}, W = Y_{<r}. No arc from W ∪ Y_r goes to S, so e(G,U^c) ≥ e(Y,S) = e(S,Y) (balance of Y). Also e(U^c,U) ≤ |Y_{r-1}||Y_r| + e(S,Y) − e(S,W), and e(S,W) ≥ 1 because the first vertex of S reached has an out-neighbour in Y at level ≤ h+1. Hence δ|Y_r| ≤ |Y_r|(|Y_{r-1}|+|Y_{r+1}|) − 1, so |Y_{r-1}|+|Y_{r+1}| ≥ δ+1. These levels are never tight. Both ranges use disjoint parts of Y. ∎

**(Stay)** For w, z in Y: 3(δ+1)d(w,z) ≤ 6|Y| + 2 min(2a,|Y|) + O(δ).

*Proof.* Let ρ = h(w). Levels below ρ lie entirely in Y. If such a level r ≤ ρ−2 is tight, the levels before it form a side inside Y whose opposite side contains Y^c, so by (*) they contain at most a vertices. Next, every arc entering Y ends at level ≤ ρ+1: in direction X→S→Y as above; in direction Y→S→X because the predecessor of the first vertex reached in S lies in Y and is joined to all of S, so S is reached entirely at level ρ. So levels r ≥ ρ+2 of Y are handled as in (Cross). Add the two estimates (1). ∎

## 3. Averaging

Put m = n − a = |B ∪ S| ≥ a and E(w) = 3(δ+1)ecc(w) − 6n. A farthest vertex in S has an in-neighbour in A, so up to O(δ) we may assume the farthest vertex z lies in A or B.

**w in A**, p(w) = #{x in A : h(x) ≥ h(w)}. If z is in B, (Cross) and (In) give E(w) ≤ 8(a−p) + 6|B| + 2a − 6n + O(δ) ≤ 4a − 8p + O(δ). If z is in A, (Stay) gives E(w) ≤ 8a − 6n ≤ −4a ≤ 4a − 8p, up to O(δ). Since the numbers p(w), sorted, are at least 1,2,…,a, the sum over A is at most 4a² − 4a(a+1) + O(δa) ≤ O(δa).

**w in A^c**, p(w) = #{x in A^c : h(x) ≥ h(w)}. Let g = min(−2a, 2m−6a); note g ≥ −4a. Let H = 4a − g. Then

  E(w) ≤ g + (H − 8p(w))^+ + O(δ).

Indeed:
- w in B, z in A: E ≤ 6(|B|−p) + 2(a−p)^+ + 8a − 6n ≤ 2a − 6p + 2(a−p)^+. This is 4a−8p if p ≤ a, and at most −4a ≤ g if p ≥ a.
- w in B, z in B: E ≤ 6|B| + 2 min(2a,|B|) − 6n ≤ min(−2a, 2m−6a) = g.
- w in S (h = 0): (Cross) gives E ≤ 6m + 2a − 6n = −4a ≤ g.

The sorted p(w) are at least 1,…,m, and Σ_{i≥1}(H−8i)^+ ≤ H²/16. So the sum over A^c is at most mg + H²/16 + O(δm). Finally mg + H²/16 ≤ 0:
- if a ≤ m ≤ 2a, then g = 2m−6a, H = 10a−2m, and mg + H²/16 = (9m−25a)(m−a)/4 ≤ 0;
- if m ≥ 2a, then g = −2a, H = 6a, and mg + H²/16 = −2am + 9a²/4 ≤ 0.

Hence Σ_w E(w) ≤ O(δn), that is, 3(δ+1) avec(D) ≤ 6n + O(δ), which is the conjecture. ∎

The condition δ ≥ 3 enters only through (δ+1)/δ ≤ 4/3. For δ = 2 the bound is false (Remark 5.2 of the paper).

## Verification

- `solution.lean`: definitions, statement and full proof, no `sorry`. It is the authoritative version of the constants.
- `check.py`: a small sanity test on random digraphs glued from two-way paths and cyclic chains of the paper's blocks. The largest value of avec − 2n/(δ+1) found was −4.83 (δ = 3). It is illustrative only; the proof does not use it.

## What remains uncertain

Nothing in the argument, which is machine-checked. The remaining risks are whether the formal statement matches the paper (the definitions are short and at the top of the file) and whether somebody published a proof earlier. See the prior-art note.

**Prior art.** Three web searches found no solution. The tracker lookup shows one entry (Left to Solve, open-math-agents PR 52956); this agent did not open that PR, and relies on an earlier note that a pull request there formalises only the paper's own bounds. GitHub issue search was mostly blocked by rate limits. Zenodo, the Palomar registry and Semantic Scholar could not be reached.

## Correction (December 25, 2026): not first

Written proof in the repository FlareZ123/sniper, 12 December 2026 (by AI agents, not in Lean): https://github.com/FlareZ123/sniper/blob/main/problems/eulerian-average-eccentricity/im-results/directional-separator-conjecture51-agent37.md

Our work was found independently and is checked in Lean, but it is not the first.

## References

- arXiv:2611.12951 (read in full, text version).
- P. Dankelmann, On average distance in tournaments and Eulerian digraphs, Discrete Appl. Math. 266 (2019), 38–47 (cited through the paper; not read).
