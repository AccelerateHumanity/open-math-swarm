# Referee report: arXiv:2611.02760, Conjecture 3

**Verdict: not refuted.** I found no flaw in the paper proof. Every step was re-derived by hand; the Lean file was only read, not compiled.

**Statement.** Matches Conjecture 3 of the paper (weakly connected, order >= 3, infinitely many; subgraphs not necessarily induced).

**Steps re-derived**
* Lemma 1 (H1), (H2), including stars with only in-leaves or only out-leaves: after x_j = 0 exactly one term x_a x_b^(f-1) survives, divisible by both compared variables.
* Host: oriented because it maps to H; |omega(p)| = p; omega(p), omega(P+1-p) complementary; the sets J_T are pairwise different (r+r' <= 6h < m); all pairs of sets outside the four listed kinds are complete or empty.
* Lemma 2: the only restricted choices are neighbours of a in X_K (at least about half remain).
* Lemmas 3-5: tau and the level permutations are symmetries as claimed; S gains cP^2 N^(f-2) against CP N^(f-2).
* Lemma 6: the difference is n_1 - n_2 with the stated sign; n_2 needs four distinct vertices, so it is smaller by a factor N.
* Lemma 7: class (iii) has O(P^2 Q) = O(P^4) arcs, so relative loss O(1/P); in class (iv) the count depends only on whether s ~ u, and s has the same number of levels for all s.
* Lemmas 8, 9 and the choice of x: x depends only on F, so all constants are fixed before P grows.

**Own computations** (`referee/`)
* `full_host_stars.py`: the full host (19 components, b = P^4, Q = P^2), exact integer counts from the block structure, with an overflow guard. No violation inside any set for the three 3-vertex stars (P = 4, 6, 8, up to 35 million vertices) or for the stars (1 in, 2 out) and (0 in, 3 out) with x = 1 (P = 4..12).
* The same script: max |t/(L_T N^(f-1)) - 1| times P stays bounded, which supports Lemma 8. All 228 polynomials L_T take different values at a random point x <= 10^6 for nine star patterns, which supports Lemma 9 for these patterns.
* No complete irregular host was produced: at these P repeated values remain between different sets. The proof needs larger P, so this is expected.
* `dense.py`: one component, directed path P4 and the 3-leaf out-star, own adjacency code. P4: no violation. Out-star: 6 failures at P=4, b=40 and 9 at b=100, as in the write-up; also 12 at P=6, b=60, Q=8 (not mentioned there); none at P=8.

**Remarks (not flaws)**
* The write-up is asymptotic and gives no explicit P.
* The formal file has one `sorry`, which contains the whole construction, so nothing essential is formally verified.

**Prior art.** cloud/prior.py: only Javiops/open-lemma PR 8, which treats nine small patterns and calls the general case open. Four web searches (extracts only) found no proof of the general statement. arXiv:2612.05704 lists only directed cycles and tournaments as known. Not searched: Zenodo, Palomar registry, Semantic Scholar (blocked).
