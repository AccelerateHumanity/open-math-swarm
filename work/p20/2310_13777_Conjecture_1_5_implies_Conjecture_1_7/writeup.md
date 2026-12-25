# Accuracy in the Multiple Caching Game (arXiv:2310.13777, Conjecture 1.5)

**Source.** Á. Jánosik, C. Miklós, D. G. Simon, K. Zólomy, *Caching and Accumulation Games*, arXiv:2310.13777v2, Conjecture 1.5 (and 1.7).

**Verdict.** Conjecture 1.5 is true. Proof below; the statement for v_M is formalized in `solution.lean` and accepted by the checker (axioms: propext, Classical.choice, Quot.sound).

## Statement

The hider puts d treasures into n boxes (repetition allowed). The searcher makes queries of at most k boxes. If a queried box contains a treasure, the hider reveals and removes one treasure from a queried box of his choice; otherwise she loses. She wins if she finds all d. v_M(n,d,k) is the value.

**Theorem.** If n ≥ 1, d, k are integers and n ≥ d(k-1)+1, then v_M(n,d,k) = k^d / C(n+d-1,d).

*Convention.* Definition 1.3 of the paper calls (n,d,k) accurate if v_M = v_A = k^d/C(n+d-1,d), with v_A the value of Alpern's continuous game. By Theorem 2.7 and Remark 2.6 of the paper (results of Pálvölgyi and Csóka), v_M ≤ v_A ≤ k^d/C(n+d-1,d) for integer k, so the claim for v_M gives accuracy in full. The Lean file proves the v_M statement and does not formalize the continuous game.

The upper bound is Pálvölgyi's (Theorem 2.5): against a uniformly random multiset and a fixed reveal rule, a deterministic searcher wins for at most k^d multisets. The new part is the lower bound. Cases d = 0 or k = 0 are trivial; let d, k ≥ 1 and s = n - d(k-1) ≥ 1.

## Counting lemma

Let V be a set of N ≥ 1 vertices, I a finite set of blocks, β: I → V (block i is owned by β(i)), and r_i ≥ 0 with Σ r_i + s = N. Let C be the number of maps p: V → I ∪ {none} with |p^{-1}(i)| = r_i for all i that are acyclic (no directed cycle in v → β(p(v))). Then

  C · s! · Π r_i! = s · (N-1)!.

In particular C does not depend on β.

*Proof.* Induction on N. If s = 0 then C = 0, since an acyclic p has a vertex with p(v) = none. Let s ≥ 1. If N = 1, then s = 1, all r_i = 0 and C = 1. Let N ≥ 2. As Σ r_i = N - s < N, fewer than N vertices own a block with r_i ≥ 1, so some vertex z owns none. Such a z lies on no cycle and is never a parent, so deleting z is a bijection from the maps with p(z) = o onto the maps for V \ {z} in which the size of o (s if o = none, else r_o ≥ 1) is one smaller. (A block with r_i = 0 owned by z may be given to any other vertex.) By induction, multiplying by s! Π r_i!, the case p(z) = none contributes s(s-1)(N-2)!, and p(z) = i contributes r_i s (N-2)!. The sum is s(N-2)!(s - 1 + Σ r_i) = s(N-1)!. ∎

## The strategy

A *forest* is an acyclic parent map q: {n boxes} ∪ {markers 1..d} → {markers} ∪ {none} in which every marker has exactly k children. The lemma with V = boxes ∪ markers, each marker owning one block of size k, gives the number T of forests (the number of roots is n+d-dk = s):

  T · s! · (k!)^d = s · (n+d-1)!.  (1)

In particular T > 0. The searcher picks a forest uniformly at random and plays its markers in some order with children before parents. A box represents itself; a played marker represents the box in which its treasure was found. Playing a marker means querying the boxes represented by its k children.

## Every multiset wins with the same probability

Fix a hiding multiset m, |m| = d, with m_b treasures in box b, and name the treasures (b,1),...,(b,m_b). Let P be the number of acyclic p: boxes → treasures ∪ {none} with every fibre over a treasure of size k-1, where treasure (b,j) is owned by b. The number of unattached boxes is n - d(k-1) = s, so the lemma gives

  P · s! · ((k-1)!)^d = s · (n-1)!,  (2)

which does not depend on m.

**Construction.** From p and a bijection e: treasures → markers define a forest q. Above box b put the chain b → e(b,1) → ... → e(b,m_b), and let the top of this chain (b itself if m_b = 0) have parent e(p(b)), or none.

* Marker e(b,j) has 1 child in its own chain and k-1 tops of chains of boxes c with p(c) = (b,j), so k children. The map q is acyclic because p is.
* *(e,p) is determined by q*: e(b,1) = q(b), e(b,j+1) = q(e(b,j)); then p(c) is read off at the top of the chain of c.
* *q wins against m for every reveal rule.* By induction each played marker e(b,j) finds its treasure in b. When e(b,j) is played, its chain child represents b, and b still holds a treasure, since the number of markers played on b so far is j-1 < m_b. Any other child is the top of the chain of a box c; it represents c, and all m_c markers of c have been played, so c is empty. So b is the only queried box with a treasure, and the hider must reveal there.

Hence at least d!·P forests win against m, whatever the hider reveals. By (1) and (2) the winning probability is at least

  d! P / T = d! (n-1)! (k!)^d / ((n+d-1)! ((k-1)!)^d) = k^d d!(n-1)!/(n+d-1)! = k^d / C(n+d-1,d). ∎

## Consequences (by hand; not in the Lean file)

* **Characterization.** For n, d, k ≥ 1, (n,d,k) is accurate iff n ≥ d(k-1)+1. For the converse (essentially Remark 3.4): if v_M(n,d,k) = k^d/C(n+d-1,d), then for d ≥ 2 Theorems 2.3 and 2.5 give k^d/C(n+d-1,d) ≤ v_M(n,d-1,k) ≤ k^(d-1)/C(n+d-2,d-1), that is kd ≤ n+d-1. For d = 1 it says k/n ≤ 1.
* **Conjecture 1.7** (monotonicity of accuracy) for positive integers follows, since n ≥ d(k-1)+1 is preserved when n grows and d, k ≥ 1 decrease.
* **Csóka's conjecture** (1.4: v_A(n,d,k) = k^d/C(n+d-1,d) for n ≥ dk) follows for integer k, using v_M ≤ v_A and the upper bound for v_A quoted from the literature. Non-integer k is not covered.

## Verification

* `solution.lean`: maximin and minimax over mixed strategies (`PMF`) both equal k^d/C(n+d-1,d). Both players' pure strategies are fully adaptive.
* `check.py`: brute force for (n,d,k) = (1,1,1), (2,2,1), (3,1,2), (3,2,2), (4,2,2), (5,2,2), (5,2,3), (6,2,3), (4,3,2), (5,3,2), (3,3,1), (5,4,2). It enumerates all forests, checks (1) and (2), and plays each forest against each hiding type and every reveal choice. The number of winning forests is exactly d!·P each time.

## What remains uncertain

Prior art. Two rounds of tracker and GitHub lookups (some GitHub queries were rate-limited) and three web searches found no earlier proof. Zenodo, the Palomar registry and the citation lists were searched later (see the note at the end). The inequalities for v_A are quoted from the paper and were not re-proved.

## Added after a final review (December 25, 2026)

**What was known before.** The formula and the upper bound are due to E. Csóka (arXiv:1505.06984) and D. Pálvölgyi (arXiv:1702.00635).
Pálvölgyi proved the conjecture when n is large compared with d and k. Jánosik, Miklós, Simon and Zólomy proved it for d = 2 and d = 3
(Theorems 3.5 and 3.6) and checked a few further cases, and their Observation 3.1 already points to strategies of the kind used here. What is new
here is the searcher's strategy for d ≥ 4 and every n from d(k-1)+1 on.

**What Lean checks.** Only the value of the discrete game. The continuous half of Conjecture 1.5 uses two published inequalities, and the
consequences for Conjecture 1.7 and for Csóka's conjecture (integer k only) are derived by hand.

**Search for earlier proofs.** Zenodo, DataCite, the Palomar registry and the citation lists have now been searched too, with nothing found. The
paper's published title is "Caching and Accumulation Games" (Int. Game Theory Review 27(3), 2025). No outside expert has reviewed this proof.

## Credit (December 25, 2026): the counting lemma is classical

The counting lemma used in the proof is the classical count of planted forests by degree sequence: R. P. Stanley, 'Enumerative Combinatorics', Volume 2, Theorem 5.3.4; see also https://arxiv.org/abs/1409.2562 . We do not claim it as new. What we found no earlier source for is its use to settle the conjecture.

## References

* Á. Jánosik, C. Miklós, D. G. Simon, K. Zólomy, *Caching and Accumulation Games*, arXiv:2310.13777; Int. Game Theory Rev. 27(3), 2025.
* D. Pálvölgyi, *All or Nothing Caching Games with Bounded Queries*, arXiv:1702.00635 (cited through the paper above and search extracts).
* E. Csóka, *Limit theory of discrete mathematics problems*, arXiv:1505.06984 (cited in the same way).
