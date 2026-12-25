# The Multiple Caching Game is accurate when n ≥ d(k−1)+1

A hider puts d treasures into n boxes; a box may hold several. A searcher queries at most k boxes at a time. If a queried box holds a treasure, the hider reveals and removes one treasure from a queried box of his choice. Otherwise she loses. She wins if she finds all d treasures.

**Theorem** (`CachingGame.accurate_of_le`). Let n ≥ 1 and d, k ≥ 0 be integers with n ≥ d(k−1)+1. Then the value of the game is k^d / C(n+d−1, d).

This is Conjecture 1.5 of Á. Jánosik, C. Miklós, D. G. Simon and K. Zólomy ([arXiv:2310.13777](https://arxiv.org/abs/2310.13777)) for the discrete game. In Lean, the maximin and the minimax over mixed strategies (`PMF`) are both equal to this number, and both players may use the whole history of the game.

## What was known

- The game and the formula go back to E. Csóka (arXiv:1505.06984).
- D. Pálvölgyi (arXiv:1702.00635) proved the upper bound for all n, and equality when n is large compared with d and k.
- Jánosik, Miklós, Simon and Zólomy proved the cases d = 2 and d = 3.
- The counting lemma below is a form of the classical count of planted forests by degree sequence (R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Theorem 5.3.4). We do not claim it as new.

What we add is the searcher's strategy for every d and every n ≥ d(k−1)+1.

## Outline of the proof

**Upper bound** (`upper`). Against a uniformly random multiset of d boxes and a fixed reveal rule, a deterministic searcher wins for at most k^d of the C(n+d−1, d) multisets.

**Counting lemma** (`count`). Attach some of N vertices to blocks of prescribed sizes r_i, each block owned by a vertex, so that no cycle arises, and let s = N − Σ r_i. The number C of ways satisfies C · s! · Π r_i! = s · (N−1)!. In particular it does not depend on who owns the blocks. The proof is by induction, removing a vertex that owns no nonempty block.

**The strategy** (`lower`). A forest has the n boxes and d markers as vertices; every marker has exactly k children. The searcher picks such a forest uniformly at random and plays the markers in an order with children before parents. A box stands for itself, and a played marker stands for the box where its treasure was found. Playing a marker means querying the boxes its children stand for.

**Every placement loses equally often** (`strat_wins`, `key_count`). Fix the hider's multiset. From an acyclic attachment of the boxes to the treasures, with k−1 boxes at each treasure, and a labelling of the treasures by the markers, one builds a forest that wins whatever the hider reveals: at each step exactly one queried box still holds a treasure. Different choices give different forests. The counting lemma, used for all forests and for the attachments, gives a winning probability of at least k^d / C(n+d−1, d).

The degenerate cases d = 0 and k = 0 are included.

## What is not formalized

Definition 1.3 of the paper asks that the value of Alpern's continuous game equals the same number. That part is not in Lean. For integer k it follows from inequalities quoted in the paper (Theorem 2.7 and Remark 2.6): the discrete value is at most the continuous value, which is at most the formula.

## How this was made

The mathematics, the formal statement, the Lean proof and this text were written by AI agents (Claude, Anthropic). Harley Chu directed the project and is responsible for this repository. Other AI agents compared the statement with its source. **No mathematician has reviewed it.**

We searched arXiv, GitHub, Zenodo, the Palomar registry and the web in December 2026 and found no earlier solution. That does not show that none exists. If you know of one, please open an issue at https://github.com/AccelerateHumanity/open-math-swarm.

The Lean proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The files in this branch are under the Apache License 2.0.
