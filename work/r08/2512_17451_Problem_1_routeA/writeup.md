# Half-line versus full-line critical point for the inverse-square Dyson model

**Source.** N. Berger, A. Johansson, A. Öberg, *Equality of the critical inverse temperatures for the one- and two-sided Dyson models*, arXiv:2512.17451v2, Problem 1 (alpha = 2).

**Verdict: partial. Problem 1 is NOT settled here**, in either direction. Proved below:

* **Proposition 1.** For every 1 < alpha <= 2 and every cluster weight q >= 1, beta_c^N <= 2^alpha beta_c^Z. For alpha = 2 this gives beta_c^Z <= beta_c^N <= 4 beta_c^Z. The constant in the literature is 8 (Johansson-Öberg-Pollicott, arXiv:1611.04547, Theorem 1, q = 2). The proof is very short, and we do not claim that nobody has noticed it; we found no reference.
* **Proposition 2.** For alpha = 2 and q = 1 (Bernoulli), above beta_c^Z free blocks of length K contain, with probability tending to 1, a cluster of size at least K/(log K)^(1+eps). This is a form of the paper's Lemma 2 at alpha = 2 (q = 1 only). It is not enough for the paper's renormalization.

## Setting

For a finite interval V, nu_beta^V(G) is proportional to q^{omega(G)} prod_{ij in G} (exp(beta |i-j|^{-alpha}) - 1), with omega(G) the number of connected components. nu_beta^N and nu_beta^Z are the weak limits along finite intervals, and beta_c^V = sup{beta >= 0 : nu_beta^V(Perc) = 0}. Problem 1 asks whether beta_c^N = beta_c^Z for q = 2, alpha = 2. The inequality beta_c^N >= beta_c^Z is known.

## Proposition 1

Define f : Z -> N by f(x) = 2x for x >= 0 and f(x) = -2x - 1 for x < 0.

(a) f is a bijection, and it maps [-n, n) onto [0, 2n) for every n.

(b) |f(x) - f(y)| <= 2|x - y|. If x, y have the same sign (0 counted as positive), equality holds. If x >= 0 and y = -k with k >= 1, then f(x) - f(y) = 2x - 2k + 1, whose absolute value is at most 2x + 2k - 1 < 2(x + k) = 2|x - y|.

By (b), for all x != y,

    2^alpha beta |f(x) - f(y)|^{-alpha} >= beta |x - y|^{-alpha}.

Relabel the vertices of [0, 2n) by f^{-1}. Then nu^{[0,2n)} at parameter 2^alpha beta becomes a free random-cluster measure on [-n, n) in which every edge weight is at least the corresponding weight of nu_beta^{[-n,n)}. For q >= 1 the free random-cluster measure on a finite graph is stochastically increasing in every edge weight, so the relabelled measure dominates nu_beta^{[-n,n)}. Let n -> infinity. Domination passes to the weak limits, first for increasing cylinder functions and then, by Strassen's theorem, as a monotone coupling. Perc is increasing and invariant under relabelling by a bijection, so

    nu^Z_beta(Perc) <= nu^N_{2^alpha beta}(Perc).

If beta > beta_c^Z the left side is positive, so 2^alpha beta >= beta_c^N. Let beta decrease to beta_c^Z. QED

*Why 8 becomes 4.* The earlier proof folds by x -> |x| and passes through Bernoulli percolation, which costs an extra factor q = 2. Relabelling by a bijection avoids that factor.

*Limit of the method.* An injection g : Z -> N with |g(x) - g(y)| <= c|x - y| maps [-n, n] into [0, g(0) + cn]. Hence 2n + 1 <= g(0) + cn + 1 for all n, so c >= 2. No other injection improves the constant through this pointwise comparison.

`check_fold.py` checks (a) and (b) for n = 400. It also checks the resulting inequality of connection probabilities by exact enumeration on 4 vertices for alpha in {1.2, 1.5, 2}, beta in {0.1, 0.5, 1, 2}, q in {1, 2, 3}. These are sanity checks and not part of the proof.

## Proposition 2 (alpha = 2, q = 1)

Let beta > beta_c^Z, let theta > 0 be the density of the infinite cluster on Z, and let eps > 0. Let L = [0, K). Then with probability tending to 1 as K -> infinity, the graph induced on L has a cluster with at least (theta/2) K/(log K)^(1+eps) vertices.

*Proof.* For q = 1 the graph induced on L by the model on Z has exactly the free law on L. Let C be the set of vertices in infinite clusters and X the number of open edges with exactly one endpoint in L. If x is in C and in L, a path from x to infinity leaves L for the first time through an open edge with an endpoint u in L, and x and u are connected inside L. So the points of C in L lie in at most X clusters of the induced graph, and one of these has at least |C ∩ L|/X vertices. By ergodicity |C ∩ L| >= theta K/2 with probability tending to 1. Moreover

    E X <= 2 beta sum_{y=0}^{K-1} sum_{m>=1} (y+m)^{-2}
        <= 2 beta sum_{y=0}^{K-1} ( (y+1)^{-2} + (y+1)^{-1} )
        <= 2 beta (3 + log K),

so P(X > (log K)^(1+eps)) -> 0 by Markov's inequality. QED

For q > 1 the graph induced on L by the model on Z has a random boundary condition and not the free law, so this proof does not give the FK-Ising case.

*Why it is not enough.* Two such clusters in neighbouring blocks are joined by an independent sprinkling of strength delta with probability of order delta/(log K)^(2+2 eps), which tends to 0. For alpha < 2 the corresponding quantity grows like a power of K.

## What was tried on the full problem, without success

These are remarks, not results.

1. *Starting the Duminil-Copin-Garban-Tassion renormalization (arXiv:2011.04642, Lemma 2).* Above beta_c^Z one has beta theta^2 > 1, which is the condition on the density in that lemma. The lemma also needs one scale K at which a *free* block fails to have a dominating cluster of density near theta with probability below a small constant. On Z, uniqueness of the infinite cluster gives this only if connections may use a buffer around the block whose size, relative to K, is not controlled. With the buffer, bad blocks are dependent over an uncontrolled range, and the lemma does not apply.
2. *Removing the buffer by sprinkling.* Merging the macroscopic pieces by a sprinkling of strength delta gives factors with exponent proportional to delta, while the number of positions or pieces enters with a fixed exponent. The estimates came out scale invariant, and we could not close them.
3. *Counterexample.* A disproof would have to be a statement about infinite volume; no finite object can refute the equality. The usual heuristic (cost of one interface at distance L from the end about beta theta^2 log L, against log L for its position) gives the same threshold on N and on Z, so it suggests that the equality is true. No numerical estimate of the two critical points was made.

## Prior art

Read: arXiv:2512.17451v2, 2011.04642v2, and the statement and proof of Theorem 1 in 1611.04547v2. Searched for relevant passages only: 2304.04202v5, 2404.07326v1. Web searches found no solution of Problem 1 and no constant below 8. The GitHub searches were mostly rate limited, and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so these were not checked.

No Lean formalization was made.
