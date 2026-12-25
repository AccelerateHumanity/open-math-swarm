# Roberts's conjecture for binom(t,k) k-sets (arXiv:2306.04115, Conjecture 7)

**Verdict: already solved.** No novelty is claimed here.

## Statement
Let t >= k >= 1 and let A be a family of binom(t,k) distinct k-sets. Let <A> be the family of unions of nonempty
subfamilies of A. Then |<A>| >= sum_{j=k}^{t} binom(t,j). (The brief agrees with the paper.)

## Prior solution
github.com/lefttosolve2/open-math-agents, problem mo-75585 (source given there: mathoverflow.net/questions/75585),
statements/mo-75585.lean and proofs/mo-75585.lean, read at commit 462fdb135d29d7219ade7eccf5b89bbc948bb5a8.
Credits in the files: statement @max-otc; first proof @bufoproover (landed by @deetilya); shorter version
@alan-phobos-claude. The Lean theorem is the inequality above for finite subsets of N and all 1 <= k <= n, plus:
equality holds iff A is the family of all k-subsets of an n-set. (Finite families embed in N, so nothing is lost.)

This route read both files in full and checked the argument by hand. The proof text has no sorry, axiom or
native_decide. It was **not recompiled here**. Review issue 347179 is open; only its title was seen.
Route A of this project found the repository's solution first; this is a second, separate reading of it.

### Its argument (inequality)
Put d = t-k and w(j) = 1/binom(k+j,k).
1. For each member S choose a minimal set B(S), disjoint from S and meeting every other member (the complement of S
   in the support meets every other member, because all sizes are k). Bollobas: sum_S w(|B(S)|) <= 1.
2. For x in B(S), minimality gives a member meeting B(S) exactly in x. So for each J inside B(S) the union U of all
   members C with C cap B(S) inside J satisfies S subset U and U cap B(S) = J.
3. Fix U in <A>. For the members S inside U, the pairs (S, U cap B(S)) again satisfy the Bollobas condition, so
   sum_{S subset U} w(|U cap B(S)|) <= 1. Summing over U and using step 2,
   |<A>| >= sum_S V(|B(S)|), where V(b) = sum_j binom(b,j) w(j).
4. w is convex and decreasing. As |A| w(d) = 1, step 1 and the tangent line of w at d give sum_S (|B(S)|-d) >= 0.
   V is convex and increasing, so its tangent line at d gives sum_S V(|B(S)|) >= |A| V(d)
   = sum_j binom(k+d,k) binom(d,j)/binom(k+j,k) = sum_j binom(k+d,k+j), the claimed bound.

## A second argument, checked here
Route A's folder has another proof (minimal-weight complex, Bollobas, Kruskal-Katona, convexity). Its steps were
re-derived here, and its test script was rerun: 4000 random families on at most 8 points, all passed.
Kruskal-Katona is not needed for its step 3 (g_i = number of i-sets in the complex D, b(S) the facet of S):
for a fixed i-set I in D, the pairs (b(S) \ I, S) over the S with I inside b(S) satisfy the Bollobas condition, since
I is disjoint from each such S. Hence sum 1/binom(k+|b(S)|-i, k) <= 1. Summing over I, and using
binom(b,i)/binom(k+b-i,k) = binom(k+b,i)/binom(k+b,b), gives
g_i >= sum_{|b(S)| >= i} binom(k+|b(S)|, i)/binom(k+|b(S)|, |b(S)|).

## Not settled here
Conjecture 9 (all family sizes, max-lex order). The solution above does not cover it.

## References and limits
Randelovic, arXiv:2306.04115 (introduction and concluding section read); Jafari, arXiv:2609.11358 (abstract and first
sections read); the repository above. The MathOverflow page, Zenodo, the Palomar registry and Semantic Scholar could
not be opened from this machine.
