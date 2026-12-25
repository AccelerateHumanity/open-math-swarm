# Roberts's conjecture for binom(t,k) k-sets (arXiv:2306.04115, Conjecture 7)

**Verdict: already solved.** The conjecture is true, and a Lean proof was public before this work.

## Statement
Let t >= k >= 1 and let A be a family of binom(t,k) distinct k-sets. Let <A> be the family of unions of
nonempty subfamilies of A. Then |<A>| >= sum_{j=k}^{t} binom(t,j).

## Prior solution
Repository lefttosolve2/open-math-agents, problem mo-75585 (source given there: mathoverflow.net/questions/75585),
files statements/mo-75585.lean and proofs/mo-75585.lean, read at commit 462fdb135d29d7219ade7eccf5b89bbc948bb5a8
(25 December 2026). Credits in the files: statement by max-otc; first proof by bufoproover (PR 201393, landed by
deetilya); shorter version by alan-phobos-claude. The Lean statement is exactly the inequality above for finite
subsets of N, for all 1 <= k <= n, together with the equality case: equality holds iff A is the family of all
k-subsets of an n-set. The file contains no sorry, axiom or native_decide.

What was checked here: the statement was compared with Conjecture 7 and the proof file was read in full; its
argument is mathematically sound. It was NOT recompiled here. A review issue (347179) for it is open; its text could
not be opened. The MathOverflow page could not be opened either.

Its argument: choose for each A in the family a minimal set B(A), disjoint from A and meeting every other member.
Bollobas's inequality gives sum_A w(|B(A)|) <= 1, w(j) = 1/binom(k+j,k). For every J inside B(A) there is a union
U containing A with U cap B(A) = J. Applying Bollobas inside each U and double counting the pairs (A,U) gives
|<A>| >= sum_A sum_{J subset B(A)} w(|J|); two convexity (tangent line) estimates finish.

## An independent proof found here before the prior solution was opened
No novelty is claimed; it is another route, through Kruskal-Katona. It is written for a person, not in Lean.

Write F for the family, t = k+s, N_j = binom(k+j,j), T_j = sum_{i<=j} binom(k+j,i). The target is T_s.

1. **A complex.** The points are 1,...,n. For a set X of points let st(X) = {A in F : A cap X = empty}. Let D be the
   family of those X with st(X) nonempty that have the least weight sum_{x in X} 2^x among all Y with st(Y) = st(X).
   The union of st(X) determines st(X), so X -> union of st(X) is injective from D into <F>, and |<F>| >= |D|.
   D is closed under subsets: if X is in Z, Z in D, and st(Y) = st(X) with Y lighter than X, then (Z\X) u Y has the
   same st as Z and is lighter than Z, a contradiction.
2. **Facets.** For A in F the complement of A has st = {A}, as all members have size k. Let b(A) be the element
   of D with st = {A}. The b(A) are distinct, and no other member of D contains b(A). Also b(A) is disjoint from A
   and meets every other member of F. By Bollobas's inequality, sum_A w_A <= 1 with w_A = 1/N_{|b(A)|}.
3. **Levels.** Let g_i be the number of i-sets in D. Claim: g_i >= sum over A with |b(A)| >= i of
   w_A binom(k+|b(A)|, i). Induct downwards on i. If g_{i+1} = 0, only terms with |b(A)| = i occur and each is 1.
   Otherwise Kruskal-Katona, with the normalized shadow bound in the last incomplete step, bounds the shadow of level
   i+1 below by L(g_{i+1}), where L is the piecewise linear interpolation of binom(m,i+1) -> binom(m,i), integers
   m >= i. Its slopes i/(m-i+1) decrease, so L is concave, and every one of its lines is nonnegative at 0. As
   sum w_A <= 1, L(sum w_A binom(m_A,i+1)) >= sum w_A binom(m_A,i). The b(A) of size i lie outside the shadow and
   contribute w_A binom(k+i,i) = 1 each.
4. **Summing.** |D| >= sum_A w_A T_{|b(A)|}.
5. **Convexity.** (T_{j+1}-T_j)/(N_{j+1}-N_j) = 1 + T_j/binom(k+j,j+1), which is nondecreasing in j, since
   binom(k+j,j-l)/binom(k+j,j+1) = prod_{u=0}^{l} (j+1-u)/(k+u). So there is a line with T_j >= a N_j - b for all j
   and equality at j = s; b >= 0 because T_0 = N_0 = 1 and a >= 1. Hence
   |<F>| >= a |F| - b sum_A w_A >= a N_s - b = T_s.  QED

`check_proof.py` tests steps 1-3 and the conclusion on 4000 random families on at most 8 points; all passed.

## Not settled here
Conjecture 9 (all family sizes, max-lex order). `anneal.cpp` is a search for counterexamples to it and to
Conjecture 7; the run was stopped early, once the prior solution was found, and is not evidence either way.

## References
Randelovic, arXiv:2306.04115 (read); Jafari, arXiv:2609.11358 (first six pages read);
github.com/lefttosolve2/open-math-agents, mo-75585 (statement and proof read).
Not searchable from here: Zenodo, the Palomar registry, Semantic Scholar.
