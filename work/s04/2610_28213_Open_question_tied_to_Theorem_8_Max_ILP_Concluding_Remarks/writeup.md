# Max-ILP is W[1]-hard parameterized by the number of variables

## Source
"Subjective Valuations Make It Hard to be Fair: The Complexity of Resource Allocation to Groups of Agents",
arXiv:2610.28213, Theorem 8 and Concluding Remarks. The authors call the question below the main open question of the paper.

## Exact statement (from the paper)
**Max-ILP.** Input: a multiset C of linear inequalities with integer coefficients over a set V of variables, and positive integers d and k given in unary.
Question: is there an assignment V -> {0,1,...,d} under which all but at most k of the inequalities in C hold?

**Open question.** Is Max-ILP fixed-parameter tractable parameterized by |V|? By Theorem 8 of the paper, EF1-Var parameterized by the number of item types is FPT if and only if Max-ILP parameterized by |V| is FPT.

## Verdict
The answer is **no, unless FPT = W[1]**. Max-ILP is W[1]-hard parameterized by |V|. Under ETH it has no algorithm running in time f(|V|) * N^{o(|V|)}, where N is the input size. The hardness survives even when the coefficients are bounded by d+1, each inequality has at most two variables, and the coefficients are written in unary. The problem is in XP: brute force over (d+1)^{|V|} assignments, with d in unary. So the classification is complete: W[1]-hard and in XP.

Through the (⇐) direction of the paper's Theorem 8, which is a reduction from Max-ILP to EF1-Var that keeps the parameter up to an additive constant, EF1-Var is W[1]-hard parameterized by the number of item types. That consequence uses the paper's proof, which I did not re-verify in full. The Max-ILP hardness itself is proved below and checked in Lean.

"No FPT algorithm" here is conditional on FPT ≠ W[1]. That is the standard way such questions are settled. The authors themselves speak of either "complexity-theoretic outcome" settling it.

## Reduction (Multicolored Clique -> Max-ILP)
**Multicolored Clique** (W[1]-hard in k; under ETH there is no f(k) n^{o(k)} algorithm). Input: a graph whose vertices are pairs (i,u) with i ∈ {0..k-1} (the colour) and u ∈ {0..n-1}. Question: can we choose one vertex f(i) per colour so that (i,f(i)) and (j,f(j)) are adjacent for all i < j?

We may assume n ≥ 2: pad with an isolated vertex otherwise.

**Construction.**
- There are k variables x_0..x_{k-1}, and d = n-1.
- Let S be the set of quadruples (i,j,u,v) with i<j and (i,u) adjacent to (j,v). Let m = |S|.
- For each q = (i,j,u,v) ∈ S, add the two inequalities
  - (L_q)  n·x_i + x_j ≤ n·u + v
  - (G_q)  n·x_i + x_j ≥ n·u + v
- Add one inequality 0 ≥ 1, which is always violated.
- Set the budget K = m + 1 - C(k,2).
- If K ≤ 0, then m < C(k,2) and there is no clique, because a clique uses C(k,2) distinct elements of S. In that case output a fixed NO-instance instead, for example two copies of 0 ≥ 1 with budget 1.

**Size.** The instance has 2m+1 ≤ 2k²n²+1 inequalities. The coefficients are at most n and the right-hand sides are below n², so even unary encoding is polynomial. d and K are polynomial. The parameter is |V| = k, exactly.

**Correctness.** Fix x ∈ {0..n-1}^k. For q ∈ S put t_q = n·x_i + x_j and s_q = n·u + v.
- Exactly one of three cases holds: t_q < s_q (only G_q is violated), t_q > s_q (only L_q is violated), or t_q = s_q (neither is violated).
- Since x_j, v < n, base-n encoding is injective, so t_q = s_q ⇔ (x_i = u and x_j = v).
- For a fixed pair i<j, at most one q ∈ S has (u,v) = (x_i,x_j). Such a q exists iff (i,x_i) is adjacent to (j,x_j).
- Hence the number of violated inequalities is 1 + m - G(x), where G(x) is the number of pairs i<j whose chosen vertices are adjacent.
- Since G(x) ≤ C(k,2), the inequality 1 + m - G(x) ≤ m + 1 - C(k,2) holds iff G(x) = C(k,2), that is, iff x is a multicolored clique.

So the instance is YES iff the graph has a multicolored clique. The reduction runs in polynomial time and keeps the parameter, so W[1]-hardness follows. The ETH bound follows because the new parameter equals k and the size is polynomial in n.

## Verification
- `verify.py` brute-forces 3000 random instances with k ≤ 4 and n ≤ 3, both YES and NO. It compares Multicolored Clique with the Max-ILP instance it produces. All agree (735 NO, 2265 YES).
- `solution.lean` was accepted by the checker (PASS, id own_arXiv_2610_28213_Open_question_tied_to_42ab9ff7; axioms propext, Classical.choice, Quot.sound only). It proves, for all k, all n ≥ 1 and every Boolean adjacency E, that the constructed Max-ILP instance is YES iff a multicolored clique exists.
  - The instance has k variables, domain {0..n-1} and budget m + 1 - C(k,2), with truncated subtraction in ℕ.
  - The Lean instance also contains trivially true constraints 0 ≥ 0, one pair for each quadruple outside S. They are never violated, so they change nothing.
  - What Lean does not cover: the notions FPT and W[1] are not in Mathlib, and neither are the size and running-time bounds or the W[1]-hardness of Multicolored Clique. These are stated in the docstring and argued above. So the formal statement is the correctness of the reduction, not the sentence "Max-ILP is not FPT".

## Uncertainty
- The consequence for EF1-Var depends on the correctness of the paper's Theorem 8 (⇐ direction).
- Prior art: GitHub search via prior.py hit rate limits. Zenodo, Palomar and Semantic Scholar were blocked. Web searches found no statement of this result. W[1]-hardness of Maximum Feasible Subsystem in the dimension over the reals (Giannopoulos, Knauer, Rote; IWPEC 2009) is related; I saw only its abstract, not the full text. The simple reduction above may be folklore, but it does not appear in the source paper.

## References
- arXiv:2610.28213 (source).
- Pietrzak 2003 and Fellows, Hermelin, Rosamond, Vialette 2009: W[1]-hardness of Multicolored Clique. Chen et al. 2006: ETH lower bound for k-Clique. See also Cygan et al., *Parameterized Algorithms*, Thm 13.7 and Cor. 14.23.
- Giannopoulos, Knauer, Rote, "The parameterized complexity of some geometric problems in unbounded dimension", IWPEC 2009, arXiv:0906.3469 (abstract only).
