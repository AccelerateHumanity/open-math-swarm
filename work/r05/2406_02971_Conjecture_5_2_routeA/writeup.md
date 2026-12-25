# Conjecture 5.2 of "Maximal number of subword occurrences in a word" is true: L_2 > log_2(3/2)

**Source.** W. Fang, *Maximal number of subword occurrences in a word*, arXiv:2406.02971v3, Conjecture 5.2.

**Statement.** For binary words w, u let occ(w,u) be the number of position sets of w at which u is read,
maxocc(w) = max_u occ(w,u), minS(n) = min_{|w|=n} log_2 maxocc(w), and L_2 = lim minS(n)/n (the limit exists,
Theorem 3.8 of the paper). Then L_2 > log_2(3/2).

**Verdict.** Proved. `solution.lean` contains a complete formal proof (existence of the limit included), accepted by
our checker as `own_arXiv_2406_02971_Conjecture_5_2_2ec2d6f6`, with only the standard axioms propext,
Classical.choice and Quot.sound. This was assigned as the counterexample route; the attempt led directly to a proof,
and no counterexample search was run.

## Proof

Letters are signs +1, -1. Put w_x = 0 beyond the end of w; positions start at 0. Write Phi(w) = ln maxocc(w).
Let U be the random subword of w that keeps each letter independently with probability 1/3, and E its expectation.
Let beta_x(i) = P(Bin(x,1/3) = i).

**Step 1 (test functions).** Let h be a real function on words and C a number with
sum_{|u|=l} e^{h(u)} <= 2^l e^C for all l <= n = |w|. Then

  Phi(w) >= n ln(3/2) - ln(n+1) + E h(U) - C.

Proof. sum_u occ(w,u) 2^{-|u|} e^{h(u)} = (3/2)^n E e^{h(U)} >= (3/2)^n e^{E h(U)} by Jensen, since a position set P has
probability (2/3)^n 2^{-|P|}. The left side is at most maxocc(w) * sum_{l<=n} 2^{-l} sum_{|u|=l} e^{h(u)}
<= maxocc(w) (n+1) e^C.

**Step 2 (two formulas).** Let u_i be the i-th letter of U, with u_i = 0 if i >= |U|. By induction on w:

- E u_i = (1/3) sum_x beta_x(i) w_x.
- For T_r(u) = sum_j u_j u_{j+r+1} and c_t = sum_y w_y w_{y+t}: E T_r(U) = (1/9) sum_{x>=0} beta_x(r) c_{x+1}.

**Step 3 (pair test).** Take h = eps T_r. Summing over the letters one at a time and using cosh y <= e^{y^2/2},
sum_{|u|=l} e^{h(u)} <= 2^l e^{l eps^2/2}. So Phi(w) >= n ln(3/2) - ln(n+1) + eps E T_r - n eps^2/2 for every eps.
If |E T_r| >= delta n/9, then eps = ±delta/9 gives a gain of delta^2 n/162.

**Step 4 (mean test).** Let |v| = K, b_i = E u_i for v, and h(u) = sum_{i<K} b_i u_i. The same estimate gives
C = (1/2) sum b_i^2, while E h = sum b_i^2. So

  Phi(v) >= K ln(3/2) - ln(K+1) + B(v)/2, where B(v) = sum_{i<K} b_i^2.

**Step 5 (choice of K).** Let g_K = sum_{x<K} sum_{i<K} beta_x(i)^2. The variance of Bin(x,1/3) is 2x/9. For x <= M^2,
Chebyshev puts mass at least 7/9 on at most 2M+2 integers, so by Cauchy-Schwarz
sum_i beta_x(i)^2 >= (7/9)^2/(2M+2) >= 1/(4(M+1)). Hence g_K grows at least like a constant times sqrt(K), and
K = 4096^2 satisfies g_K >= 18 (ln(K+1) + 1). Fix this K.

**Step 6 (inversion).** Claim: for every eta > 0 there is delta > 0 such that every real sequence (C_x), |C_x| <= 1, with
|C_x| >= eta for some x < K has |sum_x beta_x(r) C_x| >= delta for some r.

Proof. Suppose first that all the sums vanish. Put f(t) = sum_x C_x t^x for |t| < 1. Since
sum_r beta_x(r) z^r = ((2+z)/3)^x, we get f((2+z)/3) = sum_r z^r sum_x beta_x(r) C_x = 0 for 0 < z < 1; the exchange
is justified because the absolute values sum to at most sum_x ((2+z)/3)^x. So the analytic function f vanishes on
(2/3,1), hence identically, and all C_x = 0. Now [-1,1]^N is compact, each map C -> sum_x beta_x(r) C_x is continuous
on it (sum_x beta_x(r) converges), and the set where |C_x| >= eta for some x < K is closed. The open sets
{exists r: |sum_x beta_x(r) C_x| > 1/(m+1)} increase with m and cover this compact set, so one of them contains it.

**Step 7 (dichotomy).** Take eta = 1/K^3 and the corresponding delta; let |w| = n.

*(a) |c_{x+1}| >= eta n for some x < K.* Apply Step 6 to C_x = c_{x+1}/n. By Step 2, |E T_r| >= delta n/9 for some r,
and Step 3 gives Phi(w) >= n (ln(3/2) + delta^2/162) - ln(n+1).

*(b) |c_t| <= eta n for 1 <= t <= K, and n >= K.* Let N = n-K+1 and let v_j be the window of length K starting at j, 0 <= j < N.
maxocc is supermultiplicative, so Phi(w[0,j+K)) - Phi(w[0,j)) >= Phi(v_j). Summing over j telescopes to
K Phi(w) >= sum_j Phi(v_j). Next,

  sum_j B(v_j) = (1/9) sum_{i,x,y<K} beta_x(i) beta_y(i) sum_{j<N} w_{j+x} w_{j+y}.

The inner sum is N for x = y. For x != y it differs from c_{|x-y|} by at most K terms, so it is at most eta n + K in
absolute value. Hence sum_j B(v_j) >= (N g_K - K^3 (eta n + K))/9. With Steps 4 and 5,

  K Phi(w) >= N (K ln(3/2) + 1) - (n + K^4)/18,

so Phi(w) >= n (ln(3/2) + 1/(2K)) - A with A depending only on K.

For n < K the bound is trivial after enlarging A. In all cases, with gamma = min(delta^2/162, 1/(2K)) > 0,

  Phi(w) >= n (ln(3/2) + gamma) - ln(n+1) - A for every binary word w of length n >= 1.

Divide by n ln 2 and let n tend to infinity: L_2 >= (ln(3/2) + gamma)/ln 2 > log_2(3/2). QED

## Remarks and limits

- The gain gamma is positive but not explicit, because delta comes from compactness. No numerical improvement of the
  constant 3/2 is claimed.
- Only the binary case is treated.
- The definition `occ` in the Lean file was evaluated on the paper's example (w = 011001, u = 01) and gives 5, as there.

## Prior art

Read: the definitions, Section 3 and Conjecture 5.2 of arXiv:2406.02971v3; arXiv:2509.22619v1 was only searched for
the constant 3/2. Several web searches found no proof or disproof. A preprint of 20 Dec 2026 on the shortest most
frequent binary subsequence was seen only as an extract; it concerns Conjecture 5.7 (lengths), not 5.2.
Not searched: Zenodo, the Palomar registry, Semantic Scholar (blocked here); some GitHub queries hit the rate limit.

## References

- W. Fang, *Maximal number of subword occurrences in a word*, arXiv:2406.02971.
- B. Bukh, A. Saatashvili, *Most frequent subsequences in a word*, arXiv:2509.22619.
