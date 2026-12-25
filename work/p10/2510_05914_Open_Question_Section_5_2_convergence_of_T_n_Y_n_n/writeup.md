# Convergence of Y_n / n in Papanicolaou's forest fire model

**Source.** V. G. Papanicolaou, *A Probabilistic Model for Forest Fires*, arXiv:2510.05914v3, Open Question in Section 5.2
("Does T_n converge, at least in distribution?"), posed in the introduction for the case alpha + beta > 1.

**Verdict.** Yes. T_n = Y_n/n converges in L^2, hence in probability, hence in distribution, for all
0 < alpha, beta <= gamma <= 1 with alpha + beta > 1. The limit is c on the event that the fire never dies out and 0 on extinction,
for a constant c = c(alpha, beta, gamma) >= 0. `solution.lean` proves the convergence in distribution (`Statement`), and the
convergence in probability to this limit (`strong`).

**Not claimed.** Almost sure convergence for gamma < 1; a formula for c when gamma < 1; for which parameters c > 0.

## Statement

X(0,0) = 1, X(j,-1) = X(-1,k) = 0, X^n_j = X(j, n-j). Given levels 0..n, the variables X^{n+1}_j (0 <= j <= n+1) are independent
and equal to 1 with probability 0, alpha, beta, gamma according as (X^n_{j-1}, X^n_j) = (0,0), (1,0), (0,1), (1,1).
Y_n = sum_j X^n_j, T_n = Y_n/n.

**Theorem.** Let max(alpha, beta) <= gamma <= min(1, alpha + beta). There are constants a, b in [0,1] and rho in [0,1] such that, with
c = rho * max(a - b, 0) and S = {Y_n > 0 for all n}, E (T_n - c 1_S)^2 -> 0.

If alpha + beta > 1, the condition gamma <= alpha + beta holds automatically because gamma <= 1.

## Proof

**0. Graphical model.** Give each (n, x), n >= 0, x in Z, an independent pair of marks (l, r) in {0,1}^2 with probabilities
(1,1): alpha+beta-gamma, (1,0): gamma-beta, (0,1): gamma-alpha, (0,0): 1-gamma. These are nonnegative and sum to 1.
For S in Z put xi^S_0 = S, and let x be in xi^S_{n+1} iff (l(n,x) = 1 and x-1 in xi^S_n) or (r(n,x) = 1 and x in xi^S_n).
A site is occupied with probability 0, alpha, beta, gamma in the four cases, so A_n := xi^{0}_n is a Markov chain with the law of the
levels of the forest fire. It suffices to treat Y_n = |A_n|. The map S -> xi^S_n is monotone, and marks used from level m on are
independent of levels <= m. Write xi_n, xi^-_n, xi^+_n for the processes started from Z, (-inf,0], [0,inf).
Then xi^-_n lies in (-inf, n] and xi^+_n in [0, inf), so A_n lies in [0, n].

**1. Planarity.** For u, v in A_n:
(i) x in xi_n, u <= x <= v implies x in A_n; (ii) x in xi^-_n, x >= u implies x in A_n; (iii) x in xi^+_n, x <= u implies x in A_n.
*Proof.* Induction on n; n = 0 is clear. (i): let p, q, q' be parents at level n of x, u, v (each parent of a site y is y or y-1). We may
assume u < x < v. Then q <= u <= x-1 <= p and p <= x <= v-1 <= q', so p is in A_n by induction and x in A_{n+1}.
(ii) and (iii) are the same with one of the two inequalities.

Let R_n be the largest element of xi^-_n in [0,n], or 0 if there is none, and W_n = n - L_n, where L_n is the smallest element of
xi^+_n in [0,n], or n if there is none. If A_n is nonempty, then R_n = max A_n and L_n = min A_n by (ii), (iii), and by (i)
A_n = xi_n intersected with [L_n, R_n].

**2. The edge: R_n/n -> a in L^2.** Restart at level m from the half-line (-inf, R_m], which contains xi^-_m. With D the variable R_n of
the marks shifted by (m, R_m), we get R_{m+n} <= R_m + D, and D is independent of R_m with the law of R_n (levels >= m are independent of
R_m, and the marks are shift invariant). Let e_n = E R_n and q_n = E R_n^2. Then

  e_{m+n} <= e_m + e_n,  q_{m+n} <= q_m + 2 e_m e_n + q_n <= (sqrt q_m + sqrt q_n)^2, using e_n <= sqrt q_n.

By Fekete's lemma e_n/n -> a and sqrt(q_n)/n -> s, with a <= s. Taking m = n, q_{2n}/(2n)^2 <= (q_n/n^2 + (e_n/n)^2)/2, so
s^2 <= (s^2 + a^2)/2 and s = a. Hence E(R_n/n - a)^2 = q_n/n^2 - 2a e_n/n + a^2 -> 0. No ergodic theorem is needed.

The reflection x -> n - x at level n exchanges the two arrow types (alpha and beta), and turns L_n into n minus an edge of the first kind.
So W_n/n -> w in L^2, and L_n/n -> b := 1 - w. As 0 <= R_n, W_n <= n, a and b are in [0,1].

**3. The density.** Let rho_n = P(x in xi_n), which does not depend on x. Restarting from the full line at level m shows
rho_{m+n} <= rho_n, so rho_n decreases to a limit rho. For n >= M and |x - y| >= M,

  P(x in xi_n, y in xi_n) <= rho_M^2:

both events imply that x and y are reached from level n-M started from all of Z, and these two events have probability rho_M and use
marks at sites (x-M, x] and (y-M, y], which are disjoint, so they are independent.
Let I_n be finite sets of integers with |I_n|/n -> k, and N_n = |xi_n intersected with I_n|. Then E N_n = |I_n| rho_n and
E N_n^2 <= |I_n|^2 rho_M^2 + (2M+1)|I_n|. Therefore
limsup E(N_n/n - rho k)^2 <= k^2 rho_M^2 - 2 rho k * k rho + rho^2 k^2 = k^2 (rho_M^2 - rho^2) for every M, and letting M -> inf,
N_n/n -> rho k in L^2.

**4. Conclusion.** Take I_n = the integers in [bn, an], so k = max(a-b, 0), and c = rho k. On {A_n nonempty}, a point in exactly one of
A_n = xi_n cap [L_n, R_n] and xi_n cap I_n lies between L_n and bn or between R_n and an, so

  |Y_n - N_n| <= |R_n - an| + |L_n - bn| + 4

(this also covers a < b, where I_n is empty for large n). On {Y_n = 0}, T_n = 0. Hence by steps 2 and 3
E(T_n - c 1_{Y_n > 0})^2 -> 0. The events {Y_n > 0} decrease to S, because extinction is absorbing, so 1_{Y_n > 0} -> 1_S boundedly.
This gives E(T_n - c 1_S)^2 -> 0. The first of these limits only involves the law of each single Y_n, and absorption holds almost surely for
any version of the field, so the conclusion holds on whatever probability space the field X is defined. QED

**Case gamma = 1.** The burnt sites of a level form an interval, and until extinction Y_{n+1} - Y_n = -1 + Ber(alpha) + Ber(beta) with
independent terms. So c = alpha + beta - 1, and here the convergence is almost sure by the strong law.

## Lean

`solution.lean` was accepted by the checker (id `own_arXiv_2510_05914_Open_Question_Section_9298f562`, axioms propext, Classical.choice,
Quot.sound). `Statement` quantifies over every probability space (in `Type`) carrying a field with the conditional laws (4), (6) of the
paper, and asserts Mathlib's `TendstoInDistribution` to a real random variable. `strong` is convergence in measure to c on survival and
0 on extinction. `exists_isForestFire` shows that the model exists, so the statement is not vacuous.

## Numerical checks (`simulate.py`, output `simulate.out`)

- No violation of step 1 or of R_{m+n} <= R_m + D in 150 random configurations for each of 7 parameter triples.
- The law of Y_8 in the graphical model agrees with the exact law of the paper's chain within sampling noise.
- 300 runs. For (0.8, 0.7, 0.95), T_n on {Y_n > 0} has mean 0.433, 0.419, 0.416 and standard deviation 0.062, 0.035, 0.017 at
  n = 100, 400, 1600. For (0.8, 0.8, 1) and (0.95, 0.4, 1) the means approach 0.60 and 0.35 = alpha + beta - 1.
- For (0.55, 0.5, 0.56) every run was extinct by n = 100, although alpha + beta > 1. So for gamma < 1 the limit appears to be
  identically 0 for some parameters of the question. This is an observation, not a proof.

## Relation to earlier work, and what was not checked

- The model is an asymmetric Domany-Kinzel automaton (discrete-time oriented percolation), which the paper does not mention. The
  strategy (edges by subadditivity, coupling with the full-line process, density) is classical: it is Durrett's for the one-dimensional
  contact process and oriented percolation. The introduction of Tzioufas (arXiv:1411.4543v5, read) attributes the L^1 law for the
  supercritical one-dimensional contact process to Durrett (1980) and the strong law to Durrett and Griffeath (1983), and proves a central
  limit theorem for the cardinality in symmetric oriented bond percolation. An expert would regard the present result as an application
  of these methods. What is written here is a complete, short second-moment proof for the paper's full parameter range.
- Almost sure convergence for gamma < 1 would need summable error bounds, such as exponential estimates from a block construction. This was
  not carried out here.
- Durrett's papers themselves were not opened. No earlier answer to this question was found by web search. The GitHub issue search for
  the arXiv number was rate-limited on both attempts, and Zenodo, the Palomar registry and Semantic Scholar are blocked on this machine, so
  the search for prior solutions is incomplete.

## References

1. V. G. Papanicolaou, A Probabilistic Model for Forest Fires, arXiv:2510.05914v3.
2. A. Tzioufas, The central limit theorem for supercritical oriented percolation in two dimensions, arXiv:1411.4543v5; J. Stat. Phys. 171 (2018).
3. R. Durrett, Oriented percolation in two dimensions, Ann. Probab. 12 (1984), 999-1040 (not opened).
