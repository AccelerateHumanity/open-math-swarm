# arXiv:2406.02971 (W. Fang, "Maximal number of subword occurrences in a word"), Conjecture 5.2

## Statement (checked against v3 of the paper)
For binary words w and u, occ(w,u) is the number of position sets P ⊆ {1..|w|} with w|_P = u. Then
maxocc(w) = max_u occ(w,u), S_sw(w) = log2 maxocc(w), minS^(2)(n) = min over w in {0,1}^n of S_sw(w), and
L_2 = lim minS^(2)(n)/n (the limit exists by superadditivity, Prop. 3.7 and Thm 3.8).
**Conjecture 5.2: L_2 > log2(3/2).**
Known: log2(3/2) <= L_2 <= (1/2) log2(1+sqrt 2) (Cor. 3.5 and Thm 4.4). The brief is accurate. In the notation of
Bukh and Saatashvili (arXiv:2509.22619), mu_2 = 2^{L_2} lies in [3/2, sqrt(1+sqrt 2)], and they still quote 3/2 as
the lower bound.

## Prior art
- prior.py found no tracker entry, issue or repository about Conjecture 5.2. One hit, aliromman/math PR #42
  ("Disproof of Fang's Conjecture 5.7 ..."), concerns Conjecture 5.7, not 5.2. I could not open the repository because
  this session has no access to it.
- Web searches found only the paper, its AofA slides and the Dagstuhl version. None of them improves the 3/2 bound.
- I read 2509.22619 v1 (Sections 1-2 and the computation remark): it gives no lower bound above 3/2.
- Sources I could not open: Semantic Scholar (citing papers), Zenodo, Palomar, the aliromman/math repository, and the
  20 Dec 2026 preprint mentioned in the brief.

## Verdict: no_progress
I have no proof and no counterexample. What follows is a rigorous reformulation together with numerical evidence.

### A rigorous second-moment lower bound (elementary, not new in substance)
For x > 0 let F_w(x) = sum over pairs (P,Q) with |P| = |Q| and w|_P = w|_Q of x^{|P|} = sum_u occ(w,u)^2 x^{|u|}.
1. maxocc(w) >= F_w(x)/(1+x)^n, because sum_u occ(w,u)^2 x^{|u|} <= maxocc(w) * sum_u occ(w,u) x^{|u|} = maxocc(w)(1+x)^n.
2. F_{ww'}(x) >= F_w(x) F_{w'}(x): blockwise pairs of equal-length, equal-word position sets concatenate injectively.
3. Hence mu_2 >= sup over n and x of (min_{|w|=n} F_w(x))^{1/n}/(1+x).
   By Cauchy-Schwarz, F_w(x) >= sum_l C(n,l)^2 2^{-l} x^l. This only recovers the bound 3/2. Conjecture 5.2 would follow
   if, for some x, min_w F_w(x) were exponentially larger than this, uniformly in w. That is an exponential collision
   excess of the output of the fixed-length deletion channel.
4. Equivalently, in entropy form: maxocc(w) >= 2^{H(P | w|_P)} for every random position set P, with equality for P
   uniform over the occurrences of a most frequent subword. So L_2 = lim_n min_w max_P H(P | w|_P)/n. The conjecture
   says that i.i.d. Bernoulli(1/3) sampling can always be beaten by an amount linear in n.

F_w(x) is computed by the DP G(i,j) = G(i-1,j) + G(i,j-1) - G(i-1,j-1) + [w_i = w_j] x G(i-1,j-1), with
G(0,·) = G(·,0) = 1. check_small.py verifies exactly (in rationals) the DP and inequality 1 for every word with n <= 9.

### Numerical evidence
These are floating-point values, not certified bounds.
- bigF.py gives F_w(x)^{1/n}/(1+x) at x near 0.55 and n = 2000. The values are about 1.510 for (0011)^m, 1.508 for
  (000111)^m, 1.507 for (0001100111)^m and 1.519 for (01)^m. They still increase with n. So for the best known
  near-minimizers, the second-moment bound alone appears to exceed 3/2 in the limit. This supports the conjecture and
  suggests a route: prove F_w(x)^{1/n} >= c(1+x) with c > 3/2 for all w.
- A finite certificate through item 3 is out of reach. The exact min over all words of F_w(1/2)^{1/n}/1.5 is only
  1.31 at n = 12, and the periodic examples first pass 1.5 at n of about 500. Exhaustive minimization at such lengths is
  impossible.

## What remains
- One would need a structural proof that every w has an exponential collision excess (or entropy deficit) for its
  random subsequences.
- Alternatively, one would need a certified min over all w of the supermultiplicative quantity F_w(x), for example by
  branch and bound with transfer matrices, at lengths in the hundreds to thousands.

Files: explore.py, bigF.py, check_small.py (this folder).
