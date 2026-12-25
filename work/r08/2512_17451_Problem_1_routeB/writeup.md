# Equality of the one- and two-sided critical points in the borderline Dyson case alpha = 2

**Source.** N. Berger, A. Johansson, A. Öberg, *Equality of the critical inverse temperatures for the one- and two-sided Dyson models*, arXiv:2512.17451v2, Problem 1.

**Statement.** For an integer interval V let nu_beta^V be the free FK-Ising measure, nu_beta^V(G) ∝ 2^{omega(G)} prod_{ij in G}(exp(beta |i-j|^{-2}) - 1) for finite V, and the weak limit along finite intervals for V = N, Z. Let beta_c^V = sup{beta >= 0 : nu_beta^V(Perc) = 0}. Then beta_c^N = beta_c^Z.

**Verdict.** Claimed proof, for FK percolation with every real q >= 1 (q = 2 is Problem 1, q = 1 is Bernoulli percolation). The argument is by hand; it is not formalized, and it has not been refereed. The external inputs are listed in Section 0.

## 0. Conventions and inputs

q >= 1 is fixed, J(r) = r^{-2}, J_e = J(|x-y|) for e = xy, p_e = 1 - exp(-beta J_e) <= beta J_e. Intervals are integer intervals; [a,b) has b-a points. G[W] is the graph induced on W (only edges with both ends in W). H_t is an independent Bernoulli graph with edge probabilities 1 - exp(-t J_e). "Component of G[W]" means a class of connection inside W. For disjoint sets U, V: e(U,V) = sum_{u in U, v in V} |u-v|^{-2}.

Standard facts (Grimmett, *The Random-Cluster Model*; Appendix A of the source):

- **(F1)** Domain Markov property, positive association, monotonicity in beta, in the volume and in the boundary condition. Given all other edges, e is open with probability p_e if its ends are otherwise connected and p_e/(p_e+q(1-p_e)) if not; so always at most p_e. Hence, given any information on edges outside a set F, all edges of F are closed with probability >= exp(-beta sum_F J_e). (Finite volume first, then weak limits and monotone limits in F.)
- **(F2)** If V ⊂ W, then given any event on edges not inside V, the law of G[V] under nu^W dominates nu^V.
- **(F3)** Sprinkling: nu_beta^V ∪ H_t is dominated by nu_{beta+qt}^V.
- **(F4)** nu_beta^Z is translation invariant and ergodic. (For decreasing cylinder events A, B: positive association gives nu(A ∩ τ_n B) >= nu(A)nu(B), and (F2) gives nu(A ∩ τ_n B) <= nu^Λ(A) nu(B) for a box Λ containing the edges of A and missing those of τ_n B. Let n, then Λ grow: nu is mixing.)
- **(F5)** (Aizenman-Newman for q=1, Aizenman-Chayes-Chayes-Newman; Duminil-Copin-Garban-Tassion, arXiv:2011.04642, Theorem 4(ii) with λ = beta.) If theta^1(beta) is the probability of 0 <-> infinity under the *wired* measure on Z, then theta^1(beta) > 0 implies beta theta^1(beta)^2 >= 1.

beta_c^N >= beta_c^Z by (F2). For the converse fix beta_0 > beta_c^Z. **Goal:** nu_{beta_0}^N(Perc) > 0. By monotonicity this gives beta_c^N <= beta_0, hence the theorem.

*Plan.* (1) For almost every beta, boundary effects are quantitatively small. (2)-(5) For beta > beta_c^Z and an arbitrarily small sprinkling, the free box [-2L,2L) contains one component holding almost all of the infinite cluster in the middle of the box, with probability -> 1. (6) The same holds near typical scales for the half-line measure. (7)-(8) Blocks of one such scale are the vertices of a coarse inverse-square model on N with effective coupling beta theta^2 > 1 (this is where F5 enters), and this percolates on N by the Duminil-Copin-Garban-Tassion renormalization.

## 1. Choice of beta: boundary influence

Put s_l = sum_{x<l<=y, 0<=x} J(y-x) <= 2 + log l.

**Lemma 1.** Let I = [b_1,b_2] be a compact interval in (0,∞).
(a) ∫_I sum_{e ⊂ [0,l)} (nu_beta^Z(e) - nu_beta^N(e)) d beta <= b_2^2 s_l, where nu(e) is the probability that e is open.
(b) For a.e. beta in I the free and wired measures on Z coincide.

*Proof.* With Z_Λ(beta) = sum_G q^{omega(G)} prod_{e in G}(e^{beta J_e}-1), adding an edge e to the edge set multiplies the partition function by a factor in [1, e^{beta J_e}], and d/dbeta log Z_Λ = sum_e (J_e/p_e) nu_Λ(e), with J_e/p_e >= 1/beta. Let Λ consist of n consecutive blocks Q_i of length l, and F = log Z_Λ - sum_i log Z_{Q_i}. Then 0 <= F <= beta n s_l, and by monotonicity in the volume F' >= (1/beta) sum_i sum_{e ⊂ Q_i} (nu_Λ(e) - nu_{Q_i}(e)). Integrate: sum_i ∫_I sum_{e⊂Q_i}(nu_Λ - nu_{Q_i})(e) <= b_2^2 n s_l. For blocks at distance >= Ml from the ends of Λ, nu_Λ(e) is at least the probability in the box of radius Ml around the block. Let n -> ∞, then M -> ∞, and use nu^N(e) >= nu^{[0,l)}(e). This is (a).

(b) Let nu_Λ^1 be the measure on Λ = [0,l) wired outside, that is, FK on Λ ∪ {g} with coupling sum_{y∉Λ}J(x-y) between x and g. As above log(Z^1_Λ/(q Z^0_Λ)) lies in [0, 2 beta s_l], and its derivative is at least (1/beta) sum_{e⊂Λ}(nu_Λ^1 - nu_Λ^0)(e) >= (1/beta)(l-r)(nu^{1,Z} - nu^{0,Z})({0,r}) for each r < l. Integrate, divide by l, let l -> ∞: for a.e. beta the two measures give each edge the same probability. As nu^0 is dominated by nu^1, a monotone coupling is then an a.s. equality. ∎

Let d_k(beta) = sum_{e⊂[0,2^k)}(nu_beta^Z - nu_beta^N)(e). By (a) and Fatou, liminf d_k(beta)/k < ∞ for a.e. beta. **Fix beta in (beta_c^Z, beta_0)** with this property and with nu^0 = nu^1. Then theta := nu_beta^Z(0<->∞) = theta^1(beta) > 0 and beta theta^2 >= 1 by (F5). There is c_beta with d_k <= c_beta k for infinitely many k. **Fix beta_1 in (beta, beta_0)**; all sprinklings below have total rate t with qt <= beta_1 - beta. Note beta_1 theta^2 > 1.

**(1.1)** *For every s >= 1 there are infinitely many j with sum_{e⊂[2^{j-s},2^j)} (nu_beta^Z - nu_beta^N)(e) <= 2 s c_beta.* Each edge lies in at most s of these windows, so the sum over j <= k is <= s d_k <= s c_beta k for infinitely many k; if only finitely many j had the property the sum would exceed 2 s c_beta (k - const).

For sections 2-5, G ~ nu_beta^Z and A = {x : x in an infinite cluster of G}, a stationary ergodic set of density theta.

## 2. Points of A have a large exit potential

For a finite interval Q = [a,b), y in Q, let D_Q(y) be the component of y in G[Q], and for D ⊂ Q let
Pot_Q(D) = sum_{u∈D} ( 1/(u-a+1) + 1/(b-u) ).
Since sum_{m>=r} m^{-2} <= 2/r, the total J-weight between D and Q^c is at most 2 Pot_Q(D).

**Lemma 2.** For all M, eps > 0 there is rho such that for all y and all a <= y - rho:
P( y∈A and Pot_{[a,b)}(D_{[a,b)}(y)) < M for some b >= y+rho ) <= eps. The mirror statement (b fixed, a varying) also holds.

*Proof.* Let T be the first b >= y+rho with the property. {T=b} and D = D_{[a,b)}(y) are determined by G[[a,b)). Given them, by (F1) all edges from D to [a,b)^c are closed with probability >= e^{-2 beta M}, and then D is the whole cluster of y. So for every K,
P(T<∞, |D_{[a,T)}(y)| > K) <= e^{2 beta M} P(K < |C(y)| < ∞).
Choose K so that the right side is <= eps/2. On y∈A the cluster is infinite, so P(y∈A, |D_{[y-rho,y+rho)}(y)| <= K) -> 0 as rho -> ∞, and D_{[a,T)}(y) ⊇ D_{[y-rho,y+rho)}(y). ∎

## 3. Sprinkled components of points of A are dense at some scale near the boundary

**Lemma 5 (cut inequality).** Let the vertices of a finite graph be joined independently, i and j with probability 1 - e^{-w_ij}, and let S be the component of a fixed vertex o. Then E[ 2^{-(|S|-1)} exp( w(S,S^c)/2 ) ] <= 1.

*Proof.* Let c_w(T) be the probability that T is connected using edges inside T. Then P(S=T) = c_w(T)e^{-w(T,T^c)}. Realize edges by Poisson points with means w_ij and keep each point with probability 1/2. If the graph on T is connected, fix a spanning tree as a function of it; each tree edge survives with probability >= 1/2, independently, so c_{w/2}(T) >= 2^{-(|T|-1)} c_w(T). Hence the expectation is at most sum_T c_{w/2}(T) e^{-w(T,T^c)/2} = 1. ∎

**Setup.** L is a large power of 2; a and b are uniform in the integers of [-2L,-L] and [L,2L], independent of each other and of everything else; Q=[a,b). H = H_delta is independent of (G,a,b), delta > 0. For i >= 0 let
S_i^+ = {u : 2^i <= b-u < 2^{i+1}}, S_i^- = {u : 2^i <= u-a < 2^{i+1}}.
i_1 is the largest i with 2^{i+1} <= L, and a *shell* is any S_i^± with i_2 <= i <= i_1, where i_2 is a constant chosen below. Shells are disjoint, S_i^+ ⊂ [0,2L), S_i^- ⊂ [-2L,0), and |S_i^±| = 2^i. Put λ_S(D) = |D∩S|/|S|.

**Lemma 6.** For D ⊂ Q: Pot_Q(D) <= 16 + near(D) + sum_S λ_S(D), where near(D) is the sum of 1/(b-u) over u∈D with b-u < 2^{i_2} plus the sum of 1/(u-a+1) over u∈D with u-a < 2^{i_2}. For disjoint sets D the numbers near(D) add up to at most 2(1+i_2).

*Proof.* A point of a shell S has the term for its own end at most 1/|S|. All terms not mentioned in near(D) or in the shell sum concern an end at distance > L/2, so they are at most 2/L each; there are at most two per point and |Q| <= 4L. ∎

**Proposition 3.** Call a set D ⊂ Q *thin* if λ_S(D) <= theta/4 for all shells. For x in Z let D'_Q(x) be the component of x in (G∪H)[Q]. For every eps_1 > 0 there is i_2 such that, for all large L and all |x| <= L/2, P(x∈A, D'_Q(x) thin) <= eps_1.

*Proof.* Let M' >= 8 log 2/(delta theta) and M* = 16 + 2M'. Let eps>0 be small and rho = rho(M*,eps) from Lemma 2 (both versions); take 2^{i_2} >= rho.

*Good environment.* For a <= -L let Y_a be the set of y∈A∩[0,2L) such that Pot_{[a,b')}(D_{[a,b')}(y)) < M* for some b' >= y+rho. Then E|Y_a| <= 2L eps. If |Y_a∩S_i^+| > (theta/4)2^i then Y_a has more than (theta/8)2^{i+1} points in [b-2^{i+1},b). By the one-sided maximal inequality (choose disjoint intervals greedily from the right) there are at most (8/theta)|Y_a| such b, so this happens for some i with probability <= 16 eps/theta. The same holds at the other end, with b fixed and a random. By the ergodic theorem on both sides of a and b, with probability tending to 1 as i_2 -> ∞, uniformly in L, |A∩S| >= (3/4)theta|S| for all shells. Therefore, if eps is small and i_2 is large, with probability >= 1 - eps_1/3 the following holds:

(3.1) for each shell S the set O_S of all y∈A∩S with Pot_Q(D_Q(y)) >= M* satisfies |O_S| >= (theta/2)|S|.

i_2 is now fixed. Let M_x be a large constant. By Lemma 2 with rho <= L/2, for L large P(x∈A, Pot_Q(D_Q(x)) < M_x) <= eps_1/3 for |x| <= L/2.

*Exploration.* Condition on (G,a,b) with (3.1), x∈A and Pot_Q(D_Q(x)) >= M_x. Let 𝒫 be the finite set of components of G[Q] consisting of D_Q(x) and all components meeting O := ∪_S O_S. Join D, D'∈𝒫 if H has an edge between them; this is the graph of Lemma 5 with w(D,D') = delta e(D,D'). Let 𝒮 be the component of o = D_Q(x). Then ∪𝒮 ⊂ D'_Q(x).

A member D ≠ o of 𝒫 has Pot_Q(D) >= 16+2M', so by Lemma 6 it is *low* (near(D) >= M') or *high* (sum_S λ_S(D) >= M'). There are at most N_low := 2(1+i_2)/M' low ones, a constant independent of L. Let h be the number of high members of 𝒮 other than o. Members are disjoint, so sum_S λ_S(∪𝒮) >= M_x - 16 - 2(1+i_2) + M'h =: M'_x + M'h.

Suppose D'_Q(x) is thin. Then ∪𝒮 is thin, so O_S \ ∪𝒮 has at least (theta/4)|S| points in each shell S, and these lie in ∪(𝒫\𝒮). Points of S have distance less than |S|, so
e(∪𝒮, ∪(𝒫\𝒮)) >= sum_S λ_S(∪𝒮)|S| (theta/4)|S| / |S|^2 >= (theta/4)(M'_x + M'h).
Since |𝒮|-1 <= N_low + h, the variable in Lemma 5 is at least
2^{-N_low-h} exp( (delta theta/8)(M'_x+M'h) ) >= 2^{-N_low} exp(delta theta M'_x/8),
by the choice of M'. By Lemma 5 and Markov, the conditional probability of thinness is <= 2^{N_low} exp(-delta theta M'_x/8), which is <= eps_1/3 if M_x is chosen large (i_2 being fixed first). ∎

## 4. Linear-size components in free boxes

**Proposition 4.** Let B=[-2L,2L), L a power of 2, and let D*(x) be the component of x in (G∪H)[B]. Then sup_{|x|<=L/2} P(x∈A, |D*(x)| < theta L/32) -> 0 as L -> ∞.

*Proof.* D'_Q(x) ⊂ D*(x). If D'_Q(x) is not thin, then |D*(x)∩[b-2^{i+1},b)| >= (theta/8)2^{i+1} for some i, or the mirror statement holds at a. By the maximal inequality at most (8/theta)|D*(x)| values of b, and as many values of a, have this property. If |D*(x)| < theta L/32 this is at most L/4 each. As (a,b) is independent of (G,H), given (G,H) with |D*(x)| < theta L/32 the set D'_Q(x) is thin with probability >= 1/2. So the probability in question is at most 2 P(x∈A, D'_Q(x) thin), and Proposition 3 applies with arbitrary eps_1. ∎

## 5. Merging boundedly many components

**Lemma 7.** Let W be an interval divided into equal cells, each cell being divided dyadically m further times (cell lengths large compared with 2^m). Let A' ⊂ W have at least (theta/2)|c| points in every cell c of each of the levels 0,...,m. Let 0 < kappa <= theta/4, and let A' = U ⊔ V with |U|,|V| >= kappa|W|. Then e(U,V) >= E_m(kappa), where E_m(kappa) does not depend on |W| and E_m(kappa) -> ∞ as m -> ∞.

*Proof.* Fix a level with cell length r. Some cell has U-density >= kappa, some cell has V-density >= kappa, and each cell has at least one of the two, since theta/2 >= 2 kappa. Going along the cells from left to right we find a cell with both properties or two neighbouring cells, one with each. So inside an interval of length <= 2r there are sets U_0⊂U, V_0⊂V with at least kappa r points each. Pairs at distance < hr number at most 3h r^2 for r large; with h = kappa^2/6 at least kappa^2 r^2/2 pairs have distance in [hr,2r). They contribute at least kappa^2/8. Using only every s_0-th level, 2^{s_0} >= 2/h, these distance ranges are disjoint, so the contributions add up. Thus E_m >= (kappa^2/8) floor(m/s_0). ∎

**Lemma 8.** In Lemma 7 suppose A' is contained in the union of n disjoint sets V_1,...,V_n, each connected in some graph Γ, and kappa <= theta/(4n). Add an independent H_delta. With probability >= 1 - 2^n exp(-delta E_m(kappa)), one component of Γ ∪ H_delta[W] contains all but at most kappa|W| points of A'.

*Proof.* By a union bound, with this probability H_delta[W] has an edge between the two sides of each splitting of {V_1,...,V_n} into two classes for which both sides contain >= kappa|W| points of A'. The V_i are merged into classes. The class with most points of A' has at least |A'|/n >= kappa|W| of them, so the rest has < kappa|W|. ∎

**Proposition 5.** Let B=[-2L,2L), W_0=[-L/2,L/2), delta, kappa > 0. The probability that some component of (G∪H_{2delta})[B] contains all but at most kappa L points of A∩W_0 tends to 1 as L -> ∞ along powers of 2.

*Proof.* H_{2delta} is the union of independent H_delta, H'_delta. (G∪H_delta)[B] has at most n = 128/theta components of size >= theta L/32. By Proposition 4 the set A' of points of A∩W_0 in such components misses o(L) points of A∩W_0 in expectation. For fixed m, by the ergodic theorem, all cells of levels <= m have A-density >= (3/4)theta with probability -> 1, so A' has density >= theta/2 in all of them with probability -> 1. Apply Lemma 8 with kappa' = min(kappa/2, theta/(4n)) and H'_delta, let L -> ∞ and then m -> ∞. ∎

## 6. One good scale for the half-line measure

For an interval 𝔅 of length l = 2^j, divided into 1/eta cells of length eta l (1/eta a power of 2), let E(𝔅) be the event that G[𝔅] has a component with at least (1-eps)theta eta l points in every cell except possibly the first and the last. This is an increasing event depending only on G[𝔅].

**Proposition 6.** For all eps, eta, p_0 > 0 there are arbitrarily large l = 2^j with nu^N_{beta_1}(E([0,l))) >= 1 - p_0.

*Proof.* Take s and eta' = 2^{-g} with 2^{-s} + 2 eta' <= eta, W=[2^{-s}l,l), W'=[(2^{-s}+2eta')l,(1-2eta')l). Let t = (beta_1-beta)/q = 3 delta.

*Two-sided measure.* Apply Proposition 5 (translated) to boxes of length 4L with L = eta' l, contained in W, whose middle parts of length L cover W' and are shifted by L/2 successively. The number of boxes depends on eta' only. If kappa < theta/16 and all these events occur and A has density >= theta/2 on the overlaps, then components belonging to neighbouring boxes both contain more than half of the points of A in the overlap of the middle parts, so they intersect. Hence for each kappa_1 > 0, with probability -> 1 as l -> ∞, one component U of (G∪H_{2delta})[W] contains all but kappa_1 l points of A∩W'.

*Half-line measure.* Let G_0 ⊂ G|_N be a monotone coupling with G_0 ~ nu_beta^N, G ~ nu_beta^Z, and let all H be independent of it. By (1.1) there are infinitely many j for which the expected number of edges of G[W] not in G_0 is at most 2 s c_beta. This bound does not depend on j. So with probability >= 1 - p_0/4 this number is at most a constant N_0. Then U is covered by at most n = N_0+1 components of (G_0∪H_{2delta})[W], because deleting one edge increases the number of components by at most one. Let kappa_2 be small depending on eps, eta, theta, N_0, then m large, then kappa_1 small depending on m. The ergodic theorem gives A-density >= (3/4)theta in all cells of levels <= m in W', so A' = A∩W'∩U satisfies the density assumption of Lemma 8, with probability -> 1. Lemma 8, with a further independent H'_delta, gives with probability >= 1 - p_0/2 (j large) one component of (G_0∪H_{3delta})[W] containing all but (kappa_1+kappa_2) l points of A∩W'. As W' contains all cells of [0,l) except the first and last, and A has density >= (1-eps/2)theta in each of them with probability -> 1, E([0,l)) holds for G_0∪H_{3delta} with probability >= 1-p_0. By (F3) and monotonicity it holds for nu^N_{beta_1} too. ∎

## 7. Reduction to a coarse model

Let rho = (1-eps)(1-2eta)theta. Since beta_1 theta^2 > 1, we can fix eps and eta_0 so that b := beta_1 ((1-eps)(1-2eta_0)theta)^2 > 1. For eta <= eta_0 let l be as in Proposition 6. Let 𝔅_i=[il,(i+1)l), and if E(𝔅_i) holds let U_i be a component of G[𝔅_i] as in its definition. If E(𝔅_i), E(𝔅_j) hold and d=|i-j| >= 1, then |U_i| >= rho l and all distances are <= (d+1)l, so

(7.1) beta_1 e(U_i,U_j) >= b/(d+1)^2.

For d = 1, using the k-th cell of 𝔅_i from the common boundary and the k'-th cell of 𝔅_{i+1},

(7.2) beta_1 e(U_i,U_{i+1}) >= beta_1 ((1-eps)theta)^2 sum_{k,k'=2}^{1/eta-1} (k+k')^{-2} =: Λ(eta) -> ∞ as eta -> 0.

*Coarse model.* Let X=(X_i) be i.i.d., P(X_i=1)=1-p, S={i : X_i=1}, and given S let 𝒢 be the free FK measure (parameter q) on S∩I, I a finite interval, with edge weights e^{w(|i-j|)}-1, where w(1)=Λ and w(d)=b/(d+1)^2 for d >= 2.

**Claim.** Let nu^N_{beta_1}(E([0,l))) >= 1-p/2. There is n_1 such that for every n > n_1, under nu_{beta_1}^{[0,nl)}, the graph on {i <= n-n_1 : E(𝔅_i) holds} in which i~j if G has an edge between U_i and U_j can be coupled to contain the coarse model on I=[0,n-n_1].

*Proof.* By weak convergence nu_{beta_1}^{[0,n_1 l)}(E([0,l))) >= 1-p for some n_1. By (F2), for i <= n-n_1, given G[[0,il)) the law of G[[il,nl)) dominates the free measure on [il,nl), so E(𝔅_i) has conditional probability >= 1-p. Since E(𝔅_0),...,E(𝔅_{i-1}) are determined by G[[0,il)), the indicators dominate X. Given all graphs G[𝔅_i], the edges between different blocks form an FK model with the wiring given by the components of the G[𝔅_i]. Forcing all edges to be closed except those between the sets U_i gives a stochastically smaller law, in which each U_i acts as one vertex and the edges between U_i and U_j act as one edge of weight exp(beta_1 e(U_i,U_j))-1. Now use (7.1), (7.2) and monotonicity in the weights and in the vertex set. ∎

## 8. The coarse model percolates on N

This follows Duminil-Copin, Garban and Tassion (arXiv:2011.04642, Lemma 2, Theorem 4(i)), with closed sites added and with nested boxes starting at 0.

**Theorem 9.** Let b > 1. There are Λ_0 < ∞, p > 0 and K_1 such that for Λ >= Λ_0 and every K, for all sufficiently large finite intervals I=[0,n], with probability >= 0.99 some component of 𝒢 on S∩I meets [0,2K_1) and has at least K vertices.

*Proof.* Choose theta_* in (3/4,1) with b theta_*^2 > 1. For K>=1 let B_K^i=[K(i-1),K(i+1)), B_K=B_K^0. A block is τ-good if the graph induced on it has a component with >= 2τK vertices. Let p(K,τ) be the probability that B_K is τ-bad when I=B_K. By monotonicity it bounds the probability that a block is bad in any larger volume, also given all edges and sites outside the block. For τ > 3/4 this large component is unique; call it C(block).

*Step 1.* **There is C_0, depending on b, q, theta_*, such that for τ >= theta_*, C >= C_0, K >= 1:**
p(CK, τ-C_0/C) <= p(K,τ)/100 + 2C^2 p(K,τ)^2.

Consider B_K^i, |i| <= C-1, inside B_{CK}. Two such blocks are disjoint iff their indices differ by at least 2. The probability of two disjoint bad blocks is at most C(2C-1,2) p(K,τ)^2 <= 2C^2 p(K,τ)^2. Large components of consecutive good blocks intersect, since they have together at least 4τK-2K > K points in the common half. If all blocks are good, the union of the large components has at least 2τCK points (use every second block). Otherwise, and if no two bad blocks are disjoint, some B_K^i is bad and all B_K^j with |j-i| >= 2 are good; call this event E_i, so P(E_i) <= p(K,τ). Let C^- and C^+ be the unions of the C(B_K^j) over j <= i-2 and j >= i+2. Each is connected or empty.

If i >= C-C_0, then |C^-| >= τK(i+C-2) >= 2τCK - τK(C_0+2) >= 2(τ-C_0/C)CK for C_0 >= 2, so B_{CK} is (τ-C_0/C)-good; the same holds if i <= -(C-C_0).

If |i| < C-C_0 and C^-, C^+ are joined by an edge, the joined component has >= 2τCK-4τK >= 2(τ-C_0/C)CK points, so B_{CK} is good again. It remains to bound the probability that there is no edge between them. The event E_i and the sets C^± are determined by the graphs on [-CK,K(i-1)), B_K^i and [K(i+1),CK), so not by edges between C^- and C^+. Given all other edges, C^- and C^+ act as two vertices joined by one edge of weight e^w-1, w=w(C^-,C^+), so the probability of no open edge is e^{-w} or q/(q-1+e^w), in both cases at most q e^{-w}. Let y_1<y_2<... be the points of C^+. Using the disjoint good blocks B_K^{i+2}, B_K^{i+4},..., we get y_r <= K(i+1)+2K+r/τ for r <= R, and similarly on the left, where R >= K(C-|i|)/2 if C_0 is large. Distances between C^- and C^+ are >= 2, so
w >= b sum_{r,r'<=R} (7K+(r+r')/τ)^{-2} >= b τ^2 sum_{r,r'<=R} (7K+r+r')^{-2} >= bτ^2 ∫_0^R∫_0^R (9K+x+y)^{-2} dx dy = bτ^2 log( (9K+R)^2/(9K(9K+2R)) ) >= bτ^2 log((C-|i|)/36).
So the probability of E_i with no such edge is at most p(K,τ) q (36/(C-|i|))^{bτ^2}. Summing over |i| < C-C_0 gives at most p(K,τ)·2q sum_{n>C_0}(36/n)^{b theta_*^2} <= p(K,τ)/100 for C_0 large, because b theta_*^2 > 1. This proves Step 1.

*Step 2.* Let C_n = n^3 C_1, K_1=C_1, K_{n+1}=C_{n+1}K_n, τ_{n+1}=τ_n-C_0/C_{n+1}, with C_1 >= C_0 so large and τ_1 < 1 such that all τ_n >= theta_*. Let u_n=p(K_n,τ_n), v_n=C_n^2 u_n. As C_{n+1} <= 8C_n, Step 1 gives v_{n+1} <= 0.64 v_n + 8192 v_n^2, so v_1 <= 10^{-5} implies v_n <= 10^{-5} for all n. If all 2C_1 sites of B_{K_1} are open and all nearest-neighbour edges in it are open, it is τ_1-good; hence u_1 <= 2C_1(p+q e^{-Λ}), and v_1 <= 10^{-5} for p small and Λ large.

*Step 3.* Let I_n=[0,2K_n), a translate of B_{K_n}. Let R_n be the event that, among the K_n-blocks of I_{n+1}, no two disjoint ones are bad, the first C_0 are good, and if there is a bad block with index i in the central range |i| < C_{n+1}-C_0 (some such i with E_i), then C^- and C^+ are joined by an edge. On R_n, by Step 1, I_{n+1} is τ_{n+1}-good. Moreover its large component contains C(I_n): I_n is the first of the K_n-blocks, it is good, and C(I_n) lies in the chain or in C^-, which is part of the component found in Step 1 (a bad block near the left end is excluded by the condition on the first C_0 blocks). By Step 1, P(R_n^c) <= C_0 u_n + u_n/100 + 2C_{n+1}^2 u_n^2, in every volume containing I_{n+1}. The sum over n of these bounds plus u_1 is at most 2C_0 10^{-5}/C_1^2 + 10^{-5} + 10^{-7} < 0.01. So with probability >= 0.99 all R_n with I_{n+1} ⊂ I occur and I_1 is good, and then C(I_1) ⊂ C(I_2) ⊂ ..., |C(I_n)| >= (3/2)K_n. ∎

## 9. Conclusion

Fix eps, eta_0, b as in Section 7; take Λ_0, p, K_1 from Theorem 9; choose eta <= eta_0 with Λ(eta) >= Λ_0; then l from Proposition 6 with p_0 = p/2. By the Claim and Theorem 9, for each K and all large n, with nu_{beta_1}^{[0,nl)}-probability >= 0.99 some component meets the fixed finite set [0,2K_1 l) and has at least K vertices. This event is increasing, so nu_{beta_1}^N gives it probability >= 0.99 for each K (for events seen in a finite box; let the box grow). Let K -> ∞: with probability >= 0.99 the finite set [0,2K_1 l) meets an infinite cluster. So nu_{beta_1}^N(Perc) >= 0.99, and nu_{beta_0}^N(Perc) > 0 since beta_0 > beta_1. Hence beta_c^N <= beta_0 for each beta_0 > beta_c^Z, that is, **beta_c^N = beta_c^Z** for alpha = 2 and every q >= 1. ∎

## Checks, and what remains uncertain

- `check_lemmas.py` (same folder) checks by exact enumeration or random tests on small cases: Lemma 5; the partition function bounds, derivative formula and volume/wiring monotonicity in Lemma 1 (q = 1, 1.5, 2, 3); Lemma 6 and the exit weight bound; the maximal inequality with constant 1; the double integral bound and the recursion of Section 8. All passed. These are tests of finite lemmas only; the limiting statements (Propositions 3-6) are not tested by computation.
- The proof depends on (F5), a published theorem quoted from arXiv:2011.04642, Theorem 4(ii), and on standard FK facts (F1)-(F4). (F5) is used only to get beta_1 theta^2 > 1.
- There is no independent expert review and no Lean proof. `draft.lean` contains the formal statement only.
- Prior art: web searches found no solution. The GitHub search was rate limited, and Zenodo, Palomar and the citation lookup are blocked on this machine, so these were NOT searched. The nearest recent paper, arXiv:2607.18011 (local giants for long-range percolation), treats d >= 2 and 1 < alpha < 2 and says one-dimensional questions are left to another paper in preparation.

## References

1. N. Berger, A. Johansson, A. Öberg, arXiv:2512.17451v2.
2. H. Duminil-Copin, C. Garban, V. Tassion, *Long-range models in 1D revisited*, arXiv:2011.04642v2.
3. M. Aizenman, C. M. Newman, Comm. Math. Phys. 107 (1986) 611-647 (as cited in 2).
4. M. Aizenman, J. T. Chayes, L. Chayes, C. M. Newman, J. Stat. Phys. 50 (1988) 1-40 (as cited in 2).
5. J. Z. Imbrie, C. M. Newman, Comm. Math. Phys. 118 (1988) 303-336 (as cited in 2).
6. G. Grimmett, *The Random-Cluster Model*, Springer 2006 (standard facts, quoted from memory).
7. Y. Moreno Alonso, J. Komjáthy, arXiv:2607.18011v2 (introduction read only).
