# Dropping uniform convergence in Zeng's Theorem 18 (Question 3)

**Source.** H. Zeng, *A note on multi-transitivity in non-autonomous discrete systems*, arXiv:2505.24657v1, Section 4, Question 3:
"If we drop the condition 'uniform convergence' in Theorem 18 ('collective convergence' in Theorem 17, respectively), does the result still hold in non-autonomous discrete dynamical systems?"

**Verdict.** No for Theorem 18 (Part A, proved below and checked in Lean). The argument in Part B gives "no" for Theorem 17 as well; that part is *not* formalized and has had no independent check.

## Conventions (Section 2 of the source)

N = {1,2,3,...}; X is a compact metric space; f_n : X -> X is continuous; f_1^n = f_n o ... o f_1, f_1^0 = id. U and V are nonempty open sets (the source prints "non-empty subsets" in the definitions of transitivity, but its proofs use open sets).

* *Syndetic* A in N: some M >= 1 such that {i,...,i+M} meets A for every i >= 1.
* *Syndetically transitive*: {n : f_1^n(U) meets V} is syndetic for all U, V.
* *Minimal*: every orbit {x, f_1^1(x), f_1^2(x), ...} is dense.
* *Syndetically sensitive*: some delta > 0 such that for every U the set {n : d(f_1^n x, f_1^n y) > delta for some x, y in U} is syndetic. (The source prints d(f_1^n(x), f_1^n(x)), an evident misprint.) *Sensitive*: that set is nonempty for every U.
* *k-periodic* x: f_1^{kn}(x) = x for all n in N. *Totally transitive*: for each k, the system of the maps f_1^{kn}, n in N, is transitive.
* *Weakly mixing*: for all U1, U2, V1, V2 one n has f_1^n(U1) meeting V1 and f_1^n(U2) meeting V2.

Theorem 18: if f_n converges uniformly, then syndetically transitive and not minimal implies syndetically sensitive.

## Part A. Theorem 18 fails without uniform convergence

**Theorem A.** There are homeomorphisms f_n of [0,1] whose system is syndetically transitive and not minimal, but not sensitive, hence not syndetically sensitive.

*Construction.* For t > 0 let g_t(x) = t x / (1 - x + t x) on [0,1]. The denominator is positive. In the coordinate x/(1-x) on (0,1) the map g_t is multiplication by t, and g_t fixes 0 and 1. So g_t is a homeomorphism, g_s o g_t = g_{st}, and g_1 = id.

Let (q_j), j >= 0, be dense in (0,infinity). Put t_0 = 1 and, for n >= 1, t_n = q_j where 2^j exactly divides n. Let f_n = g_{t_n/t_{n-1}}. The product telescopes, so f_1^n = g_{t_n}.

*Syndetically transitive.* Given U, V, choose x in U and y in V with 0 < x, y < 1. For t = y(1-x)/(x(1-y)) we have g_t(x) = y. The map s -> g_s(x) is continuous, so g_{q_j}(x) lies in V for some j. Every n = 2^j(2k+1) has t_n = q_j, hence f_1^n(x) in V. These n have constant gap 2^{j+1} and start at 2^j, so the set is syndetic.

*Not minimal.* f_1^n(0) = 0 for every n.

*Not sensitive.* For x, y in [1/3, 2/3],

    g_t(x) - g_t(y) = t (x-y) / ((1-x+tx)(1-y+ty)).

Each factor of the denominator is at least (1+t)/3, and t/(1+t)^2 <= 1/4. Therefore |g_t(x) - g_t(y)| <= (9/4)|x-y| for every t > 0. Given delta > 0, a small enough interval around 1/2 has all its images of diameter below delta. So no delta is a sensitivity constant. QED

Of course f_n does not converge uniformly here, in agreement with Theorem 18.

**Verification.** `solution.lean` states the implication without uniform convergence, for all compact metric spaces, and proves its negation. The checker accepted it: id `own_arXiv_2505_24657_Question_3_part_on_Th_4801b3de`, axioms propext, Classical.choice, Quot.sound. In the file f_n is indexed by n >= 1 and the value `f 0` is unused. `check.py` tests the identities exactly and the Lipschitz bound numerically.

## Part B. Theorem 17 fails without collective convergence (not formalized)

Theorem 17: if the f_n are feebly open and surjective, f_n -> f uniformly, and {f_n^{n+k}}_k converges collectively to {f^k}_k, then totally transitive with dense periodic points implies weakly mixing.

**Theorem B.** There are homeomorphisms f_n of X = [0,1]^2 converging uniformly to the identity, whose system is totally transitive and has dense periodic points, but is not weakly mixing.

*Shears.* For real c let s_c = g_{e^c} on [0,1]; then s_c o s_{c'} = s_{c+c'}. The derivative of s_c(y) in c is s_c(y)(1 - s_c(y)) <= 1/4, so |s_c(y) - y| <= |c|/4. Let b_{a,r}(x) = max(0, 1 - |x-a|/r), and

    V_c(x,y) = (x, s_{c b_{a,r}(x)}(y)),   H_c(x,y) = (s_{c b_{d,r}(y)}(x), y).

For fixed a, d, r these are two one-parameter groups of homeomorphisms of X, each moving points by at most |c|/4. V_c fixes every point with |x-a| >= r, and H_c every point with |y-d| >= r.

*Stages.* Let p_1, p_2, ... be dense in X. Let (U_m, V_m), m >= 1, run through all pairs of nonempty members of a countable base, each pair infinitely often. In stage m choose u = (a,b) in U_m and v = (c,d) in V_m, all four coordinates in (0,1), with a different from the first coordinates and d from the second coordinates of p_1,...,p_m. Choose r < 1/10 so small that |a - x(p_i)| > r and |d - y(p_i)| > r for i <= m. Let s_lambda(b) = d and s_mu(a) = c. Then H_mu V_lambda (a,b) = H_mu(a,d) = (c,d). Take K >= m max(|lambda|,|mu|,1), and let the maps of stage m be, in this order:

    K times V_{lambda/K};  K times H_{mu/K};  m times id;  K times H_{-mu/K};  K times V_{-lambda/K}.

The sequence (f_n) lists the maps of stage 1, then of stage 2, and so on. Let N_m be the time at which stage m ends. Then:

1. Every map of stage m is a homeomorphism within 1/m of the identity, so f_n -> id uniformly, and every f_n is feebly open and surjective.
2. The maps of stage m compose to the identity, so f_1^{N_m} = id. At every time n within stage m, f_1^n = H_{mu'} V_{lambda'} for some real lambda', mu', with the a, d, r of that stage.
3. Every map of stage m fixes p_1, ..., p_m.

*Dense periodic points.* p_i is N_i-periodic. Indeed f_1^{N_i} = id, and all later maps belong to stages m > i, which fix p_i. So f_1^n(p_i) = p_i for all n >= N_i, in particular for all multiples of N_i.

*Totally transitive.* Given k, U, V, there is a stage m >= k with U_m inside U and V_m inside V. At the m+1 consecutive times n = N_{m-1} + 2K, ..., N_{m-1} + 2K + m (with N_0 = 0) we have f_1^n(u) = v. One of these times is a multiple of k.

*Not weakly mixing.* Let U1 = (0,1/5) x (0,2/5), U2 = (4/5,1) x (0,2/5), V1 = V2 = (0,1) x (3/5,1). Suppose f_1^n(U1) meets V1 and f_1^n(U2) meets V2, with n in stage m. Write f_1^n = H_{mu'} V_{lambda'}. H does not change the second coordinate, so V_{lambda'} changes the second coordinate of some point of U1 and of some point of U2. Hence |x-a| < r < 1/10 for some x < 1/5 and also for some x > 4/5. This gives a < 3/10 and a > 7/10, a contradiction. QED

`check17.py` runs twelve stages in floating point and checks items 1-3, the hitting times and the failure of weak mixing on sample points.

## Prior art and what remains uncertain

* **A possible earlier answer to Part A that could not be opened.** *Remarks on sensitivity and chaos in nonautonomous dynamical systems*, J. Difference Equ. Appl. 28 (2022) 289-294, doi:10.1080/10236198.2022.2027394 (listed under M. Salman). Its abstract, seen only as a search extract, announces a nonautonomous system that is syndetically transitive but not syndetically sensitive. The abstract does not say whether that system is non-minimal, which is the point here: an irrational rotation is already syndetically transitive and not sensitive, but it is minimal. If the published example is non-minimal, it answers the Theorem 18 part, before the question was printed. **This should be read before any claim of novelty.** The mathematics above does not depend on it.
* Opened, with a search for the relevant terms, and no answer found: arXiv 2410.13614 (its Example 5 is not claimed to be syndetically transitive), 2509.06416, 2512.22663, 2605.22762, 2303.09579, 1806.05816 (actions of a fixed semigroup), 2310.03422, 2608.16917.
* Not searched, as they were unreachable: Zenodo, the Palomar registry, Semantic Scholar. GitHub searches by content were refused by rate limits; searches by arXiv number returned nothing.
* Part B rests on the written proof and a floating-point test only.
