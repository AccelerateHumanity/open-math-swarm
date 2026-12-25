# The smallest spectral gap of the twisted unknots TU_n (arXiv:2501.12378, Conjecture 20)

**Source.** A. Schmidhuber, M. Reilly, P. Zanardi, S. Lloyd, A. Lauda, *A quantum algorithm for Khovanov homology*, arXiv:2501.12378v2, Conjecture 20: "The smallest gap for TU_n occurs in homological degree 0 and q-degree 3-n." The paper verifies it for n <= 10 and says that the location of the minimum could not be proved for larger n.

**Verdict.** Claimed proof, for all n >= 1, with the closed form of the gap:

> **Theorem.** Let n >= 1. The smallest nonzero eigenvalue of the Hodge Laplacian of the Khovanov complex of TU_n, over all bidegrees, is 2 - 2cos(pi/(n+2)), and it is attained in bidegree (0, 3-n).

The proof is by hand; it has not been refereed or formalised. "Occurs in" is read as "is attained in". The minimum is not attained only there: d is an isometry up to scale on the eigenvector, so the same eigenvalue also occurs in homological degree 1, same q-degree. This is unavoidable for any Hodge Laplacian.

## 0. Setting

Put N = n+1. The complex: A has orthonormal basis 1, X, with 1·1=1, 1·X=X·1=X, X·X=0. For a subset S of the n edges of the path on sites 1..N, C_S = A^{⊗ components of S}; d adds an edge, multiplies the two components, with sign (-1)^{number of earlier edges in S}. (All resolutions of TU_n are of this form, since every differential is a merge; paper, Section 6.4.)

Basis vectors are *words*: sequences of letters `1_a` and `X_c` (a component of size a, c >= 1 with label 1 or X), of total size N. The number m of letters X is preserved by d. Put

* r = N - m, k = |S| = N - (number of letters), s = number of letters of type 1. Then s = r - k.

So 0 <= k <= r. Bidegree (0, 3-n) is k = 0, r = 2. Write Delta^k for the Laplacian on C^k (r fixed), d_k : C^k -> C^{k+1}, and

lam(theta) = 2 - 2cos(theta), lam* = lam(pi/(N+1)) = lam(pi/(n+2)).

The nonzero eigenvalues of Delta^k are those of d_k^* d_k and of d_{k-1}^* d_{k-1}. So it is enough to bound the nonzero eigenvalues of each d_k^* d_k.

**Sectors r <= 1.** r = 0: d = 0. r = 1: only d_0 matters, and d_0^*d_0 on the N positions of the single 1 is the signless Laplacian of a path, with nonzero eigenvalues 2-2cos(pi j/N), all > lam*.

**From now on r >= 2.** Then d_r = 0 and the d_k with 0 <= k <= r-1 are needed. They are covered by these Laplacians:

* (A) k = 0: Delta^0 covers d_0.
* (B) k = r-1 (s = 1, k >= 1): Delta^{r-1} covers d_{r-1} and d_{r-2}.
* (C) for 1 <= k <= r-3: Delta^{k+1} covers d_k; it has s >= 2 and at least 2 edges.

So it suffices to show Delta^k >= lam* in cases (A), (B), and (C'): s >= 2, k >= 2.

## 1. The Laplacian and the comparison matrix

**Lemma 1.** The diagonal entry of Delta at a word w is
dg(w) = sum_{1_a}(a-1) + 2 sum_{X_c}(c-1) + #{adjacent pairs of letters that are not XX}.
The off-diagonal entries have absolute value at most 1, and are nonzero only for these *moves* on two adjacent letters:

* X_c X_d -> X_j X_{c+d-j}, 1 <= j <= c+d-1, j ≠ c;
* 1_a X_b -> X_j 1_{a+b-j}, 1 <= j <= a, and the mirror image X_b 1_a -> 1_{a+b-j} X_j, 1 <= j <= a.

*Proof.* Write d = sum_e ±d_e. Terms d_e^*d_e (e not in S): m^*m is 1 on 11, 0 on XX, and sends 1X and X1 to 1X + X1. Terms d_e d_e^* (e in S): m m^* is 1 on the label 1 and 2 on X. This gives the diagonal and the moves 1_aX_b -> X_a1_b (j = a). For e ≠ e' the terms "add e', then remove e" and "remove e, then add e'" have opposite signs. They cancel unless e' is an end of the component P containing e. Let Q be the component beyond e', and let e cut P into P1, P2 with P2 next to Q. For labels (p,q) = (1,1) and (X,1) both orders give the same result and cancel. For (1,X), adding first gives 1⊗X + X⊗1 on (P1, P2∪Q), removing first gives 1⊗X; the difference is X_{P1} 1_{P2∪Q}. For (X,X), adding first gives 0, removing first gives X_{P1} X_{P2∪Q}. Mirror images are the same, and different (e,e') give different words. ∎

Let M be the matrix with diagonal dg and entry -1 for each move. M is symmetric and <psi, Delta psi> >= <|psi|, M|psi|>. Hence:

**Lemma 2.** If phi > 0 satisfies M phi >= mu phi entrywise on a sector, then Delta >= mu there. (For symmetric M with nonpositive off-diagonal entries, <u,Mu> = sum over moves {w,w'} of phi(w)phi(w')(u(w)/phi(w) - u(w')/phi(w'))^2 + sum_w u(w)^2 (M phi)(w)/phi(w).)

So the task is to find a positive phi with M phi >= lam* phi in cases (A), (B), (C').

## 2. Case (A): k = 0, r >= 2, and attainment

A word is a set of positions a_1 < ... < a_r of the letters 1_1 among N sites. Let theta = pi/(N+1), h(p) = sin(theta p), so h(0) = h(N+1) = 0, h > 0 on 1..N and 2h(p) - h(p-1) - h(p+1) = lam* h(p). Put phi = sum_{p=a_1}^{a_r} h(p).

M phi(w) = sum over hops of (phi(w) - phi(w')) + (number of adjacent 11 pairs) phi(w). A hop of a_1 to the left contributes -h(a_1 - 1) (and 0 = h(0) if a_1 = 1, when the hop is missing); a hop to the right contributes h(a_1). If the hop to the right is blocked by a_2 = a_1+1, the 11 pair contributes phi(w) instead. The same holds for a_r; the middle particles contribute >= 0.

* If r >= 3, the pairs (a_1,a_2) and (a_{r-1},a_r) are different and phi(w) >= h(a_1), h(a_r).
* If r = 2 and a_2 = a_1+1, the single pair contributes phi(w) = h(a_1) + h(a_2), exactly the sum of the two missing terms.

So M phi(w) >= [h(a_1) - h(a_1-1)] + [h(a_r) - h(a_r+1)] = lam* sum_{p=a_1}^{a_r} h(p) = lam* phi(w).

**Attainment.** For r = 2, k = 0 there is equality everywhere, so M phi = lam* phi. All off-diagonal entries of Delta^0 are +1 and each hop changes the parity of a_1+a_2. So psi(a,b) = (-1)^{a+b} sum_{p=a}^b sin(pi p/(n+2)) is an eigenvector of Delta in bidegree (0,3-n) with eigenvalue lam* = 2-2cos(pi/(n+2)) > 0.

## 3. Markings and the generator formula

Let k >= 1. A *marking* of a word chooses one site in each letter 1_a (a choices). Draw the word as a line of K = N+s-1 *cells*: for each edge of the path one cell, and for each marked site x one extra cell, inserted between the cells of the edges (x-1,x) and (x,x+1). Cells of edges in S are called *occupied*, cells of edges not in S are *walls*. So a letter X_c is a run of c-1 occupied cells; a letter 1_a is a run of a cells, one of which is its mark and the others occupied; consecutive letters are separated by one wall. Add virtual walls 0 and K+1. Let P (|P| = k) be the set of occupied cells.

For a function F of P put phi(w) = sum over markings of F(P), and phi_0(w) = product of the sizes of the 1-letters (F = 1). Write E for the mean over markings, so phi = phi_0 E F. For a letter L let y-, y+ be the walls next to it, and put w_e = 1 for occupied cells e of X-letters, w_e = 1/2 for those of 1-letters. Call a side of a letter *blocked* if it is an end of the line or is a wall between two 1-letters (a *contact*).

**Lemma 3.** Let F(P) = sum_{e in P} h(e), or F(P) = sum_{ {e,f} in P } G(e,f) with G symmetric, h and G arbitrary. Then (M phi)(w)/phi_0(w) = E[R] + B(w), where R is the sum over all occupied cells e and unblocked sides of its letter, with wall y, of

w_e (h(e) - h(y)), respectively w_e sum_{f in P, f≠e} (G(e,f) - G(y,f)),

and B(w) = (#contacts + sum over blocked sides of (size of the letter - 1)·w_L) · E F, with w_L = 1 for X-letters and 1/2 for 1-letters.

*Proof.* Split dg(w) among the walls: X_c gives c-1 to each side, 1_a gives (a-1)/2 to each side, and a wall between letters that are not XX gets 1 more. The blocked sides and the contacts give B(w) (there are no moves at a contact). At a wall y between X_c and X_d the c+d-2 moves exchange y with an occupied cell e of the two letters, so they contribute F(P) - F(P-e+y), as claimed.

At a wall between 1_a and X_b number the cells of the two letters 1..n, n = a+b, with wall y = a+1. Fix the other marks. F depends only on the two non-occupied cells; write F[x,y]. The contribution is

S = ((a+1)/2 + b-1) sum_{x<=a} F[x,a+1] - sum_{j<=a} sum_{j<x'<=n} F[j,x'].

The coefficients balance: a((a+1)/2+b-1) = sum_{j<=a}(n-j). In the linear case F[x,y] = const - h(x) - h(y), and collecting terms gives

S = a sum_{e=a+2}^{n} (h(e)-h(a+1)) + ((a-1)/2) sum_{j<=a}(h(j)-h(a+1)),

which is a times the claimed mean, since a given cell of 1_a is occupied in a-1 of the a markings. For pairs, the part with f outside the two letters is the linear case. For the part inside, let A = {1..a}, Y = {a+2..n}, G(A,Y) = sum over A×Y, G2 = sum over unordered pairs. Using F[x,y] = T - U(x) - U(y) + G(x,y), U(x) = sum_{f≠x} G(x,f), the coefficients in S are

* G(A,Y): a + (a-1)/2 - 1 = 3(a-1)/2;  G2(Y): 2a;  G2(A): a-2;
* sum_{f in Y}G(y,f): -a(b-2) - a(a-1)/2;  sum_{f in A}G(y,f): -(a-1)(b-1) - (a-1)(a-2)/2.

These are the coefficients of a times the claimed mean: a cell of A is occupied with probability (a-1)/a and a pair of cells of A with probability (a-2)/a. ∎

(`lemma.py` confirms the pair formula to rounding error with random symmetric G on 548 words.)

**Lemma 4 (one block).** Let u satisfy 2u(e)-u(e-1)-u(e+1) = lam u(e) for y- < e < y+, u >= 0 there, and let q = y+ - y- - 1 >= 1. Then sum_{y-<e<y+} (2u(e)-u(y-)-u(y+)) = lam sum_e u(e)(e-y-)(y+-e) >= lam q sum_e u(e).

*Proof.* u minus its chord is lam sum_f g(e,f)u(f) with g the Dirichlet Green function of the interval, and sum_e g(e,f) = (f-y-)(y+-f)/2. The values of the chord at e and at the reflected point add up to u(y-)+u(y+). Finally (e-y-)(y+-e) >= q. ∎

## 4. Case (B): s = 1, k >= 1

Here K = N. Take theta = pi/(N+1), h(p) = sin(theta p), F = sum_{e in P} h(e); then phi > 0 because k >= 1. The only blocked sides are the ends of the line, and h(0) = h(K+1) = 0. The surplus B(w) there is at least the sum of the missing terms w_e(h(e)-0), because E F >= E[h(e) 1_{e in P}] for each cell e and the number of occupied cells of a letter is (size - 1). So

(M phi)(w)/phi_0(w) >= E sum_{e in P} w_e (2h(e) - h(y-) - h(y+)).

* A letter X_c, c >= 2, has q = c-1 cells and gives >= lam* sum h(e) by Lemma 4.
* A letter 1_a, a >= 2, has q = a cells, each occupied with probability (a-1)/a. It gives >= (1/2)((a-1)/a) lam* a sum_{cells}h >= lam* ((a-1)/a) sum_{cells}h, since a >= 2. This is lam* E sum_{e occupied} h(e).

Hence M phi >= lam* phi. ∎

## 5. The pair function

Let s >= 2, k >= 2, K = N+s-1, theta = pi/(K+2) = pi/(N+s+1), lam = lam(theta), h(p) = sin(theta p) for 0 <= p <= K+2. Define for 0 <= e, f <= K+1

G(e,f) = h(min(e,f)) h(max(e,f)+1).

As theta(K+2) = pi, h(max+1) = sin(theta(K+1-max)). So for fixed f, G(.,f) is, on each of the sides e <= f and e >= f, a nonnegative solution of 2u(e)-u(e-1)-u(e+1) = lam u(e); G(0,f) = G(f,K+1) = 0; G > 0 on 1..K.

**Lemma 5 (pairs in one block).** Let 0 <= y-, y+ <= K+1, q = y+ - y- - 1 >= 2, and suppose q = 2, q = 3 or theta <= pi/8. Then

R_q := sum_{e≠f} [2G(e,f) - G(y-,f) - G(y+,f)] >= 2 lam sum_{e≠f} G(e,f),

both sums over ordered pairs of cells strictly between y- and y+.

*Proof.* Put L = y-, U = y+ + 1, and let the n = q+1 points L+1..U-1 be the interior points of [L,U] (in this proof n is this number). Pairs e < f correspond to pairs i = e, j = f+1 of interior points with j - i >= 2. Let S'(h) = sum_{j-i>=2} h(i)h(j), W = sum of h over the interior points. Counting terms,

sum_{e≠f}G = 2S'(h),  R_q = 4S'(h) - (n-2)[h(L)(W-h(L+1)) + h(U)(W-h(U-1))].

So the claim is Q(h) := R_q - 4 lam S'(h) >= 0. Let E = (n+1)/2 and use the centred coordinate i in [-E,E]. Write h = a cos(theta i) + b sin(theta i). Q is invariant under reflection, so Q(h) = a²P_e + b²P_o, with P_e = Q(cos theta i), P_o = Q(sin theta i). Here theta E <= pi/2 since U - L <= K+2. As h >= 0 at both ends, |b| sin(theta E) <= a A with A = cos(theta E) >= 0. So it suffices that P_e >= 0 and

(*) P_e + (A/sin theta E)² min(P_o, 0) >= 0

(if A = 0 then b = 0 and only P_e >= 0 is needed).

**n = 3.** With c = cos theta: P_e = 4c³-8c²+2c+2 = 2(1-c)(1+2c-2c²) >= 0 and P_o = 4 sin²theta (1-c) >= 0.

**n = 4.** Let x = theta/2, u = sin x, v = sin 3x, so lam = 4u².
P_e = 4(2cos x + cos 3x)[(1-lam)cos 3x - cos 5x], and the bracket is 8u² cos x cos 2x - 4u² cos 3x = 4u²(2 cos x cos 2x - cos 3x) = 4u² cos x >= 0.
P_o = 4v[-2u(1-cos 4x) + 4u²(2u+v)] = 16u²v[-4u cos²x + 2u + v] = 16u³v >= 0, using 1-cos4x = 8u²cos²x and v = 3u-4u³. (5x <= pi/2, so all the factors have the right sign.)

**n >= 5.** Now lam <= lam(pi/8) = 0.15224... For h = l + g with l linear and equal to h at ±E, a direct computation shows Q + 4 lam S' = R_q vanishes on linear functions, so

R_q(h) = sum_i c_i g(i) + 4S'(g),

where, with l(±E) = l±: c_i = (n+2)(l- + l+) - 12 l(i) for |i| < E-1, and c_i = 4[n(l- + l+)/2 - l(i) - l(i')] - (n-2) l(opposite end) for |i| = E-1, i' being the interior neighbour of i.

*Even part.* l = A, g(i) = cos(theta i) - A >= 0; c_i = 2(n-4)A, and c_i = 3(n-2)A at the two extreme points. Since -(second difference of g) = lam cos(theta i) >= lam A, g(i) >= lam A (E²-i²)/2. Also S'(h) = A²(n-1)(n-2)/2 + A sum_i g(i) nu_i + S'(g), with nu_i = n-3, and n-2 at the extreme points. Dropping 4(1-lam)S'(g) >= 0, and noting that 2(n-4) - 4 lam (n-3) > 0 for n >= 5, with sum_i (E²-i²)/2 = n(n+1)(n+2)/12:

P_e >= lam A² Phi_n,  Phi_n = (n-2){ (n(n+5)/12)[2(n-4) - 4 lam (n-3)] + n(1-4 lam) + 2 } > 0.

*Odd part.* l(i) = delta i, delta = sin(theta E)/E, g(i) = sin(theta i) - delta i, an odd function, >= 0 for i > 0. For i > 0, sin(theta i) <= theta i <= (pi/2) delta i (as sin x >= 2x/pi on [0,pi/2]), so by the maximum principle g(i) <= (pi/2) lam delta w(i), w(i) = i(E²-i²)/6 (minus the second difference of w is i). Here c_i = -12 delta i, and at i = E-1: c_i = delta (n-2)(n-7)/2 (opposite sign at i = -(E-1)). Because sum g = 0 and |sum g(i)g(i+1)| <= sum g², 4S'(g) >= -6 sum g². Finally -4 lam S'(h) = 2 lam [sum h² + 2 sum h(i)h(i+1)]. After cancelling, for even n, the central product h(-1/2)h(1/2) against squares, all terms are nonnegative and increasing in |h(i)| >= delta|i|, so this is >= the value for delta i, i.e. >= lam delta² (n²-1)(n-2)/2 >= 0. Therefore P_o/(lam delta²) is at least

(n²-1)(n-2)/2 - 6 pi sum_{|i|<E-1} i w(i) - (pi/2) w(E-1)(n-2) max(7-n,0) - (3/2) pi² lam sum_i w(i)².

*n >= 7.* Drop the first term, and extend the second to all i. With sum i²(E²-i²) <= 4E⁵/15, sum i²(E²-i²)² <= 16E⁷/105 and lam E² <= theta²E² <= pi²/4, P_o >= -lam delta² E⁵ (4pi/15 + pi⁴/630) >= -lam delta² E⁵ (0.838 + 0.155). So (A/sin theta E)² P_o >= -lam A² E³, because delta E = sin theta E. And Phi_n >= E³: for n >= 7, 2(n-4)-4lam(n-3) >= 1.391n - 6.173 >= 0.509n, so Phi_n >= 0.0424 n²(n-2)(n+5), which is at least 124 > 64 = E³ at n = 7, and n²(n-2)(n+5)/(n+1)³ is increasing.

*n = 5, 6.* The displayed bound divided by E² is checked against Phi_n directly: with lam <= lam(pi/8) it is >= -5.62 against Phi_5 >= 21.6 (E = 3, w = 5/3, 4/3, 0), and >= -13.62 against Phi_6 >= 65.1 (E = 7/2); `verify.py`, part 3, prints these numbers. Hence (*) holds. ∎

**Proposition 6.** Let s >= 2, k >= 2, theta = pi/(N+s+1) and theta <= pi/8. For phi_G = sum over markings of sum_{ {e,f} in P } G(e,f) > 0,

M phi_G(w) >= (2 lam(theta) + #contacts(w)) phi_G(w).

*Proof.* Use Lemma 3. At a blocked side with wall y we have G(y,f) >= 0 (and = 0 at the ends of the line), and sum_{f≠e} G(e,f) <= F(P) for each occupied e. So the surplus of the blocked side dominates the missing terms w_e sum_f (G(e,f)-G(y,f)). Hence (M phi_G)/phi_0 >= #contacts·E F + E sum_{e≠f in P} w_e[2G(e,f)-G(y-,f)-G(y+,f)], and it remains to see that the last sum is >= lam E sum_{e≠f in P} G(e,f) = 2 lam E F.

* f in another letter than e: G(.,f) is a nonnegative solution of the recursion on [y-,y+], and Lemma 4 applies exactly as in case (B). (Marks of different letters are independent.)
* e, f in the same letter X_c: Lemma 5 with q = c-1 gives the factor 2 lam >= lam.
* e, f in the same letter 1_a, a >= 3: each pair of cells is occupied with probability (a-2)/a. With w_e = 1/2, Lemma 5 with q = a gives (1/2)·2 lam = lam. ∎

## 6. Case (C'): s >= 2, k >= 2

A word without contacts has at least one X between consecutive 1-letters: m = N-k-s >= s-1, i.e. 2s+k <= N+1.

**(i) 2s+k >= N+2.** Every word has a contact. By Lemma 3 with F = 1 (all differences vanish), M phi_0 >= phi_0, and 1 >= lam* since N >= 2.

**(ii) 2s+k <= N+1.** Then N >= 5 and N+s+1 >= 8, so Proposition 6 applies; s <= (N-1)/2. Put mu = 2 lam(pi/(N+s+1)). As sin(tx) >= t sin x for 0 <= t <= 1,

mu >= 2((N+1)/(N+s+1))² lam*.

* If s <= N/3, then (N+1)/(N+s+1) >= 3/4 and mu >= (9/8) lam*. Done with phi_G.
* If s > N/3: here (N+1)/(N+s+1) > 2/3, so mu > (8/9) lam*. Let eps = 1/(4N) and Psi = phi_G on words with a contact, Psi = (1+eps) phi_G on words without contact.

  *Words w with a contact.* dg(w) <= 2k+2s = 2r <= 2N, and M phi_G >= 0 gives sum_{moves} phi_G(w') <= dg(w) phi_G(w). So M Psi(w) >= (1+mu) phi_G(w) - eps·2N phi_G(w) >= phi_G(w)/2 >= lam* Psi(w), since lam* <= 2-2cos(pi/6) < 1/2.

  *Words w without contact.* There are s-1 gaps between consecutive 1-letters and at most N-2-s < 2(s-1) letters X. So some gap is a single X_c: w contains 1_a X_c 1_b. The moves 1_aX_c -> X_j 1_{a+c-j}, 1 <= j <= a, lead to words w_j with a contact. The markings of w with the mark of 1_a in cell x have the same set P as the marking of w_x (j = x) with the mark in the cell a+1 (local numbering), so sum_j phi_G(w_j) >= phi_G(w). Hence
  M Psi(w) >= (1+eps) mu phi_G(w) + eps phi_G(w), and this is >= lam*(1+eps) phi_G(w) = lam* Psi(w) as soon as eps/(1+eps) = 1/(4N+1) >= lam*/9. That holds because lam* <= pi²/(N+1)² and 9(N+1)² >= pi²(4N+1) for N >= 5.

So Delta >= lam* in all the sectors needed, and with Section 2 the theorem is proved. ∎

## 7. Computer checks

They support the argument; the only place where the proof uses numbers from them is n = 5, 6 in Lemma 5.

* `cand.py`: the rule of Lemma 1 equals |Delta| computed from the matrices of d, for all sectors with 2 <= n <= 6.
* `lemma.py`: Lemma 5 for all blocks with K < 60 (smallest ratio R_q/(lam·sum G): 2.50 for q = 2, 4.005 for q >= 3; needed: 2), and Lemma 3 with random G.
* `verify.py 11`: M phi >= lam* phi for the actual functions phi of cases (A), (B), (C') in every sector used, N <= 11 (n <= 10), and all the intermediate bounds in Lemma 5.
* `check_statement.py`: literal transcription of the definitions in `draft.lean`; gap and bidegree agree with Table 1 for n <= 5.
* `comp.py`, `spectra.py`: direct spectra for small n; the minima agree with Table 1 of the paper.
* `lp.py`, `lp2.py`, `cand2.py`, `pair.py`: exploratory scripts that led to the functions above.

## 8. What was not checked

* No Lean proof. `draft.lean` contains the formal statement only; it compiles.
* Prior art: two web searches and a local tracker lookup found no proof. GitHub search was refused (rate limit), and Zenodo, the Palomar registry and the citation service were not reachable, so novelty is not certain. An open-problem page (emergentmind.com) was seen only as a search extract.

## References

1. A. Schmidhuber, M. Reilly, P. Zanardi, S. Lloyd, A. Lauda, A quantum algorithm for Khovanov homology, arXiv:2501.12378v2 (Section 6.4, Proposition 19, Conjecture 20, Table 1).
