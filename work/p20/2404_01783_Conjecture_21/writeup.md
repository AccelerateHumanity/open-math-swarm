# Conjecture 21 of arXiv:2404.01783 (excedances over even and odd permutations)

**Source.** U. Shankar, *Synchronicity of descent and excedance enumerators in the alternating subgroup*, arXiv:2404.01783, Section 4; Discrete Math. 348 (2025) 114521.

**Statement as printed.** Let P_{n,k}, Q_{n,k} be the numbers of even and odd permutations in S_n with k excedances (i with pi(i) > i). Then sum_k P_{n,k} t^k and sum_k Q_{n,k} t^k are real-rooted for n >= 5.

**Verdict: already solved.** False at n = 5, true for all n >= 6. Neither half is claimed as new here.

* n >= 6: **Hongyue Tang and Lily Li Liu**, *Real zeros of w-polynomials: cycles and complete cutsets*, arXiv:2611.00912 (31 Oct 2026), Lemma 3.6. We read Sections 2 and 3 and checked the argument.
* n = 5 failure: according to search extracts, stated in a preprint of D. Bhattacharjee (*Parity Families of Lattice Paths ...*, Nov 2026, Preprints.org / Zenodo 24169702). An extract of a table in "another preprint" says "for n >= 6 first proved by Tang and Liu". We could not open these texts. Extracts also indicate that Shankar's 2024 seminar slides state the conjecture for n > 5.

## How the known result gives the conjecture

Let A_n(t) = sum_{pi in S_n} t^{exc pi} (Eulerian polynomial, constant term 1). By Mantaci, sum sgn(pi) t^{exc pi} = (1-t)^{n-1}. Hence the two polynomials are (A_n(t) +- (1-t)^{n-1})/2.

Tang and Liu put R_1 = 1, R_{n+1} = y R_n + (y^2-1)/2 R_n' and show A_n(t) = (1-t)^{n-1} R_n((1+t)/(1-t)). Their Lemma 3.6: for n >= 6, R_n - 1 and R_n + 1 each have n-1 distinct zeros r_j in [-1,1]. So
A_n(t) +- (1-t)^{n-1} = a prod_j ((1-r_j) + (1+r_j) t), which is real-rooted. (Their paper is about chromatic polynomials of cycles and does not mention excedances. The step through Mantaci's theorem is one line.)

At n = 5 the even polynomial is 1+11t+36t^2+11t^3+t^4. With u = t+1/t it is t^2(u^2+11u+34), discriminant -15, so it has no real zero. The odd polynomial at n = 5 is 15t(1+t)^2, real-rooted.

## A second proof for n >= 6 (formalized in Lean)

Found before we located the paper of Tang and Liu. The reformulation is the same, the argument differs (explicit test points instead of induction on n).

**Reduction.** Suppose there are 0 < x_2 < ... < x_{floor((n+1)/2)} < 1 with
(-1)^{k-1} A_n(-x_k) > (1+x_k)^{n-1}. (*)
A_n is palindromic, so (*) also holds at the points 1/x_{n+1-k}, giving test points for k = 2,...,n-1. For f = A_n +- (1-t)^{n-1} the signs at -x_2, -x_3, ... alternate, starting with minus, and f(0) >= 0. This gives n-2 distinct real zeros. As deg f <= n-1, at most one zero is left, and it is real.

Put p = n+1 and S(x) = sum_{j>=0} (j+1)^n (-x)^j = A_n(-x)/(1+x)^{n+1}. Let n >= 45.

**Case 4k^2 <= p.** Take x = ((k-1)/(k+1))^{n/2} and r = (1-1/k^2)^{n/2} <= e^{-3/2} < 1/4. With M = k^n x^{k-1} the modulus of the k-th term, Bernoulli gives that the terms at distance i from it are at most M r^i. The first term is 1 <= M r, so M >= 4. Hence (-1)^{k-1} S >= M(1 - 2r/(1-r)) >= M/3 > 1, which implies (*).

**Case 4k^2 > p, 2k <= p.** Take theta = (k pi - pi/6)/p and x = exp(-pi cot theta). Lipschitz's formula sum_{d in Z} (z+d)^{-p} = ((-2 pi i)^p/n!) sum_m m^n e^{2 pi i m z} at z = 1/2 + (i/2) cot theta gives
sum_m m^n (-x)^m = n! (sin theta/pi)^p (2 cos(p theta) + T).
Here |T| <= 2 sum_{m>=1} (1+4m(m+1) sin^2 theta)^{-p/2} <= 1/(p sin^2 theta) <= 144/121, by Bernoulli and sin theta >= 2 theta/pi. Also (-1)^k 2cos(p theta) = sqrt 3. From cot theta < 1/theta we get pi^2/sin^2 theta = pi^2 + pi^2 cot^2 theta <= (576/121)p + pi^2 <= 5p, and (2 n!)^2 >= (5p)^p for n >= 45 by induction. So (-1)^k sum_m m^n(-x)^m > (1/2) n! (sin theta/pi)^p >= 1/4 >= x/(1+x)^2, which is (*).

**Order of the points.** Within each case x_k increases with k. At the junction, x_k <= e^{-n/k} (as log((k+1)/(k-1)) >= 2/k), while pi cot theta_{k+1} < p/(k+5/6) <= n/k.

**6 <= n <= 44.** Explicit rational x_k, checked exactly (`gen.py`, and again by the Lean kernel).

## Verification

* `solution.lean`: accepted by the checker (standard axioms only), id `own_arXiv_2404_01783_Conjecture_21_correct_8f45083f`. Its `Statement` is the corrected range n >= 6; it also proves that the printed range fails.
* `printed_disproof.lean`: accepted, mode disproof, id `own_arXiv_2404_01783_Conjecture_21_as_prin_a642b33a`. Its `Statement` is the printed one, n >= 5.
* Two earlier ids (`..._c90d681a`, `..._b6306b72`) are the same proofs without the credit to Tang and Liu in the comments, and are superseded.
* `check.py`: brute force over S_n for n <= 8 against Mantaci's formula and the Eulerian recurrence, sign conditions at the test points, and the inequalities above in floating point for 15 <= n < 400.

## Not checked

Zenodo, Preprints.org, Semantic Scholar and the Palomar registry could not be opened, and several GitHub queries failed on rate limits. There may be earlier or further proofs.
