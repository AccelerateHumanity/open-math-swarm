# Heil-Yu, l^1-Bounded Sets (arXiv:2307.05536v1), Conjectures 4.13 and 3.15

**Verdict.** Conjecture 4.13 is true, and it was **already proved** before this work, by
E. Hou and Principia Math (reference [2]). Conjecture 3.15 is also true; [2] does not mention
it, and it follows by a short uniform boundedness argument (section 2). Both are proved in Lean 4
in `solution.lean` (accepted as `own_arXiv_2307_05536_Conjecture_4_13_ca54e3d9`, standard
axioms only), by an independent and longer counting argument (section 3) found before [2] was seen.

## Statement
H is a separable infinite-dimensional complex Hilbert space; a Riesz basis is the image of an
orthonormal basis under a bounded invertible operator; ||x||_{1,E} = sum_n |<x,e_n>|. M is
l^1-bounded if sup_{x in M} ||x||_{1,E} < infinity for some Riesz basis E; H_E = {x : ||x||_{1,E} < infinity}.

* **4.13**: there are l^1-bounded M, N with M u N not l^1-bounded, and likewise for M + N.
* **3.15**: there are Riesz bases E, R such that no Riesz basis G has H_E u H_R in H_G (equivalently
  H_E + H_R in H_G). Containment is the reading of Section 3.5 and Theorem 3.14 of the paper. It
  gives the literal reading too: H_E u H_R and H_E + H_R are then not equal to any H_G.

## 1. The known proof of 4.13 ([2], rechecked here)
Let e_j, f_k be the standard and Fourier bases of C^d, F the unitary Fourier transform.
|g_i| <= d^{-1/2} ||Fg||_1 gives ||g||_1 ||Fg||_1 >= d^{1/2} ||g||^2, so
||g||_1 + ||F*g||_1 >= 2 d^{1/4} ||g||. For a frame (g_m) of C^d with bounds A <= B, average over both bases:

  2 max_{x = e_j, f_k} sum_m |<x,g_m>| >= (1/d) sum_m (||g_m||_1 + ||F*g_m||_1)
     >= 2 d^{-3/4} sum_m ||g_m|| >= 2 d^{-3/4} (A d / B^{1/2}),

because sum ||g_m||^2 >= A d and ||g_m|| <= B^{1/2}. So the maximum is at least (A/B^{1/2}) d^{1/4}.
In the direct sum of C^{4^k}, let M be the union of the standard bases and N that of the Fourier bases. Both are
orthonormal bases, so l^1-bounded. Projecting a frame of H to a block keeps its bounds, so
M u N is not l^1-bounded, nor l^1-frame-bounded. Sums: use M u {0} and N u {0} (Lemma 4.11).

## 2. Conjecture 3.15
Let M = {b_n}, N = {T b_n}, T bounded invertible, with M u N not l^1-bounded (for example section 1).
Put E = {b_n} and R = {(T*)^{-1} b_n}. For c in l^1 let Jc = sum c_n b_n. Then <Jc, b_n> = c_n and
<TJc, (T*)^{-1} b_n> = c_n, so Jc is in H_E and TJc is in H_R. Suppose H_E u H_R is in H_G.
For V = I and V = T, the functionals c -> sum_{n in F} s_n <G_n, VJc> on l^1 (F finite, |s_n| <= 1) are
bounded pointwise by ||VJc||_{1,G} < infinity. By Banach-Steinhaus they are uniformly bounded by some C.
Taking c = delta_k and optimal s_n gives ||V b_k||_{1,G} <= C for all k. So M u N is l^1-bounded, a
contradiction. For sums note that 0 lies in both spaces.

## 3. The independent proof formalized in Lean
*Finite lemma.* For every K >= 1 there are d, a d x d sign matrix w and L > 0 with ||w|| <= L such that no
real rows a_1,...,a_d in l^1 satisfy (i) ||a_i||_1 <= K, (ii) ||sum_i w_ij a_i||_1 <= K L for all j,
(iii) |x|^2 <= K^2 ||sum_i x_i a_i||_2^2 for all real x.

Proof. Take m = 1024 K^4 t with t large, d = m^2, L^2 = 2 m^3.
1. The mean over all sign matrices of ||w^T w||_HS^2 is at most 2 d^3, so at least half of them have
   ||w^T w||_HS^2 <= 4 d^3 = L^4, hence ||w|| <= L.
2. Suppose each such w has rows as above. Put tau = 1/(128 K^3 m). Round the entries of a_i/tau and of
   (sum_i w_ij a_i)/(tau L) towards zero. The integers have total absolute value at most
   N = 2dK/tau = 256 K^4 m^3. After a permutation of the coordinates their support lies in {0,...,N-1}.
   So there are at most (6dN)^N = (1536 K^4 m^5)^N <= 2^{tN} = 2^{d^2/4} codes.
3. If w, v have the same code, then rounding errors satisfy (y - y')^2 <= tau |y| (or tau L |y|), and
   sum_i (w-v)_ij a^w_i = (B^w_j - B') - (B^v_j - B') + sum_i v_ij (a^v_i - a') - sum_i v_ij (a^w_i - a')
   (B_j = sum_i w_ij a_i, primes denote the common rounded values). With (iii) this gives
   ||w-v||_HS^2 <= 16 d tau K^3 L^2 = d^2/4, so w and v differ in at most d^2/16 entries.
4. With q = d^2/16, a Hamming ball of radius q has at most (9/8)^{16q} 8^q <= 2^{7q} points.
   So 2^{16q} <= 2 * 2^{4q} * 2^{7q}, false for q >= 1.

*Assembly.* For K_n = 4^{n+2} take (d_n, w_n, L_n), split an orthonormal basis b into blocks of sizes d_n and
let T = I - sum_n 2^{-n-2} S_n, S_n = w_n/L_n on block n. The sum has norm at most 1/2, so T is invertible.
If a Riesz basis G bounded {b_i} u {T b_i} in l^1, the real and imaginary parts of <b_i, G_k> on a block with n
large would contradict the finite lemma.

## Verification and uncertainty
* Lean checks the statements of 4.13 (unions and sums) and 3.15 (containment, unions and sums).
* The Lean statement quantifies over H in `Type`; all separable infinite-dimensional complex Hilbert spaces are isometric.
* No numerical experiments were run; the constants are checked by Lean.
* The proof in section 1 was rechecked by hand and is not the one in the Lean file.
* No earlier treatment of 3.15 was found, but the search was incomplete: Zenodo, Palomar, Semantic Scholar and
  arXiv pages could not be opened and most GitHub issue searches were rate limited. No priority is claimed.

## References
1. C. Heil, P.-T. Yu, l^1-Bounded Sets, arXiv:2307.05536v1 (2023).
2. E. Hou and Principia Math, draft preprint on the l^1-boundedness conjectures of Heil and Yu, dated 31 August 2026,
   github.com/antoshashakov/Principia-Math-Solutions, mathdb/359102/preprint (commit 673e6f4, 11 September 2026).
   Theorem 1.3 there settles Conjectures 4.10 and 4.13. An earlier note in the same folder
   (literature audit dated 19 August 2026) refutes the positive form of 4.10.
