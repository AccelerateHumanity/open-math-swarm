# Unimodality of the binary numerator num_B(n,x)

**Source.** E. Chen, K. Ono, J. Zhang, *Reciprocals of Partition Polynomials*, arXiv:2605.21718v2, Conjecture 6
("For n > 5, the binary numerator num_B(n,x) is unimodal"). In the original paper, C. Ballantine, G. Beck, B. Feigon,
K. Maurischat, *Reciprocals of Subsum Polynomials*, arXiv:2605.10512v2, it is Conjecture 6 for n >= 2.

**Verdict.** Proved, for every n >= 0. The Lean file `solution.lean` was accepted by the checker
(id `own_arXiv_2605_21718_Conjecture_6_1ca2d6c8`, axioms propext, Classical.choice, Quot.sound).
The log-concavity for n >= 6 (Conjecture 7 of 2605.10512v2) is **not** proved here.

## Definitions

B(n) is the set of partitions of n into powers of 2, m_λ(i) the multiplicity of i in λ, and
h_λ = ∏_{i=2^k} (1+x^i)^{⌊n/i⌋-m_λ(i)}. G_B(n,x) is the gcd of the h_λ (λ in B(n)), and
num_B(n,x) = G_B(n,x)^{-1} ∑_λ h_λ. A sequence is unimodal if it weakly increases up to some point and then
weakly decreases.

**G_B = 1.** Let q be a prime of Z[x] dividing all h_λ. From λ = (1^n), q divides 1+x^{2^a} for some a >= 1 with 2^a <= n.
From λ = ⌊n/2^a⌋ copies of 2^a completed by ones, q divides 1+x^{2^b} for some b ≠ a. If a < b, then 1+x^{2^a} divides
x^{2^b}-1, so q | 2 (likewise for b < a); then q is a constant dividing the monic polynomial 1+x^{2^a}, contradiction.

## Notation and recursion

"f <= g" for polynomials means coefficientwise. L(l) = 2^{v+1}, where 2^v is the exact power of 2 dividing l.
J_n = 1+x+...+x^{n-1}. A_l(x) = J_{L(l)}(x^2) = ∏_{j<=v}(1+x^{2^{j+1}}).

Removing one part 1, or halving all parts when there is no part 1, gives num_B(2m) = num_B(2m+1) =: N_m with N_0 = 1 and

    N_m = A_m N_{m-1} + (1+x)^{2m} N_{⌊m/2⌋}(x^2).                                            (1)

N_m is palindromic of degree 2c_m, where c_m = m + 2c_{⌊m/2⌋}. Unrolling (1):

    N_m = ∑_{a=0}^m τ_a,   τ_a = (1+x)^{2a} N_{⌊a/2⌋}(x^2) ∏_{l=a+1}^m A_l(x).                  (2)

All τ_a are palindromic with the same centre c_m.

## Step 1: most terms are unimodal

Let SU be the set of palindromic unimodal polynomials with nonnegative coefficients, that is, nonnegative combinations of
centred intervals x^s J_n. SU is closed under products. Since (1+x)J_n(x^2) = J_{2n}(x),

* (1+x)F(x^2) is in SU for F in SU,
* (1+x)A_l(x) = J_{2L(l)}(x) is in SU.

So if N_{⌊a/2⌋} is in SU and 2a >= 1+(m-a), that is 3a >= m+1, then τ_a is in SU: use one factor 1+x for N_{⌊a/2⌋}(x^2)
and one for each of the m-a factors A_l. Only the terms with a <= ⌊m/3⌋ can fail; call their sum Bad.

## Step 2: domination of all terms

    N_{⌊a/2⌋}(x^2) ∏_{a<l<=m} A_l(x) <= (1+x^2)^{m-a} N_{⌊m/2⌋}(x^2).                         (3)

By induction on m this needs N_{⌊(l-1)/2⌋}(x^2) A_l(x) <= (1+x^2) N_{⌊l/2⌋}(x^2). For l odd this is an equality.
For l = 2r, A_{2r}(x) = (1+x^2)A_r(x^2), and N_r >= A_r N_{r-1} by (1).

With the telescoping identity (for t <= m+1)

    2x ∑_{a<t} (1+x)^{2a}(1+x^2)^{m-a} + (1+x^2)^{m+1} = (1+x)^{2t}(1+x^2)^{m+1-t}

and F := N_{⌊m/2⌋}, a_1 := ⌊m/3⌋+1, G := (1+x)^{2a_1}(1+x^2)^{m+1-a_1}, this gives

    2x Bad <= G·F(x^2),      2x N_m <= (1+x)^{2m+2} F(x^2).                                    (4)

## Step 3: the induction

Write R_j = 2^{⌊j/2⌋}. Claim, for all m:

* (U) N_m is in SU;
* (S) if m >= 22, then N_m[k-1] <= R_m (N_m[k] - N_m[k-1]) for 1 <= k <= c_m.

For m <= 51 both are a finite exact computation (done in the kernel of Lean, and in `check.py`). Let m >= 52 and assume
the claim for smaller indices. Put F = N_{⌊m/2⌋}, with centre C = c_{⌊m/2⌋}, so c_m = m+2C, and
δ_s = F[s]-F[s-1] >= 0 for 0 <= s <= C. Then F = ∑_{s<=C} δ_s x^s J_{2C+1-2s}, and (S) for ⌊m/2⌋ >= 26 reads

    ∑_{i<s} δ_i = F[s-1] <= R_{⌊m/2⌋} δ_s   (1 <= s <= C).                                     (5)

Let U = τ_m = (1+x)^{2m}F(x^2), H = R_m G + (1+x)^{2m+2}, and b(p) = [x^p](1-x)(1+x)^{2m} = C(2m,p)-C(2m,p-1).
Since N_m = U + Bad + (terms in SU), the claim (S), hence (U), for m follows from

    [x^k] H·F(x^2) <= 2R_m (U[k]-U[k-1])   (1 <= k <= c_m),                                   (6)

because by (4) the left side is at least 2(R_m Bad[k-1] + N_m[k-1]), and N_m[k]-N_m[k-1] >= U[k]-U[k-1]-Bad[k-1].
If (S) holds, the differences are nonnegative, since N_m[k-1] >= 0.

Expand both sides of (6) by the intervals of F. With p = k-2s, n = 2C+1-2s and E_n = J_n(x^2), the interval s contributes
δ_s [x^p](H E_n) on the left and 2R_m δ_s u_s on the right, where

    u_s = [x^p](1-x)(1+x)^{2m}E_n = C(2m-1,p) - C(2m-1,p-2n),   p <= m+n-1

(terms with p < 0 are zero). By symmetry and unimodality of binomial coefficients, u_s >= 0, and u_s >= b(p) if p <= m.

Three facts about the kernel, for all n:

* (K1) [x^p](H E_n) <= 2R_m b(p) for 0 <= p <= m;
* (K2) [x^p](H E_n) <= H(1) for all p;
* (K3) (1+R_{⌊m/2⌋}) H(1) <= 2R_m b(p) for p = m-1, m.

*(6) follows.* If k <= m, every s has p <= m, so (K1) is enough. If k > m, let t = ⌈(k-m)/2⌉; then 1 <= t <= C and
k-2t is m-1 or m. For s > t use (K1). For s <= t use (K2) and (5): the total on the left is at most
H(1)(∑_{s<t}δ_s + δ_t) <= H(1)(1+R_{⌊m/2⌋})δ_t <= 2R_m b(k-2t)δ_t <= 2R_m δ_t u_t by (K3).

## Step 4: the kernel facts (m >= 52)

(K2) holds because the coefficients of E_n are 0 or 1.

*Lower bounds for b.* (2m+1)b(p) = (2m+1-2p)C(2m+1,p) >= C(2m+1,p) for p <= m. For p = m, m-1, m-2 one has
(m+1)b(p) >= C(2m,m) (direct from the ratios of consecutive binomials), hence m(m+1)b(p) >= 4^m for m >= 4.

*(K1).* It is enough to show (i) [x^p](G E_n) <= b(p), and (ii) [x^p]((1+x)^{2m+2}E_n) <= R_m b(p), for p <= m.

(ii) (1+x)^{2m+2}E_n = (1+x)^{2m+1}J_{2n}, so the coefficient is at most ∑_{i<=p}C(2m+1,i) <= (m+1)C(2m+1,p)
<= (m+1)(2m+1)b(p) <= 2^{⌊m/2⌋}b(p).

(i) holds for all m >= 14, by induction m -> m+3. The cases m = 14, 15, 16 are finite checks (n <= 9 is enough, as p <= 16).
Under m -> m+3, G is multiplied by (1+x)^2(1+x^2)^2 and (1-x)(1+x)^{2m} by (1+x)^6, and
(1+x)^6-(1+x)^2(1+x^2)^2 = (1+x)^2(4x+4x^2+4x^3) >= 0. So the inequality passes to m+3 for the indices p <= m. For
p = m+1, m+2, m+3, writing m' = m+3: the left side is at most G(1) = 2^{m'+1+a_1(m')}, while b(p) >= 4^{m'}/(m'(m'+1)), and
m'(m'+1) <= 2^{m'-⌊m'/3⌋-2} for m' >= 17.

*(K3).* H(1) = 2^{⌊m/2⌋+m+⌊m/3⌋+2} + 4·4^m <= (33/8)4^m, and 1+R_{⌊m/2⌋} <= (9/8)2^q with q = ⌊⌊m/2⌋/2⌋. Together with
b(p) >= 4^m/(m(m+1)) it is enough that 5m(m+1) <= 2·2^{⌊m/2⌋-q}, which holds for m >= 52 (put t = ⌊m/2⌋-q >= 13, m <= 4t+1). ∎

## Verification

* `solution.lean`: complete formal proof. Its statement uses Mathlib's `Nat.Partition`, the gcd normalisation of the paper and
  the range n > 5. The lemmas `numB_eq` and `N_unimodal` inside give all n.
* `check.py M`: compares recursion (1) with the definition for n <= 25, and tests unimodality, (S) and the kernel
  inequalities for m <= M with exact integers. Run to M = 110. The failures it prints are only for small m, outside the
  ranges used: (S) for m <= 21, (i) for m <= 7, (K3) (in a sharper form) for m <= 29.

## Already settled (found after this proof was finished)

The unimodality of num_B(n, x) was proved earlier, in Lean 4, for every n >= 2 in H. Nomura and contributors, https://github.com/porarrirr/bbfm7-research (BBFM/Binary/AllUnimodal.lean, theorem binary_numerator_unimodal, n >= 2; state of 7 December 2026), with the paper "Log-concavity of binary-partition numerators" in the same repository.
That repository also reports a Lean proof of the stronger log-concavity for every n >= 6. We compared the statement and the
definition of `numB` and found no `sorry` or axiom by text search in its folder BBFM; we did not rebuild it.
A further claim: Zenodo record 24808548, "Coefficient shape in reciprocal subsum polynomials" (seen only as a search extract; also claims unimodality for every N >= 2).
**Credit for settling the conjecture belongs to them.** The proof here was found independently. The remark below that
searches found no proof is superseded by this section.

## Prior art and what was not checked

The source papers leave the statement open. The authors' Lean repository (AxiomMath/PartitionPolynomial) covers Conjectures
2, 5, 7, 8, 9, 10 only. Web and GitHub searches found no proof. VibeMathed lists the family of conjectures as "partial", which
agrees with the six results of the paper, but its page could not be opened. Zenodo, the Palomar registry and Semantic Scholar
were not reachable, and the entry of "aim/rj" was seen only as a file name.

## References

1. E. Chen, K. Ono, J. Zhang, Reciprocals of Partition Polynomials, arXiv:2605.21718.
2. C. Ballantine, G. Beck, B. Feigon, K. Maurischat, Reciprocals of Subsum Polynomials, arXiv:2605.10512.
