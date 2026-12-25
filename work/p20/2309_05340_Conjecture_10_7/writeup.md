> **Already settled elsewhere** (found in a second search; this replaces any statement below that no earlier solution is known).
> Conjecture 10.7 is the subject of 'Nilpotency bounds for somewhere-to-below shuffle commutators at every Hecke parameter', Zenodo record 24859603, Dec 2026, a companion of record 24859684; its abstract says that the vanishing holds for every parameter because the underlying identity is polynomial, so it very probably proves the conjecture. Only search extracts were seen; Zenodo is blocked here, so the proof was not checked. The argument in this folder was found independently, but must not be presented as the first.

# Conjecture 10.7 of arXiv:2309.05340 (Hecke algebra version of commutator nilpotency)

**Source.** D. Grinberg, *Commutator nilpotency for somewhere-to-below shuffles*, arXiv:2309.05340v2, Conjecture 10.7.

**Verdict.** The conjecture is true, for every commutative ring k and every q in k (q = 0 included).
The full proof is formalized in `solution.lean`; the checker answered PASS, id
`own_arXiv_2309_05340_Conjecture_10_7_0538d709`, axioms propext, Classical.choice, Quot.sound only.

## Statement

H = H_q(S_n) has k-basis (T_w), with T_u T_v = T_{uv} when lengths add, and (T_s - q)(T_s + 1) = 0 for
simple transpositions s. Put t_l = sum_{w=l}^{n} T_{cyc(l,l+1,...,w)}. Then

1. [t_i, t_j]^(j-i+1) = 0 for 1 <= i <= j <= n (Corollary 9.11 for H);
2. [t_i, t_j]^(ceil((n-j)/2)+1) = 0 for all i, j in [n] (Corollary 8.18 for H).

The paper refers to Mathas' book for the definition of H. With the opposite convention for multiplying
permutations one gets the opposite algebra with the same t_l; commutators only change sign, so the
statement does not depend on the convention.

## Notation and basic facts

T_i = T_{s_i} for 1 <= i <= n-1. They satisfy T_i^2 = (q-1)T_i + q, the braid relations, and T_iT_j = T_jT_i for
|i-j| > 1. Since cyc(l,...,w) = s_l s_{l+1} ... s_{w-1} is reduced, t_n = 1 and

(1) t_i = 1 + T_i t_{i+1} for i < n.

By (1), t_j is a polynomial in T_j, ..., T_{n-1}, so T_i commutes with t_j if i + 1 < j. No step divides by q.
P(a,b) denotes T_a T_{a+1} ... T_{b-1} (and 1 if a = b). We use repeatedly: (T-q)(T+1) = 0 for each generator T.

**Lemma A.** T_i t_{i+1} t_i = q t_{i+1} t_i for i < n. (By (1) this is the paper's (75), q t_{i+1} t_i = (t_i - 1) t_i.)

*Proof.* Downward induction. For i = n-1 it is T(1+T) = q(1+T). For i <= n-2 write x = T_i, y = T_{i+1}, c = t_{i+2}, b = t_{i+1} = 1 + yc.
As xc = cx, b t_i = b + (1+yc)xb = (1+x)b + yx(cb). The first term is fixed as claimed: x(1+x) = q(1+x).
By induction y(cb) = q cb, so x yx (cb) = yxy (cb) = q yx(cb). QED

**Lemma B.** For i <= n-2: [t_i, t_{i+1}] = (T_iT_{i+1} - T_{i+1}T_i) t_{i+2}t_{i+1} = (q - T_{i+1}) T_i t_{i+2} t_{i+1}.

*Proof.* Same notation. [t_i,b] = xbb - bxb, bb = b + ycb, bxb = xb + yxcb; subtract. The second form uses Lemma A: y(cb) = q cb. QED

**Lemma C.** For i < j <= n: [t_i,t_j] = P(i,j-1) [t_{j-1},t_j].

*Proof.* If i+1 < j then T_i commutes with t_j, so [t_i,t_j] = [T_i t_{i+1}, t_j] = T_i[t_{i+1},t_j]. Iterate. QED

Both claims are trivial if i = j, and if i = n or j = n (as t_n = 1). In claim 2 the case i > j follows from the case
i < j (exchange i and j; the exponent for (j,i) is not larger). So let i < j < n from now on.

## Claim 1

Fix J = j-1, so J+1 < n, and write s = T_{J-1} (when J >= 2), x = T_J, y = T_{J+1}, a = t_J, b = t_{J+1}, c = t_{J+2},
C = [a,b]. Let **K = { w in H : x b w = q b w }**, a right ideal. (It replaces the right ideal t_{j-1}H used in the paper for q = 1.)

**Lemma D.** (i) aH is contained in K. (ii) C is in K. (iii) CK = 0.
(iv) For w in K: s C s w = a (q - x) s b w, which lies in aH, hence in K.

*Proof.* (i) is Lemma A.

(ii) bb = b + ycb = b + q cb, so bba = ba + q c(ba); x fixes ba up to the factor q (Lemma A) and commutes with c,
hence x(bba) = q bba. So x b C = x(ba)b - x(bba) = q bC.

(iii) For w in K put u = cbw. Then xu = c x b w = qu, and yu = qu by Lemma A. By Lemma B, Cw = (q-y)xu = q(q-y)u = 0.

(iv) Keep u = cbw, so xu = yu = qu. Since s commutes with b, c, y,
sCsw = s(q-y)x cb s w = (q-y) s x s u = (q-y) x s x u = q(q-y) x s u.
On the other side a = 1 + x + xyc, and c commutes with x and s, so
a(q-x)s bw = (1+x)(q-x)s bw + xy(q-x)s u = xy(q-x)s u.
As y s u = s y u = q s u, this is q^2 xsu - xyx su = q^2 xsu - yxy su = q^2 xsu - q yx su = q(q-y)xsu. QED

**Lemma E.** For i <= m < J and w in K: [t_i,t_j] P(m,J) w is in P(m+1,J) K. Moreover [t_i,t_j] K = 0.

*Proof.* The second part is Lemmas C and D(iii). For the first, P(m,J) = P(m,J-1)s, and P(m,J-1) commutes with a and b, so with C.
From T_{r+1} P(i,J) = P(i,J) T_r for i <= r <= J-2 (braid relations) we get P(i,J)P(m,J-1) = P(m+1,J)P(i,J). Hence

[t_i,t_j]P(m,J)w = P(i,J) C P(m,J-1) s w = P(m+1,J) P(i,J) C s w = P(m+1,J) P(i,J-1) (sCsw).

By D(iv) sCsw = a z, and P(i,J-1) a z = a P(i,J-1) z is in aH, contained in K. QED

By Lemmas C and D(ii), [t_i,t_j] = P(i,J)C is in P(i,J)K. Applying Lemma E J-i times, [t_i,t_j]^(1+J-i) is in P(J,J)K = K, and one more
factor gives 0. The exponent is J-i+2 = j-i+1. This proves claim 1.

## Claim 2

This follows the paper's fuse argument. Let S_u = T_u + 1 for u <= n-1 and S_u = 1 for u >= n. Let G(j,m) be the left ideal
generated by S_j, S_{j+2}, ..., S_{j+2(m-1)}; so G(j,0) = 0, and G(j,m) = H as soon as j + 2(m-1) >= n.

**Lemma F.** S_{j+2r+1} t_j is in G(j,r+1), for r >= 0.

*Proof.* If j+2r >= n the ideal is H. Otherwise induct on r. For r = 0 and j = n-1, t_j = S_j. For r = 0 and j <= n-2, with x = T_j, y = T_{j+1}, c = t_{j+2}:
(1+y)(1+x+xyc) = (1+y)(1+x) + xyc + yxyc = (1+y)(1+x) + xyc + xycx = ((1+y) + xyc)(1+x), using yxy = xyx.
For r >= 1, S_{j+2r+1} commutes with T_j and T_{j+1}, so S_{j+2r+1}t_j = S_{j+2r+1}S_j + T_jT_{j+1}S_{j+2r+1}t_{j+2}; by induction the last factor
is in G(j+2,r), contained in G(j,r+1). QED

**Lemma G.** For i < j < n: G(j,m+1)[t_i,t_j] is contained in G(j,m).

*Proof.* Take a generator S = S_{j+2r}, r <= m. It commutes with P(i,j-1), so by Lemma C we may take i = j-1. Use Lemma B.
If r = 0: (1+T_j)(q - T_j) = 0, so the product is 0. If r >= 1: S commutes with T_{j-1}, T_j, so the product is
(T_{j-1}T_j - T_jT_{j-1}) S t_{j+1} t_j. By Lemma F, S t_{j+1} is in G(j+1,r); its generators are S_{j+1+2p}, p < r, and
S_{j+1+2p}t_j is in G(j,p+1), contained in G(j,r), again by Lemma F. QED

Let m = ceil((n-j)/2). Then j+2m >= n, so 1 is in G(j,m+1), and Lemma G gives [t_i,t_j]^(m+1) in G(j,0) = 0. QED

**Remark (products; proved here by hand, not in the Lean file).** The same argument gives the Hecke versions of Theorems 8.15 and 9.10.
Lemma G allows a different i <= j in each factor. In Lemma E, if i > m, then [t_i,t_j]P(m,J)w = P(i,J)C P(m,J)w
is in P(i,J)K because C is in the right ideal K; so each factor again raises the left index by at least 1.

## The Lean file

`IsHeckeBasis q T` states exactly the description of H above (basis, additive-length rule, quadratic relation; length = number of
inversions). `Statement` quantifies over all k, q, n and all such (H, T). `exists_isHeckeBasis` constructs such an algebra for
every k, q, n, so the statement is not vacuous. `Core.fix`, `bracket_adj`, `bracket_P`, `sandwich`, `chain`, `fuse`, `fuse_step` are Lemmas A, B, C, D(iv), E, F, G.

## Independent numerical check

`check.py` applies the commutators to a random vector of the regular representation modulo 1000003, for all i, j, all n <= 7 and
q in {0, 1, 2, -1, 12345}. All bounds hold. For i < j and q in {2, -1, 12345} the random vector is killed exactly at step
min(j-i+1, ceil((n-j)/2)+1), so the smaller exponent is sharp there. General sharpness is not proved here.

## What remains uncertain

The mathematics is machine-checked. Priority is less certain: searches (web, GitHub, public trackers) on 2026-12-25 found
no earlier proof, but Zenodo, the Palomar registry and Semantic Scholar could not be searched.

## References

- D. Grinberg, arXiv:2309.05340v2 (source; read).
- D. Grinberg, *The representation theory of somewhere-to-below shuffles*, arXiv:2508.00752v3 (searched for "Hecke"; says only that a q-deformation is suspected).
- D. Grinberg, N. Lafreniere, *The one-sided cycle shuffles in the symmetric group algebra*, arXiv:2212.06274 (background; not opened).
- A. Mathas, *Iwahori-Hecke Algebras and Schur Algebras of the Symmetric Group*, 1999 (cited by the source for the definition; not opened).
