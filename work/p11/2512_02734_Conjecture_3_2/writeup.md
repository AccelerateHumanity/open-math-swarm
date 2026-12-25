# Symmetric B_0-biquadratic tensors are SOS

**Source.** Y. Xu, C. Cui, L. Qi, Sum of Squares Decompositions for Structured Biquadratic Forms, arXiv:2512.02734v2,
Conjecture 3.2: "A symmetric B_0-biquadratic tensor is an SOS tensor."

**Verdict.** True, with a short proof. Lean: `solution.lean`, accepted by the checker (`theorem solution : Statement`).

## Definitions

A = (a_{ijkl}), i,k in [m], j,l in [n], real, is symmetric if a_{ijkl} = a_{kjil} = a_{klij}. Its form is
P(x,y) = sum a_{ijkl} x_i y_j x_k y_l; A is SOS if P is a finite sum of squares of bilinear forms. Let
abar_{ijkl} = a_{ijkl} if (i,j) != (k,l), and abar_{ijij} = 0. A is a B_0-biquadratic tensor if

- (3) (1/2) sum_{i2} ( sum_{j2} a_{i j i2 j2} + sum_{j1} a_{i j1 i2 j} ) >= 0 for all i, j;
- (4) (1/(2mn)) sum_{i2'} ( sum_{j2'} a_{i j i2' j2'} + sum_{j1'} a_{i j1' i2' j} ) >= max{ abar_{i j i2 j2}, abar_{i j1 i2 j} }
  for all i, i2, j, j1, j2.

## Proof

**Step 1: unfolding.** Let N = mn and let M be the N x N matrix indexed by pairs p = (i,j), q = (k,l), M_{pq} = a_{ijkl}. It is
symmetric because a_{ijkl} = a_{klij}. The symmetries also give a_{ilkj} = a_{klij} = a_{ijkl}, so the two inner sums in (3)
and (4) are equal. With t_p = (1/N) sum_q M_{pq}, conditions (3) and (4) therefore give

t_p >= 0 for all p, and t_p >= M_{pq} for all q != p. (*)

In other words, M is a symmetric B_0-matrix.

**Step 2: M is positive semidefinite.** Put K_{pq} = min(t_p, t_q) and L = M - K.

*K is PSD.* By induction on |S|, for every finite set S, all t >= 0 on S and all real z,
Q_S(t) = sum_{p,q in S} min(t_p,t_q) z_p z_q >= 0. Let a in S minimise t. Since
min(t_p,t_q) = t_a + min(t_p - t_a, t_q - t_a), and the last term is 0 if p = a or q = a,
Q_S(t) = t_a (sum_{p in S} z_p)^2 + Q_{S\{a}}(t - t_a) >= 0.

*L is PSD.* L is symmetric. For p != q, (*) and the symmetry of M give M_{pq} <= min(t_p,t_q), so L_{pq} <= 0. The row sums are
sum_q L_{pq} = N t_p - sum_q min(t_p,t_q) >= N t_p - N t_p = 0. Hence
z^T L z = sum_p (sum_q L_{pq}) z_p^2 - (1/2) sum_{p,q} L_{pq} (z_p - z_q)^2 >= 0.

So M = K + L is PSD.

**Step 3: SOS.** Write M = C^T C with C real. For z_{(i,j)} = x_i y_j,
P(x,y) = z^T M z = sum_r ( sum_{i,j} C_{r,(i,j)} x_i y_j )^2, a sum of at most mn squares of bilinear forms. QED

## Remarks

1. An explicit decomposition. Unwinding Step 2, K is a sum of terms h (sum_{(i,j) in J} x_i y_j)^2 with h >= 0 and nested sets J of index
   pairs, and L gives terms (x_i y_j)^2 and (x_i y_j - x_k y_l)^2 with nonnegative coefficients.
2. Relation to Theorem 5.5 of arXiv:2502.06447. There B = M + sum h_k I^{J_k} is stated with I^J defined for
   products J = J_x x J_y, while the proof defines J_1 as a set of index pairs, which need not be a product. The proof above does not use that
   theorem and needs no product structure: the square of sum_{(i,j) in J} x_i y_j is allowed for any J.
3. The method is the unfolding that the source uses in its Theorem 2.1 for diagonally dominated tensors. That symmetric
   B_0-matrices are PSD is known in the literature on B-matrices and B_0-tensors; it is proved here in full.
4. No conflict with the failure of Conjecture 3.1 (Choi's form): in Choi's tensor a_{1313} = 0 and
   a_{1331} = -1/2 is the only nonzero entry in the row of (1,3), so (3) fails.

## Verification

`verify.py` draws 600 random symmetric tensors with integer off-diagonal entries (sizes up to 3 x 3) and the smallest diagonal allowed. It
checks (3) and (4) literally and the claims on t, K and L in exact arithmetic, and the least eigenvalue of M
numerically (0 up to rounding).

## Uncertainty

The proof is complete and checked in Lean. Only novelty is uncertain: we found no earlier proof by web search or
the GitHub searches that answered, but Zenodo, the Palomar registry and citation indexes could not be searched, one GitHub query was
refused by a rate limit, and the journal version of the source (doi:10.1007/s42967-026-00586-7) was not read, so its text may differ.

## References

- arXiv:2512.02734v2 (the source), Section 3.2 and Theorem 2.1.
- L. Qi, C. Cui, arXiv:2502.06447v2, Section 5 (B_0-biquadratic tensors, Theorem 5.5, Corollary 5.6).
