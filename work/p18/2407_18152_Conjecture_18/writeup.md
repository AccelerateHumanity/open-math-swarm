# Conjecture 18 of arXiv:2407.18152: R(S_n) and the Harrison centre of f_{S_n}

**Source.** J. Sun, C. Zhang, H. Zhu, *Kronecker coefficients and Harrison centers of the
representation ring of the symmetric group: a computational approach*, arXiv:2407.18152v4,
Section 6, Conjecture 18: "R(S_n) is isomorphic to Z(f_{S_n}) for any n in N."
The paper verifies n = 4, 5, 6 (Theorem 13, Propositions 14 and 15).

**Verdict.** True for every n. The proof is short, and it works for every finite group all of whose
characters are real. It is formalized in Lean 4 (`solution.lean`, theorem `Swarm.solution`,
accepted by the checker with only the standard axioms).

## Statement

Let V_1, ..., V_s be the irreducible complex representations of S_n, and let g_{ijk} be the
multiplicity of V_k in V_i ⊗ V_j. Put f = Σ_{i,j,k} g_{ijk} x_i x_j x_k, with Hessian matrix H, and
Z_K(f) = {X in K^{s×s} : H X = X^T H}. The paper displays f only for S_4. This general formula
reproduces that display and its Hessian.

**Coefficients.** The paper defines R(G) as a ring with Z-basis [V_1], ..., [V_s], but defines Z(f)
over a field and computes over C. Read literally, a countable ring would have to be isomorphic to an
uncountable one, which is impossible and clearly not intended. Both sides need the same
coefficients. We prove both consistent versions:

* **over C:** Z_C(f) is a subalgebra of the matrix algebra, isomorphic to C ⊗ R(S_n);
* **over Z:** the integral matrices in Z(f) form a ring isomorphic to R(S_n).

For a general form, Z(f) need not be closed under matrix multiplication, so this closure is part of
what is proved.

## Proof

Let K be Z or C (any commutative ring in which 6 is not a zero divisor works), let
A = K ⊗ R(S_n), and let b_i be the class of V_i.

**1. The numbers g_{ijk} are symmetric in all three indices.** We have
g_{ijk} = (1/n!) Σ_g χ_i(g) χ_j(g) χ_k(g^{-1}). In S_n, g and g^{-1} have the same cycle type, so
they are conjugate and χ_k(g^{-1}) = χ_k(g).

**2. The centre in terms of g.** By the symmetry, H_{ij} = 6 Σ_k g_{ijk} x_k. Comparing coefficients
of x_k and cancelling 6, X lies in Z_K(f) if and only if, for all i, j, k,

  Σ_l g_{ilk} X_{lj} = Σ_l X_{li} g_{ljk}.  (*)

**3. An invariant form.** Let B be the K-bilinear form on A with B(b_i, b_j) = δ_{ij}. It is
nondegenerate, and B(b_i b_j, b_k) = g_{ijk} = g_{ikj} = B(b_j, b_i b_k). By linearity,
B(xy, z) = B(y, xz) for all x, y, z in A.

**4. Translation.** Let T be the linear map with matrix X, so T b_j = Σ_l X_{lj} b_l. Then (*) says
B(b_k b_i, T b_j) = B(T b_i, b_k b_j) for all i, j, k. By linearity this is

  B(xu, T v) = B(T u, xv) for all x, u, v in A.  (**)

**5. Multiplications lie in the centre.** If T is multiplication by a, both sides of (**) equal
B(u, a x v), by step 3 and commutativity.

**6. Nothing else does.** Assume (**). Replacing u by 1 and x by xu gives B(xu, T v) = B(T 1, xuv).
Replacing u by xu and x by 1 gives B(xu, T v) = B(T(xu), v). Hence, using (**) and step 3,

  B(T(xu), v) = B(xu, T v) = B(T u, xv) = B(x T(u), v) for all v.

By nondegeneracy T(xu) = x T(u). With u = 1, T is multiplication by T(1).

**7. Conclusion.** Z_K(f) is exactly the image of the regular representation A → K^{s×s}, which is an
injective ring homomorphism because A has a unit. So Z_K(f) is a subring isomorphic to A. ∎

**Remarks.** Only the total symmetry of the structure constants in a basis is used, so the result
holds for every finite group with only real characters. For other groups, such as A_4, the g_{ijk}
are not totally symmetric and this argument does not apply. Over C, both sides are isomorphic to
C^s, where s is the number of partitions of n, because characters diagonalize C ⊗ R(S_n).

## Verification

* **Lean.** `solution.lean` builds R(G) as the free abelian group on isomorphism classes of
  finite-dimensional complex representations modulo [V ⊕ W] = [V] + [W], with the tensor product. It
  proves that a complete system of irreducibles exists and gives a Z-basis, defines f, the Hessian
  and Z(f) literally, and proves both versions for every n, including n = 0, and for every choice of
  V_1, ..., V_s. Checker id: `own_arXiv_2407_18152_Conjecture_18_a66fd5d1`.
* **Computation.** `check.py` computes the characters independently (Murnaghan-Nakayama). For
  n = 0, ..., 7 it finds dim Z(f) = s = 1, 1, 2, 3, 5, 7, 11, 15 and confirms that the
  multiplication matrices lie in Z(f). For n = 4 the coefficients of f match the paper: 15 monomials,
  with coefficients 1 (4 times), 3 (9 times) and 6 (2 times).

## What remains uncertain

* The reading of the coefficients, explained above. The mathematics is settled in both versions.
* Novelty. Web searches, the local tracker copies and a GitHub search for the arXiv number found no
  earlier proof. Most GitHub searches by content hit a rate limit, and Zenodo, Semantic Scholar and
  the Palomar registry could not be opened. The argument is elementary, and the
  general fact about commutative Frobenius algebras may well be known to experts.

## References

* J. Sun, C. Zhang, H. Zhu, arXiv:2407.18152v4.
* D. Harrison, *A Grothendieck ring of higher degree forms*, J. Algebra 35 (1975), 123-138
  (cited through the source paper, not read here).
