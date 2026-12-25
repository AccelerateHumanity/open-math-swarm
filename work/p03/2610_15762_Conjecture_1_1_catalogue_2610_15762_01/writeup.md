# Irreducibility of Borel-induced representations of GL_n(O_l)

**Source.** P. Dagar, *Parabolically induced representations of GL_n(O_l)*, arXiv:2610.15762v1 (11 Oct 2026), Conjecture 1.1.

**Verdict.** The conjecture is true for all n >= 2 and l >= 2. A complete proof is below, and a Lean 4 proof was accepted
by the project's checker (`solution.lean`, id `own_arXiv_2610_15762_Conjecture_1_1_57b01b78`; axioms used: propext,
Classical.choice, Quot.sound).

## Statement

Let O be the ring of integers of a non-archimedean local field, ϖ a uniformiser, R = O_l = O/ϖ^l O. Let G = GL_n(R), let B be
the upper triangular subgroup, χ_1, …, χ_n : R^× → C^× characters, χ(b) = ∏ χ_i(b_ii), and B(χ_1,…,χ_n) = Ind_B^G χ.
Put U^0 = R^×, U^r = 1 + ϖ^r R (r >= 1), and c(ψ) = min{0 <= r <= l : ψ|U^r = 1}.

**Conjecture 1.1 (now a theorem).** For n, l >= 2, B(χ_1,…,χ_n) is irreducible if and only if the restrictions of χ_1,…,χ_n to
U^{l-1} are pairwise distinct; equivalently c(χ_i χ_j^{-1}) = l for all i < j.

Previously known: n = 2 (Dagar-Verma) and n = 3 (Dagar), both as cited in the source.

## Proof

By Mackey's formula (Lemma 2.1 of the source), dim End_G(Ind χ) is the number of double cosets BgB for which

> (*) χ(b) = χ(b') whenever b, b' ∈ B and bg = gb'.

The trivial coset always counts, and Ind χ is irreducible iff no other coset does. Every nonzero x ∈ R is ϖ^m u with u a unit
and a unique m = v(x) < l; put v(0) = l. Write E_ab for the matrix units.

**If.** Let the restrictions to U^{l-1} be pairwise distinct and let g ∉ B. Among the entries g_ij with i > j, take those with
v(g_ij) minimal, and among these one with i - j maximal. Write g_ij = ϖ^m u. Since g ∉ B, m <= l-1. For c ∈ R set
t = ϖ^{l-1-m} u^{-1} c and

    b = 1 + t g E_ji,   b' = 1 + t E_ji g.

Then bg = g + t g E_ji g = gb'.

- *b is upper triangular.* The matrix t g E_ji has only column i nonzero, with entries t g_kj. For k > i we have
  k - j > i - j > 0, so v(g_kj) >= m+1 by the choice of (i,j), and t g_kj = 0.
- *b' is upper triangular.* The matrix t E_ji g has only row j nonzero, with entries t g_ik. For k < j we have
  i - k > i - j, so again v(g_ik) >= m+1 and t g_ik = 0.
- *Diagonals.* t g_ij = ϖ^{l-1} c. So b has diagonal entry w = 1 + ϖ^{l-1}c at place i and 1 elsewhere, and b' has w at place j
  and 1 elsewhere. As l >= 2, w is a unit; hence b, b' ∈ B.

So χ(b) = χ_i(w) and χ(b') = χ_j(w). As c varies, w runs through U^{l-1}, where χ_i ≠ χ_j; for some c, (*) fails.
Only the trivial double coset counts, and Ind χ is irreducible.

**Only if.** Let χ_i = χ_j on U^{l-1} with i < j. Put π = ϖ^{l-1}, which is nonzero, and g = 1 + π E_ji, which is not in B.
Let b, b' ∈ B with bg = gb', that is b + π b E_ji = b' + π E_ji b'. Comparing entries:

    (i,i): b'_ii = b_ii + π b_ij        (j,j): b_jj = b'_jj + π b'_ij
    (i,j): b'_ij = b_ij                 (j,i): π b_jj = π b'_ii
    (k,k): b'_kk = b_kk for k ≠ i, j.

Hence b'_ii b'_jj = b'_ii b_jj - π b'_ii b_ij = (b_ii + π b_ij) b_jj - π b_jj b_ij = b_ii b_jj. With w = b'_ii / b_ii
= 1 + π b_ij / b_ii ∈ U^{l-1} this says b'_jj / b_jj = w^{-1}, so χ(b')/χ(b) = χ_i(w) χ_j(w)^{-1} = 1. So (*) holds for the
nontrivial double coset BgB, dim End_G(Ind χ) >= 2, and Ind χ is reducible.

**Conductors.** U^l = 1 and the U^r decrease, so c(χ_iχ_j^{-1}) < l iff χ_iχ_j^{-1} is trivial on U^{l-1}. ∎

The proof uses only that R is a finite local principal ideal ring of length l >= 2; no Bruhat decomposition and no list
of double coset representatives is needed.

## Formalisation

`solution.lean` states the conjecture for Mathlib's `IsNonarchimedeanLocalField K` (K in `Type`), the quotient of `𝒪[K]` by
(ϖ^l), and `Representation.ind` along the inclusion of B, with `Representation.IsIrreducible`. Both forms (distinct
restrictions, and conductors for i < j) are proved. Mackey's criterion is proved there directly in the function model: a
nonzero subrepresentation contains the function supported on B that equals χ there, and this function generates everything;
conversely a double coset satisfying (*) gives a non-scalar intertwiner, contradicting Schur's lemma.

## Numerical checks (`check.py`)

- the matrices b, b' of the "if" part: 4800 random cases over Z/p^l, n <= 6, l <= 4;
- the identity of the "only if" part, exhaustively over b for (n,p,l) = (2,2,2), (2,3,2), (3,2,2), (3,2,3);
- the whole criterion by enumerating G, all double cosets and all characters, for GL_2(Z/4), GL_2(Z/9), GL_2(Z/25), GL_3(Z/4).

All agree with the theorem.

## Prior art and what remains uncertain

- The GitHub issue the-omega-institute/trureturing #30735 (15 Nov 2026, open) preregisters a proof of this conjecture. Its body
  and comments could not be opened. The repository's default branch, fetched on 25 Dec 2026, mentions neither the paper nor its author.
- A. Parashar, arXiv:2611.35876, obtains the criterion for GL_3(O_2) from a full computation of the endomorphism algebra.
- T. Crisp, E. Meir, U. Onn, arXiv:1704.05575, have a similar criterion for the regularity of representations given by a
  *different* induction functor. The "if" part is close to Hill's theory of regular (split semisimple) characters and may be
  known to specialists; no statement of it for ordinary Borel induction was found.
- Not searchable from this machine: Zenodo, the Palomar registry, Semantic Scholar citations. Dagar-Verma's n = 2 paper,
  Hill's papers and [CMO19] were not read; they are quoted through the papers above.

The idea of the proof (Mackey theory with explicit elements of B) came from an earlier note of this project that treated the
"if" part in two cases using the Bruhat decomposition; the single choice of (i,j) above replaces both cases.

## References

1. P. Dagar, Parabolically induced representations of GL_n(O_l), arXiv:2610.15762.
2. A. Parashar, Structure of principal series representations of GL_3(O_2), arXiv:2611.35876.
3. T. Crisp, E. Meir, U. Onn, Principal series for general linear groups over finite commutative rings, arXiv:1704.05575.
4. A. Stasinski, Representations of GL_N over finite local principal ideal rings - an overview, arXiv:1704.03661.
