# Effectiveness of dilates for order-two symmetries (Conjecture 8.7 of arXiv:2610.17988)

**Source.** O. Clarke, *The equivariant Ehrhart theory of polytopes with order-two symmetries: Part II*, arXiv:2610.17988v1, Conjecture 8.7.

**Statement.** Let G = {1, σ} have order two and act on Z^{n+1} by integral matrices preserving the height; let P be an n-dimensional G-invariant lattice polytope at height one, and let ρ be the natural representation of G. Define φ_P[t] by Σ_{k≥0} χ_{kP} t^k = φ_P[t] / det(I − tρ), where χ_{kP} is the permutation representation on the lattice points of kP. *If φ_P is effective (every coefficient is the class of a genuine representation), then φ_{mP} is effective for every positive integer m.*

**Verdict.** True. The proof below is complete, and the full statement, for all m, is proved in Lean 4 with Mathlib (`solution.lean`, checker id `own_arXiv_2610_17988_Conjecture_8_7_8e34795c`; axioms propext, Classical.choice, Quot.sound).

For even m the conclusion was already known without the hypothesis on φ_P (Stapledon, Adv. Math. 226 (2011), Cor. 7.14, as cited in the paper; we did not open that article). The new part is odd m ≥ 3. A self-contained proof for even m, which does use the hypothesis, is included so that nothing rests on the citation.

## Notation

p and q are the multiplicities of the eigenvalues +1 and −1 of σ, so p+q = n+1. Let A = Σ a_k t^k and L = Σ l_k t^k, where a_k is the number of lattice points of kP and l_k the number of those fixed by σ. The two character values of φ_P are

    h = φ_P(1) = (1−t)^{p+q} A,      f = φ_P(σ) = (1−t)^p (1+t)^q L.

A class function on G with integer values a at 1 and b at σ is the character of a representation iff a ≡ b mod 2 and |b| ≤ a. The congruence always holds here: σ is an involution on the lattice points of kP, so a_k ≡ l_k, and 1−t ≡ 1+t mod 2. Hence

> φ_P is effective iff |f_i| ≤ h_i for all i. Write this f ≪ h.

The relation is multiplicative: F ≪ G and F' ≪ G' imply FF' ≪ GG'. For a power series F let D_m F = Σ_k F_{mk} t^k. Then D_m(U(t^m) F) = U(t) D_m F, and F ≪ G implies D_m F ≪ D_m G. The lattice points of k(mP) are those of (km)P and the denominator is unchanged, so φ_{mP} has the values

    h^{(m)} = (1−t)^{p+q} D_m A,      f^{(m)} = (1−t)^p (1+t)^q D_m L.

Put S = 1 + t + … + t^{m−1}, so S(1−t) = 1−t^m. Then h^{(m)} = D_m((1−t^m)^{p+q} A) = D_m(S^{p+q} h).

## Odd m

Let S⁻ = 1 − t + t² − … + t^{m−1}. As m is odd, S⁻(1+t) = 1+t^m, so

    f^{(m)} = D_m((1−t^m)^p (1+t^m)^q L) = D_m(S^p (S⁻)^q f).

Since S ≪ S, S⁻ ≪ S and f ≪ h, we get S^p (S⁻)^q f ≪ S^{p+q} h, and applying D_m gives f^{(m)} ≪ h^{(m)}. ∎

In R(G)[[t]], with e the sign character, this says φ_{mP} = D_m(φ_P · (Σ_{i<m} t^i)^p (Σ_{i<m} e^i t^i)^q), a section of a product of effective series.

## Even m

Let H = (1−t²)^p L.

**Lemma (Stanley).** H has nonnegative coefficients.

Given the lemma, put S' = (1−t^m)/(1−t²) = 1 + t² + … + t^{m−2}, so S'(1+t) = S. Then

    f^{(m)} = D_m((1−t^m)^p (1+t^m)^q L) = D_m(S'^p H (1+t^m)^q).

Now S(1+t) = 1 + 2t + … + 2t^{m−1} + t^m, so 1+t^m ≪ S(1+t). As S'^p H has nonnegative coefficients,

    S'^p H (1+t^m)^q ≪ S'^p H (S(1+t))^q = S^{p+q} (1−t)^p (1+t)^q L = S^{p+q} f ≪ S^{p+q} h.

Apply D_m. ∎

**Proof of the lemma.** Let E = Fix(σ), of dimension p, and Λ = E ∩ Z^{n+1}. For the vertices v_i of P put u_i = v_i + σv_i ∈ Λ, of height 2. If x ∈ E is Σ λ_i v_i then x = (x+σx)/2 = Σ (λ_i/2) u_i; hence the u_i span E and the cone they generate is E ∩ cone(P). So l_k counts the points of Λ of height k in C = cone(u_i).

Choose a cost vector c and a vector w ∈ C, both generic. For a set s of indices such that (u_i)_{i∈s} is a basis of E, let φ_s be the linear functional with φ_s(u_i) = c_i for i ∈ s, and call s *good* if φ_s(u_j) < c_j for all j ∉ s. For y ∈ C outside every proper subspace spanned by some of the u_i, exactly one good s has y in the open cone of s:

- *Existence.* Any expression y = Σ λ_i u_i with λ ≥ 0 can be reduced, without increasing Σ c_i λ_i, to one supported on a basis: move along a linear relation in the direction that does not increase the cost, until a coefficient vanishes (possible as all u_i have the same height). Among the finitely many bases whose open cone contains y take one, s, of least cost φ_s(y). If φ_s(u_j) > c_j for some j ∉ s, moving a little weight onto u_j lowers the cost, and reducing again contradicts minimality. Equality is excluded by the choice of c.
- *Uniqueness.* If s and s' are both good and y lies in both open cones, then φ_s(y) ≤ φ_{s'}(y) ≤ φ_s(y), and equality forces s = s'.

Apply this to y = x + εw for x ∈ C and ε → 0+. It shows that C is the disjoint union, over the good s, of the half-open cones where each coordinate x_i in the basis s satisfies x_i > 0, or x_i = 0 and w_i > 0. For one half-open cone, multiplying its counting series by (1−t²) once for each of the p basis vectors successively removes the points that stay in the cone after subtracting that vector; what is left is the counting series of a fundamental cell, which has nonnegative coefficients. Summing over s gives the lemma. ∎

## The Lean statement

`Statement` quantifies over all n, all subgroups G of GL_{n+1}(Z) of order two, all surjective G-invariant heights Z^{n+1} → Z, all nonempty n-dimensional G-invariant P that are convex hulls of finitely many lattice points of height one, and all m > 0.

- φ_P is given by its character, g ↦ (Σ χ_{kP}(g) t^k) · det(I − tρ(g)). The paper makes the same identification of R(G) with characters.
- χ_{kP}(g) is defined as the number of lattice points of kP fixed by g (the paper's Section 2.1, citing Stapledon, Lemma 5.2).
- "Effective" means that each coefficient is the character of a finite-dimensional complex representation of G.
- The paper describes the height through its kernel and a fixed vector α, and derives its G-invariance; the Lean text takes the invariant height as data.

## Numerical check

`check.py 7` counts lattice points directly for 180 random invariant polytopes in dimensions 2 and 3, for ten types of involution (including affine ones). Of these, 151 have the inequality |f_i| ≤ h_i up to degree 12 and 29 do not. It checks the parity, H ≥ 0, the identities for odd m, and the conclusion for m = 2, 3, 4, 5. All checks passed.

## What is not claimed

- Question 8.8 (which sets of odd m occur) is not answered. The result applied to mP only shows that the set of odd m with φ_{mP} effective is closed under odd multiples, and is everything if it contains 1.

## Prior art

- We found no earlier proof or counterexample by web search (extracts only) or in the trackers we can search.
- The repository the-omega-institute/trureturing has an open preregistration issue, 26306 (2026-11-04), for this conjecture. We could not open the issue or its linked pull requests. No file of that repository (default branch, 2026-12-25) names this paper, and GitHub search returned only issues 26306 and 26354 as naming it. A solution filed there without the arXiv number would have been missed.
- Not searched, because blocked or rate limited: Zenodo, the Palomar registry, Semantic Scholar, and a GitHub search for pull requests that mention issue 26306.

## References

1. O. Clarke, arXiv:2610.17988v1 (Conjecture 8.7, Proposition 6.5, Section 2).
2. A. Stapledon, *Equivariant Ehrhart theory*, Adv. Math. 226 (2011), 3622–3654 (Corollary 7.14 and Lemma 5.2, as cited in [1]).


## Notes added after the review of the statement

- The result is for groups of order two only, as in the paper.
- Even m: according to Clarke (Section 6.2) the published proof of Stapledon's Corollary 7.14 relies on Corollary 7.10, whose
  proof is listed as incomplete in an erratum, but the result can be deduced from Theorems 1.4 and 1.5 of Clarke's reference
  [24]. Neither source was opened here. The proof above and the Lean proof do not use them.

## Prior art: already proved in writing by others (found 25 December 2026, after this work)

Issue 26306 of the-omega-institute/trureturing (https://github.com/the-omega-institute/trureturing/issues/26306), opened 4
November 2026 and last edited 20 December 2026, contains a complete written proof of Conjecture 8.7 with the expected
settlement "Proved". Odd m: the same kernel (1+t+...+t^{m-1})^p (1+eps t+...+eps^{m-1}t^{m-1})^q and coefficient extraction as
above. Even m: mP has no obstructing face, so Clarke's Theorem 4.2 applies. We read it and found no gap. It says that its Lean
proof is still to be done and claims no independent review.

**Credit for settling Conjecture 8.7 therefore belongs to that project.** The proof above was found without knowledge of it (only
the title had been seen). What this folder adds is a complete Lean proof, and for even m an argument that does not use Clarke's
Theorem 4.2. NOT searched: Zenodo, the Palomar registry, Semantic Scholar (blocked on this machine).
