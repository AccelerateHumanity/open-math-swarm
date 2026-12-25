# arXiv:2501.07332 (J. F. Alm, "Monk algebras and representability"), Problem 4

## Statement

Problem 4 (Section 7): "Does there exist a representation of an n-color algebra over a field of order p^k, k > 1,
where p^k > n^4 + 5? If not, then there would have to be a different reason than the one given in [2]."

Context (Section 1 of the paper): Comer's finite field method. Take q ≡ 1 (mod n), let X_0 be the subgroup of index n
of F_q^× (the nonzero n-th powers) and X_0, ..., X_{n-1} its cosets, with atoms R_i = {(x,y) : x - y ∈ X_i}.
This represents the n-colour Ramsey algebra E_{n+1}({2,3}) when:
- X_i = -X_i for all i (symmetric atoms);
- X_i + X_i = F_q \ X_i (R_i;R_i = 1' + sum_{j≠i} R_j);
- X_i + X_j = F_q \ {0} for i ≠ j (R_i;R_j = 0').

## Verdict: NO (claimed disproof, checked in Lean)

**Theorem.** Let F be any finite field with q = |F| > n^4 + 5 and n ≥ 1, n | q - 1. Then there are x, y ∈ X_0 with
x + y ∈ X_0. So X_0 + X_0 ≠ F \ X_0, and no Comer representation of the n-colour algebra exists over F. This holds for
prime fields and prime-power fields alike.

So the n^4 + 5 bound that Alm (J. Integer Seq. 2017, arXiv 1609.01817) proved for prime fields holds for every finite
field. The paper's remark that the bound "does not apply to prime-power fields" is not correct: the bound has a
character-sum (Weil-type) reason that does not depend on the field being prime.

## Proof

Fix a generator g of F^× and ζ = e^{2πi/n}. Let χ be the multiplicative character F → ℂ with χ(g) = ζ (and χ(0) = 0).
Then χ has order n, and χ^j ≠ 1 for 0 < j < n.

1. **Orthogonality.** For every x ∉ X_0, Σ_{j<n} χ^j(x) = 0. If x = 0, every term is 0. If x = g^k ∉ X_0, then n ∤ k,
   so χ(x) = ζ^k ≠ 1 with (ζ^k)^n = 1, and the sum is a geometric sum equal to 0. (If n | k, then
   x = (g^{k/n})^n ∈ X_0.)
2. Suppose no x has both x ∈ X_0 and 1 - x ∈ X_0. Then (Σ_j χ^j(x))(Σ_k χ^k(1-x)) = 0 for every x. Summing over x
   gives Σ_{j,k<n} J(χ^j, χ^k) = 0, where J is the Jacobi sum J(χ,ψ) = Σ_x χ(x)ψ(1-x).
3. **The (0,0) term.** J(1,1) = q - 2.
4. **The other n^2 - 1 terms** each have absolute value at most √q:
   - J(1,ψ) = -1 for ψ ≠ 1;
   - J(χ,χ^{-1}) = -χ(-1), which has absolute value 1;
   - if χ, ψ and χψ are all nontrivial, J(χ,ψ)·J(χ^{-1},ψ^{-1}) = q and J(χ^{-1},ψ^{-1}) is the complex conjugate of
     J(χ,ψ), so |J(χ,ψ)| = √q.
5. Steps 2 to 4 give q - 2 ≤ (n^2 - 1)√q. Put s = √q. From q > n^4 we get s ≥ n^2, so
   (n^2 - 1)s ≤ (s - 1)s = q - s. Hence s ≤ 2 and q ≤ 4, which contradicts q > n^4 + 5 ≥ 6.
6. So some x has x ∈ X_0 and 1 - x ∈ X_0. Then x + (1 - x) = 1 ∈ X_0, so 1 ∈ (X_0 + X_0) ∩ X_0. This contradicts
   X_0 + X_0 = F \ X_0. ∎

The same computation gives the sharper sufficient condition q - 3n + 1 > (n-1)(n-2)√q, which is roughly
q > (n-1)^2(n-2)^2. That is somewhat better than n^4 + 5. It was not formalised.

## Relation to the literature (honest assessment)

The statement follows quickly from classical facts. Alon and Bourgain, "Additive patterns in multiplicative subgroups"
(GAFA 2014), Proposition 1.4, is stated for every prime power q. Alm, Andrews and Levet (arXiv 1905.11914, Lemma 3.13)
already apply it to Comer schemes, but only for primes p, and conclude flexibility for p > n^4 + 5. With A = B = C = X_0
it gives the theorem above for every prime power. I found no publication that states the answer to Problem 4
explicitly.

Sources I could not search: Zenodo, the Palomar registry and Semantic Scholar (all blocked), and part of GitHub search
(rate limited). I did not open Kowalski's 2015 paper or the 2026 paper by Gretton, Kowalski, Pennifold and Christopher.

## Lean

`solution.lean` passed the checker (id `own_arXiv_2501_07332_Problem_4_4c15db16`, mode disproof; axioms: propext,
Classical.choice, Quot.sound).

- `Statement`: there exist n ≥ 1, a prime p, k > 1 and a field F with |F| = p^k > n^4 + 5 satisfying
  `IsComerRamseyRep F n`. That predicate is: n | |F| - 1; every coset a·X_0 (a ≠ 0, X_0 = nonzero n-th powers) is
  symmetric; a·X_0 + a·X_0 = (a·X_0)ᶜ; and a·X_0 + b·X_0 = {0}ᶜ for distinct cosets.
- The proof is the argument above. It uses Mathlib's `jacobiSum_mul_jacobiSum_inv`, `jacobiSum_one_one`,
  `jacobiSum_one_nontrivial`, `jacobiSum_nontrivial_inv` and `MulChar.ofRootOfUnity`.

## Remaining caveat

This answer reads "representation over a field" as a representation by Comer's coset method, which is the paper's own
setting. Representations on q points that are not coset colourings are not covered. That is a different question,
close to the paper's Problem 3.
