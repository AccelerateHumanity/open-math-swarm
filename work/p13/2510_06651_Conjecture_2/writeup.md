# arXiv:2510.06651, Conjecture 2: Bollobás–Riordan polynomials of lens-space Heegaard graphs

**Verdict: partial.** I prove that the Tutte polynomial, and therefore the Bollobás–Riordan polynomial, separates the orbit of q from every other orbit in an explicit class of cases. This class contains about 60% of all orbits for prime p, about 47% for all p, and the degenerate families q = ±1, ±2^{±1}, ±3^{±1} and p/2 ± 1. The conjecture itself stays open.

## 1. Source and exact statement

Frías, Gómez-Larrañaga, León-Medina, Manjarrez-Gutiérrez, *3-manifold polynomials*, arXiv:2510.06651 (v2, Aug 2026), §4.1.1.

**Conjecture 2:** "The Bollobás–Riordan polynomial of the Heegaard graph of lens spaces is a complete invariant for lens spaces."

**Setting.** Let p ≥ 3 and gcd(p,q) = 1. The Heegaard graph G(p,q) has vertex set Z/p and 2p edges, i ~ i+1 and i ~ i+q (a multigraph when q ≡ ±1). It is cellularly embedded in the torus with p square faces. Equivalently, it is the quotient of the square grid Z² by the lattice

  L_q = {(a,b) ∈ Z² : a + qb ≡ 0 (mod p)},  of index p,

via (x,y) ↦ x + qy. The paper's R(G;x,y,z,w) (Def. 8) gives T(G;x,y) = R(G;x,y−1,1,1) (Def. 9).

- **Known (paper):** p is read off from T (Prop. 26), and R is an invariant of the orbit {±q^{±1}} (Thm. 24).
- **The conjecture:** R(G(p,q)) = R(G(p,q')) ⇒ q' ≡ ±q^{±1} (mod p).

The brief was accurate.

**Orbit and lattice symmetry.** The 8 signed permutation matrices g (the symmetry group D4 of the grid) act on lattices as follows:
- g(L_q) ∈ {L_q, L_{−q}, L_{q^{-1}}, L_{−q^{-1}}};
- (a,b) ↦ (a,−b) maps L_q to L_{−q};
- (a,b) ↦ (b,a) maps L_q to L_{q^{-1}}.

So orbits of q correspond exactly to lattices L_q taken up to D4.

## 2. Prior art

- **Our lookup tool (prior.py):** nothing found. Most GitHub queries were refused by rate limits; Zenodo, Palomar and Semantic Scholar are blocked here.
- **Web search:** only the paper itself turned up, which still states this as a conjecture.
- **Possibly relevant older work:**
  - Márquez, de Mier, Noy, Revuelta, *Locally grid graphs: classification and Tutte uniqueness*, Discrete Math. 266 (2003) 327–352. According to its abstract (seen only in a search extract), it proves that C_m × C_n is Tutte-unique for m, n ≥ 6.
  - Garijo, Márquez, Revuelta, *Tutte uniqueness of locally grid graphs*, Morfismos 8(1) (2004) 35–55. According to its abstract (extract only), it shows "most" locally grid graphs are Tutte-unique.
- **What I could not read:** neither full text. idus.us.es and web.mat.upc.edu are blocked, and arXiv math/0512334 only cites them. If those papers prove Tutte-uniqueness of all toroidal locally grid graphs, they would imply the conjecture for all (p,q) whose G(p,q) is locally grid. Roughly, that means systole λ ≥ 5 with no extra short coincidences. Combined with Theorem 23 of the paper (the CI-property), that would cover those cases. **This was not checked.**
- **Status:** the argument below is self-contained and does not depend on those papers.

## 3. Notation

- |·| is the l1 norm on Z².
- λ = λ(L) = min{|v| : 0 ≠ v ∈ L} is the l1-systole. It equals the length of a shortest essential (non-contractible) cycle of G_L = Z²/L.
- S(L) is the set of shortest vectors, taken up to sign.
- c_k(L) = #{A ⊆ E(G_L) : |A| = k, nullity |A| − r(A) = 1}. It is determined by T, since T determines p and hence r(E) = p − 1.
- E_λ(L) is the number of essential cycles of length λ.

**Basic facts.**
- **(F1) Cycles have a class.** Every closed walk of G_L lifts to a lattice path from x to x + v with v ∈ L. Its length is at least |v|, with the same parity. A cycle is contractible iff v = 0.
- **(F2) Contractible components lift.** A connected subgraph K whose cycles are all contractible lifts isomorphically to a finite subgraph ("shape") of Z². Two lifts differ by an element of L. The reason is that π1(K) → π1(T²) = Z² is trivial.

## 4. Lemma 1 (locality)

**Lemma 1.** There are integers W_k(p), depending only on k and p, such that for every index-p lattice L with systole λ and every k ≤ λ:

  c_k(L) = W_k(p) + [k = λ]·E_λ(L).

**Proof.**

*Non-lifting sets.* Let A have nullity 1. If A contains an essential cycle C, then |C| ≥ λ ≥ k = |A|. So k = λ and A = C. Otherwise every component of A lifts (F2). It remains to show that the number of such "lifting" sets is a universal W_k(p).

*Reduction to placements.* Write A as an unordered family of components K_1, …, K_m. Each K_i = π(s_i + t_i) for a shape s_i (a connected finite edge set of Z² up to translation) and a translation t_i ∈ Z²/L.

- The total size is Σ|s_i| = k, and exactly one shape contains a cycle.
- For the shape with a cycle, diam s ≤ |s| − 2 < λ. For every other shape, |s| ≤ k − 4 < λ.
- So every π|_{s_i+t} is injective. The map t ↦ π(s_i + t) is injective, because a finite shape has no non-trivial translation symmetry.

Hence

  m!·#{A with m components} = Σ_{(s_1..s_m)} #{t ∈ (Z²/L)^m : the π(s_i + t_i) are pairwise vertex-disjoint}.

*Inclusion–exclusion.* Let χ_ij be the indicator that π(s_i + t_i) and π(s_j + t_j) share a vertex. Expand

  Π_{i<j}(1 − χ_ij) = Σ_Γ (−1)^{|Γ|} Π_{ij∈Γ} χ_ij,

where Γ runs over graphs on {1..m}. The sum over t factorises over the connected components B of Γ.

*Claim.* For a connected Γ_B,

  Σ_{t_B} Π_{ij∈Γ_B} χ_ij = p · Z_B,

where Z_B is the number of tuples (t̃_i)_{i∈B} in Z², normalised by t̃_{b0} = 0, such that the shapes s_i + t̃_i meet in Z² along every edge of Γ_B. In particular Z_B does not depend on L.

Proof of the claim: the map "reduce mod L" from the Z²-tuples to the G-tuples with t_{b0} = 0 is a bijection.

- **Injective.** Suppose two lifts differ, ℓ_i = t̃'_i − t̃_i ∈ L. Take i with ℓ_i ≠ 0 adjacent in Γ_B to j with ℓ_j = 0. The triangle inequality gives |ℓ_i| ≤ diam s_i + diam s_j ≤ |s_i| + |s_j| ≤ λ. Equality would force both shapes to be paths making up all k = λ edges, so the nullity would be 0. Hence |ℓ_i| < λ, so ℓ_i = 0, a contradiction.
- **Surjective.** Lift along a spanning tree of Γ_B. The union of the lifted shapes is connected with at most k edges. A G-coincidence x ≡ y (mod L) between two of its points with x ≠ y would need |x − y| = λ = k. That forces the union to be a path, which again means nullity 0. So every G-coincidence is a genuine coincidence in Z².

Adding the factor p for the translation of t_{b0} proves the claim.

*Conclusion.* W_k(p) = Σ_m (1/m!) Σ_{shapes} Σ_Γ (−1)^{|Γ|} Π_B p·Z_B is a polynomial in p with coefficients independent of L. ∎

**Numerical check (`check_lemma.cpp`, `check_lemma.py`).** I enumerated all nullity-1 edge sets by brute force, for p ∈ {13, 17, 20, 24, 29, 30} with k ≤ min(λ,6) and for p = 37 with k ≤ min(λ,7). In every case c_k − [k=λ]E_λ took a single value over all q with λ(q) ≥ k. For example:
- W_4 = p;
- W_5 = p(2p − 4);
- W_6(29) = 41557, W_7(37) = 2030190.

## 5. Lemma 2 (shortest essential cycles)

**Lemma 2.** E_λ(L) = (p/λ) Σ_{±(a,b) ∈ S(L)} C(λ, |a|).

**Proof.** An essential cycle of length λ has a class v with |v| = λ (F1, minimality). Each lift from a fixed lift of a vertex is a monotone lattice path to x + v, and there are C(λ,|a|) such paths.

Every such path projects to a simple cycle: two of its vertices at path distance d with 0 < d < λ differ by a vector of norm d < λ, which is not in L.

Count triples (cycle, oriented in class v, starting vertex). This gives p·C(λ,|a|) per class, and each oriented cycle has λ starting points. Each unoriented cycle has exactly one orientation in class v rather than −v. ∎

## 6. Theorem

**Theorem.** Let p ≥ 3, gcd(p,q) = 1, and λ = λ(L_q). Assume

  (H)  λ² < p, and the shortest vector (a,b) of L_q satisfies gcd(a,b) = 1.

Then for every q' coprime to p:

  T(G(p,q')) = T(G(p,q)) ⇒ q' ≡ ±q^{±1} (mod p).

In particular the same holds for the Bollobás–Riordan polynomial: Conjecture 2 holds for every such q.

**Proof.**

1. *Equal systoles.* Let L = L_q, L' = L_{q'}, λ' = λ(L'). T determines all c_k. If λ' < λ, then Lemma 1 for L' at k = λ' gives c_{λ'}(L') = W_{λ'}(p) + E_{λ'}(L') > W_{λ'}(p). Lemma 1 for L at the same k < λ gives c_{λ'}(L) = W_{λ'}(p). This is a contradiction, and symmetrically λ' > λ is impossible. So λ' = λ and E_λ(L) = E_λ(L').
2. *Unique shortest pairs.* Two independent vectors of L of norm λ would have determinant a non-zero multiple of p. But |a1 b2 − a2 b1| ≤ |v1||v2| = λ² < p. So S(L) = {±(a,b)}, and likewise S(L') = {±(a',b')}.
3. *Same coordinates.* By Lemma 2, C(λ,|a|) = C(λ,|a'|). Since C(λ,·) is symmetric and strictly increasing on [0, λ/2], {|a'|,|b'|} = {|a|,|b|}. So some g ∈ D4 has g(a,b) = (a',b').
4. *Same lattice.* gL is an index-p lattice of the form L_{q''} with q'' ∈ {±q^{±1}}, and it contains the vector (a',b'). This vector is primitive in Z² (its gcd equals gcd(a,b) = 1). Then Z²/Z(a',b') ≅ Z has exactly one subgroup of index p, so there is exactly one index-p lattice containing (a',b'). Hence L_{q''} = L', and q' ≡ q'' because (−q',1) ∈ L_{q''} forces q'' ≡ q'. ∎

**Corollaries.**
- **(a) Prime p.** gcd(a,b) = 1 is automatic. Write v = m·v0 ∈ L with m ≥ 2 and v primitive in L. Then m ≤ λ < p, so v0 ∈ L, a contradiction. So Conjecture 2 holds for every prime p and every q with λ(q)² < p.
- **(b) Degenerate families.** The theorem covers:
  - q ≡ ±1 (λ = 2, v = (1,∓1)) for p ≥ 5;
  - q ≡ ±2^{±1} (λ = 3, v = (2,∓1)) for p ≥ 10;
  - q ≡ ±3^{±1} (λ = 4, v = (3,∓1)) for p ≥ 17.
- **(c) The family q = p/2 ± 1 with 4 | p, p > 16.** Here v = (2,2) is not primitive, so the theorem does not apply directly, but the same proof works. Steps 1–3 give S(L') = {±(2,±2)}. Then 2 + 2q' ≡ 0 or 2 − 2q' ≡ 0 (mod p), so q' ≡ ±1 (mod p/2), that is q' ∈ {±1, p/2 ± 1}. The value q' = ±1 has λ = 2 and is excluded. So q' ≡ p/2 ± 1, which is the orbit of q.

**Coverage (`coverage.py`).** Share of orbits satisfying (H):

| range of p | prime p | all p |
|---|---|---|
| p < 200 | 0.604 | 0.496 |
| 200 ≤ p < 1000 | 0.606 | 0.479 |
| 1000 ≤ p < 3000 | 0.608 | 0.474 |

## 7. What remains

1. **Lattices with λ² ≥ p.** These may have 2–4 shortest pairs. Two independent shortest vectors then form a basis with |det| = p. In that case Σ C(λ,|a_i|) can collide with a single binomial; for example p = 17, where 2·C(5,1) = C(5,2).
   - (λ, M_λ, M_{λ+1}) with M_k = Σ_{|v|=k} C(k,|a_v|) separated all orbits for prime p < 400 (`sys2.py`). The argument of Lemmas 1–2 seems likely to extend to k ≤ λ+1 to make M_{λ+1} available, but this was not proved and the separation is not proved.
2. **Composite p with a non-primitive shortest vector m(c,d), m ≥ 2.** (λ, E_λ) does not determine the lattice, for example (4,4) vs (−4,4) at p = 40. Longer cycle data would be needed. An even-subgraph (Ising) version of Lemma 1 should hold for k < 2λ, because Eulerian shapes are 2-edge-connected; this is not proved.
3. **Lean.** `draft.lean` contains a compiling formal statement of Conjecture 2:
   - the Heegaard multigraph G(p,q) with its toroidal rotation system;
   - boundary components counted via face-permutation orbits;
   - rank and nullity via connected components;
   - R ∈ ℤ[x,y,z].

   The proof is `sorry`. Formalising Lemma 1, the inclusion–exclusion over placements, is a substantial project. `check_rot.py` confirms that the rotation system gives f(E) = p (a cellular torus).

## 8. Files

- `check_lemma.cpp`, `check_lemma.py`: brute-force check of Lemmas 1–2.
- `coverage.py`: coverage of (H).
- `sys.py`, `sys2.py`: collisions of the systole invariants.
- `check_rot.py`: check of the rotation system.
- `draft.lean`: the formal statement.

## 9. Second agent: counterexample search (rigorous finite verification)

**Result.** For every p with 3 <= p < 9000 and all q, q' coprime to p in different orbits {+-q^{+-1}}, the spanning-tree numbers differ: tau(G(p,q)) != tau(G(p,q')). Since tau = T(1,1) = R(1,0,1,1), the Tutte polynomials, and hence the Bollobas-Riordan polynomials, differ. **So Conjecture 2 holds for all p < 9000.** That is 6,169,599 orbits, and no counterexample exists in this range.

**Method (`tau_mod.cpp`, output in `tau_mod_output.txt`).** The Laplacian of the circulant C_p(1,q) (with multi-edges when q = +-1) has eigenvalues 4 - w^j - w^{-j} - w^{jq} - w^{-jq}, where w runs over the p-th roots of unity. The matrix-tree theorem gives

  p * tau = prod_{j=1}^{p-1} (4 - w^j - w^{-j} - w^{jq} - w^{-jq}).

This is an identity in Z[w], so it can be reduced modulo a prime ideal over a prime l = 1 (mod p).

- The program picks a prime l = 1 (mod p) near 2^61 (Miller-Rabin with the first 12 primes as bases, which is deterministic for 64-bit integers).
- It takes a primitive p-th root of unity w in F_l and evaluates the product in F_l for one representative q of each orbit.
- Distinct residues certify distinct tau, because p < l is invertible.
- Residue classes containing more than one orbit are re-tested with a second prime near 2^60. No class with two orbits survived, for any p < 9000.

**Checks.**
- Representatives are taken as min(q, p-q, q^{-1}, p-q^{-1}).
- Exact Kirchhoff determinants (Fractions) for p < 40 confirm two things: tau is constant on orbits and separates them.
- The modular residues agree with the exact tau for (13,5), (37,11) and (30,7).

**Consequence.** No two non-equivalent lens spaces L(p,q) with p < 9000 even share the Laplacian spectrum of their Heegaard graphs, since the spectrum determines tau.

**Prior art, revisited.** I read the arXiv texts math/0512332 (Garijo-Gitler-Marquez-Revuelta) and math/0512334 (Garijo-Marquez-Revuelta), which cite both locally-grid Tutte-uniqueness papers.
- math/0512334 says the cross-checking of all pairs of locally grid graphs "has been done for locally grid graphs in [7]" (Garijo-Marquez-Revuelta, Ars Combin.).
- The CORE abstract of [7] (seen only as a search extract) says "most" locally grid graphs are Tutte unique.
- I could not read [7] or the 2003 Discrete Math. paper themselves.

**Which G(p,q) are locally grid.** My own derivation, not checked against those papers: G(p,q) is locally grid iff L_q has no nonzero vector of l1-norm <= 4 and none of (+-3,+-2), (+-2,+-3). Equivalently, q avoids the orbits of 1, 2, 3 and 3/2, and q != p/2+-1.

**Conditional claim.** If [7] proves Tutte uniqueness of every toroidal locally grid graph, then with Theorem 23 of the source the conjecture follows for all those q. What would remain is the degenerate orbits listed above:
- the orbits of 1, 2 and 3, and p/2+-1, are handled by Section 6 for large p;
- the orbit of 3/2 is also covered by Section 6 for p > 25: the primitive vector (3,2) has norm 5 and 25 < p;
- small p are covered by the computation above.

This is **unverified**, because the full text of [7] was not available here.
