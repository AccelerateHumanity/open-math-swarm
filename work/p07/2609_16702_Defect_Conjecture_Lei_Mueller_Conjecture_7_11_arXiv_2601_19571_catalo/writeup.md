# The Lei–Müller Defect Conjecture (arXiv:2601.19571, Conj. 7.11) is false

**Source.** A. Lei, K. Müller, *Iwasawa theory for abelian towers of digraphs*, arXiv:2601.19571, Conjecture 7.11. It is restated as the "Defect Conjecture" in D. Kundu, K. Müller, A. Newton, C. Stewart, Y. Wang, *Iwasawa theory of (directed) Cayley graphs*, arXiv:2609.16702v2 (§1, Def. 2.13).

**Statement.** Let X be a finite digraph (loops and multiple arcs allowed) with adjacency matrix A_X. Fix a prime p and τ ∈ Z_p^×. The constant Z_p-tower is defined as follows: X_m is the derived digraph X(Z/p^m, α_m), where α sends every arc to τ. Its vertex set is V(X) × Z/p^m, and it has one arc (v,g) → (w, g+τ) for each arc v → w. Put
- a(Y) = algebraic multiplicity of the eigenvalue 1 of A_Y (= −ord_{u=1} det(I − uA_Y)^{-1}),
- b(Y) = geometric multiplicity of 1 (= rank_Z coker(I − A_Y)),
- δ(Y) = a(Y) − b(Y).

*Conjecture 7.11:* if all X_m are strongly connected, then δ(X_m) = δ(X) for all m.

**Verdict: false; already refuted earlier by others, see "Uncertainty and prior art".** The counterexample is checked in Lean (solution.lean, checker PASS, id `own_arXiv_2601_19571_Conjecture_7_11_Defec_355514cd`).

## Mechanism
Let P be the cyclic shift by τ on Z/p^m. Then A_{X_m} = A_X ⊗ P. Since P is diagonalisable over C with eigenvalues μ_{p^m}, A_{X_m} is similar to the direct sum of ζA_X over ζ ∈ μ_{p^m}. Hence

  δ(X_m) = Σ_{ζ ∈ μ_{p^m}} (alg. mult. − geom. mult. of ζ^{-1} as an eigenvalue of A_X).

This is the content of Lemma 7.5 of Lei–Müller, specialised to the constant tower. So the defect jumps at level m as soon as A_X has a nontrivial Jordan block at a primitive p^m-th root of unity. Nothing in the hypotheses rules this out when |V(X)| ≥ φ(p^m).

## Counterexample (p = 2, any odd τ; Lean uses τ = 1)
Arcs v → w:

    A = [[0,0,0,1],
         [0,0,0,1],
         [1,1,0,1],
         [1,1,1,0]]

This is a simple digraph on {0,1,2,3}. Its arcs are 0→3, 1→3, 2→0, 2→1, 2→3, 3→0, 3→1, 3→2.
- The characteristic polynomial is x(x−2)(x+1)^2, and rank(A+I) = 3. So −1 has algebraic multiplicity 2 and geometric multiplicity 1.
- **δ(X) = 0.** Here det(I − A) ≠ 0, so a(X) = b(X) = 0.
- **All layers are strongly connected.** The closed walks 0→3→0 (length 2) and 0→3→2→0 (length 3) lift in X_m to paths (0,g) → (0,g+2) and (0,g) → (0,g+3). With p^m = k+1 we get 3 + 2k ≡ 1 mod p^m, so (0,g) reaches (0,g+1). Hence (0,g) reaches every (0,h). Every vertex has an arc path to vertex 0, and every vertex is reached from vertex 0 (via 3). So every X_m is strongly connected. This also follows from Lei–Müller Lemma 2.15, since the cycle lengths 2 and 3 are coprime.
- **δ(X_1) ≥ 1.** On X_1 (8 vertices), write vectors as pairs (x(·,0), x(·,1)). Let u = (1,1,−1,−1) and z = (−1,−1,3,0). Then Au = −u and (A+I)z = −u.
  - x = (u, −u) satisfies A_{X_1}x = x.
  - y = (z, −z) satisfies (A_{X_1} − I)y = x.

  So x and y are linearly independent vectors in the generalised 1-eigenspace, and a(X_1) ≥ 2. Solving A_{X_1}w = w by hand shows that every solution is a multiple of x, so b(X_1) ≤ 1. Hence δ(X_1) ≥ 1 > 0 = δ(X). In fact a = 2 and b = 1.

Exact sympy computation (verify.py) gives (a, b, δ) = (0,0,0), (2,1,1), (2,1,1), (2,1,1) for m = 0, 1, 2, 3, with τ = 1 and τ = 3. All layers are strongly connected.

The same script checks two further examples:
- A multigraph on 3 vertices for p = 2, A = [[0,0,1],[1,0,1],[1,2,0]], gives δ = 0,1,1,1.
- A simple digraph on 5 vertices for p = 3, A = [[0,0,1,1,0],[1,0,0,0,1],[0,1,0,1,0],[1,1,0,0,0],[1,0,0,1,0]], has characteristic polynomial (x−2)(x²+x+1)². It gives δ = 0, 2, 2 for m = 0, 1, 2, with τ = 1 and τ = 2, and all layers strongly connected.

So the conjecture also fails for odd p. Consistent with Lemma 7.9, all examples have |V(X)| ≥ p − 1 and the defect stabilises from m = 1 on.

## Lean formalisation (solution.lean)
- Digraphs are encoded by ℕ-valued adjacency matrices on a finite type. Our convention is the transpose of the paper's, which is harmless.
- `StronglyConnected` asks for a path of positive length between every ordered pair (TransGen). This is at least as strong as any reading of the paper's definition, so the disproof holds under every reading.
- `algMult` is the root multiplicity of 1 in the characteristic polynomial over ℚ. `geomMult` is finrank_ℚ of the 1-eigenspace. `defect` is their difference in ℤ.
- `constLayer p A τ m` is the derived digraph described above.
- `Statement` reads: ∀ p prime, ∀ r, ∀ A, ∀ τ ∈ Z_p with IsUnit τ, if all layers are strongly connected, then ∀ m, defect(layer m) = defect A.
- The proof proves `¬ Statement` with p = 2, τ = 1, m = 1. It uses `LinearMap.finrank_maxGenEigenspace_eq` to bound a from below. Only standard axioms are used.

## Uncertainty and prior art
- The counterexample is fully machine-checked, so the mathematical content is not in doubt.
- **Prior art.** cloud/prior.py found no tracker hits. Its GitHub search was partly blocked by rate limits. Zenodo, the Palomar registry and Semantic Scholar were blocked. Web searches found no counterexample.
- **Settled earlier (found after this write-up was first finished).** Issue #26521 of the public repository the-omega-institute/trureturing (opened 2026-11-04, https://github.com/the-omega-institute/trureturing/issues/26521) contains a complete mathematical outline of a refutation: for q = p^h, an explicit family of strongly connected digraphs with δ(X_m) = p^min(h,m), for every prime p, by the same spectral decomposition as above. It states that no kernel-checked proof is claimed, and a shallow clone of that repository (Dec 25 2026) shows none. The issue was last updated on 2026-12-20; whether its text changed since it was opened is not known. **Credit for the refutation therefore belongs to that project; nothing here may be described as the first refutation.** What this folder adds is a different, smaller counterexample, found independently, and a Lean proof accepted by our checker.

## References
- A. Lei, K. Müller, arXiv:2601.19571 (Def. 7.1, Lemmas 7.5 and 7.9, Conj. 7.11).
- D. Kundu, K. Müller, A. Newton, C. Stewart, Y. Wang, arXiv:2609.16702v2.
