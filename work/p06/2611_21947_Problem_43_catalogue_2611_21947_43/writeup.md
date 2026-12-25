# The projective Banach-Mazur distance differs from the Banach-Mazur distance on symmetric bodies

**Source.** M. Lassak, S. J. Szarek, *Banach-Mazur distance and related methods of comparing convex bodies*, arXiv:2611.21947v1, Section 9.3, Problem 43.

**Statement.** C^n is the set of convex bodies in E^n, M^n the centrally symmetric ones.

- (1) d_BM(C,D) = inf{λ : D ⊂ a(C) ⊂ h_λ(D)}, a an affine transformation, h_λ a homothety of positive ratio λ.
- (81) For u ∈ GL(n+1) with ⟨u e₀,e₀⟩ = 1, Φ(x) = ux/⟨ux,e₀⟩ on E^n = {1}×R^n, defined except at points sent to infinity.
- (82) d_π(C,D) = inf{λ : Φ(D) ⊂ Ψ(C) ⊂ h_λ(Φ(D))}, Φ, Ψ projective with Φ(D) ⊂ E^n.

Problem 43 ("Prove or give a counterexample"): if C, D ∈ M^n, is d_π(C,D) = d_BM(C,D)?

**Verdict.** No, already for n = 2, with two polygons symmetric about the origin and two explicit projective maps that are regular on the bodies. Checked in Lean (`solution.lean`, id `own_arXiv_2611_21947_Problem_43_4f81b7d9`).

## Theorem 1

Let D = [-1,1]² and C = {|x₁| ≤ 1, |x₂| ≤ 1, |x₁-x₂| ≤ 1} (an affine regular hexagon). Then

  d_π(C,D) ≤ 1.21 < √2 ≤ d_BM(C,D).

(The known value is d_BM(C,D) = 3/2, due to Stromquist; it is not used.)

### Upper bound

Write T(t) = {z : z₁, z₂ ≥ 0, z₁+z₂ ≤ t}, σ = z₁+z₂ and 1 = (1,1). Put

  Φ(x) = (x+1)/(1 + (5/11)(x₁+x₂)),  Ψ(x) = (121/105)(x+1)/(1 + (10/21)(x₁+x₂)).

Both come from u(t,x) = (t + k(x₁+x₂), c(x + t·1)), which is invertible as c ≠ 0 and 2k ≠ 1, and ⟨u e₀,e₀⟩ = 1. On both bodies x₁+x₂ ≥ -2, so the denominators are at least 1/11 and 1/21. With y = x+1 and s = y₁+y₂,

  Φ = (11/5) y/(1/5+s),  Ψ = (121/50) y/(1/10+s).

1. *Φ(D) ⊂ T(11/5) and Ψ(C) ⊂ T(121/50)*, because y ≥ 0 and s/(δ+s) < 1.
2. *T(2) ⊂ Φ(D).* For z ∈ T(2) let r = (1/5)/(11/5-σ), so 0 < r ≤ 1, and y = rz. Then 0 ≤ y_i ≤ 2, and 1/5+s = (11/5) r, so the image of x = y-1 is z.
3. *T(11/5) ⊂ Ψ(C).* For z ∈ T(11/5) let r = (1/10)/(121/50-σ), so 0 < r ≤ 5/11, and y = rz. Then y ≥ 0 and y₁+y₂ ≤ 1, so x = y-1 is in C, and 1/10+s = (121/50) r, so the image of x is z.

Hence Φ(D) ⊂ T(11/5) ⊂ Ψ(C) ⊂ T(2.42) = 1.21·T(2) ⊂ 1.21·Φ(D), and λ = 1.21 is admissible with the homothety centred at 0.

### Lower bound

Let D ⊂ a(C) ⊂ h_λ(D) with a affine, L its linear part, U = L(1,0), V = L(0,1).

(i) *Determinant lemma.* If |a|,|b|,|a+b| ≤ l and |c|,|d|,|c+d| ≤ l then |ad-bc| ≤ l². If ab ≥ 0, then |ad-bc| ≤ l(|a|+|b|) = l|a+b| ≤ l². If a ≥ 0 ≥ b, then for a+b ≥ 0 we have ad-bc = (a+b)d + (-b)(c+d), of absolute value at most l((a+b)-b) = la ≤ l²; for a+b ≤ 0 we have ad-bc = a(c+d) + (-(a+b))c, of absolute value at most l(a-(a+b)) = l(-b) ≤ l². The case a ≤ 0 ≤ b follows by changing the signs of (a,b).

(ii) The points ±(1,0), ±(0,1), ±(1,1) are in C. Coordinates of two points of h_λ(D) differ by at most 2λ, so |U_i|, |V_i|, |U_i+V_i| ≤ λ for i = 1, 2. By (i), |det(U,V)| ≤ λ².

(iii) Let (1,1), (-1,-1), (1,-1), (-1,1) be the images of q₁, q₂, q₃, q₄ ∈ C. By symmetry and convexity f = (q₁-q₂)/2 and g = (q₃-q₄)/2 are in C, and Lf = (1,1), Lg = (1,-1). Applying (i) with l = 1 to (f₁,-f₂) and (g₁,-g₂) gives |det(f,g)| ≤ 1.

(iv) 2 = |det(Lf,Lg)| = |det(f,g)|·|det(U,V)| ≤ λ², so λ ≥ √2. ∎

## What happens in general

The following is proved here on paper only; it is not in the Lean file.

**Theorem 2.** For every n ≥ 1 and all n-dimensional polytopes P, Q in E^n, d_π(P,Q) = 1.

*Proof.* d_π ≥ 1 by volume. Take a complete flag of faces F₀ ⊂ F₁ ⊂ … ⊂ F_n = P. For i = 1,…,n choose an affine function y_i on E^n that is 0 on aff F_{i-1} and positive on F_i \ F_{i-1} (F_{i-1} is a facet of F_i). The y_i are affine coordinates with origin F₀. Put y₀ = 1. A vertex w of P in F_i \ F_{i-1} has y_i(w) > 0 and y_j(w) = 0 for j > i, and each i = 0,…,n occurs. For t > 0 set

  Φ_t(x) = (t^j y_j(x))_{j=0..n} / Σ_j t^j y_j(x),

with values in the hyperplane H = {Σ z_j = 1} of R^{n+1}, identified affinely with E^n. For large t the denominator is positive at every vertex, hence on P, and Φ_t(w) → e_i. Thus Φ_t(P), the convex hull of the points Φ_t(w), tends to the simplex T = conv(e₀,…,e_n). The denominator at the origin of E^n is a polynomial in t with constant term 1, so it is nonzero except for finitely many t, and the normalisation ⟨u e₀,e₀⟩ = 1 can be reached by scaling u.

Do the same with Q and Ψ_t. With homotheties about the centroid of T and any η ∈ (0,1), for large t both images lie between (1-η)T and (1+η)T. Shrink the image of P by ρ = (1-η)/(1+η): then ρΦ_t(P) ⊂ (1-η)T ⊂ Ψ_t(Q) ⊂ (1+η)T ⊂ ρ^{-2}·ρΦ_t(P). So d_π(Q,P) ≤ ρ^{-2}, which tends to 1. ∎

**Consequences.**

- Problem 43 fails in every dimension n ≥ 2: take the square and the hexagon for n = 2, the cube and the cross-polytope for n ≥ 3. They are not affinely equivalent and the infimum (1) is attained, so d_BM > 1 = d_π. For n = 1 both distances are 1.
- Problem 44 (is the infimum in (82) always attained?) also has a negative answer: for the square and the hexagon the infimum is 1, and λ = 1 would give Φ(D) = Ψ(C), impossible since these images have 4 and 6 vertices.
- So d_π vanishes logarithmically between any two polytopes and does not separate projective classes. The underlying fact, that the space of projective classes of convex bodies is not Hausdorff, is classical (Benzécri).

## Verification

`verify.py` checks the two inclusions of Theorem 1 in exact rational arithmetic, and a numerical search over linear maps gives 1.50000 for d_BM(C,D), in agreement with 3/2 and with the bound √2.

`solution.lean` contains the definitions (1), (81), (82), the assertion of Problem 43 for all n ≥ 1 and all centrally symmetric convex bodies, and the proof of its negation through Theorem 1. The checker accepted it with the axioms propext, Classical.choice and Quot.sound only.

## Remarks on the reading of the problem

- The definition is taken literally: Φ and Ψ are independent and unrestricted apart from being defined on the bodies. The authors may want to change the definition in view of Theorem 2. Theorem 1 itself does not use a limit: it uses two fixed regular maps.
- In (82) the paper requires Φ(D) ⊂ E^n; we also require Ψ(C) ⊂ E^n, which is implicit in the inclusions.
- "Centrally symmetric" is read as symmetric about some point. The two bodies used are symmetric about 0, so the answer is the same under the narrower reading.

**Prior art.** No earlier answer was found by web search (extracts only) or in the trackers we hold a copy of. Several GitHub content searches were refused by rate limits, and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so novelty is not certain.

## Correction (December 25, 2026): follows from known results

Short deduction from section 4.5.2.1 of W. M. Goldman, 'Geometric Structures on Manifolds', AMS Graduate Studies in Mathematics 227 (2022), https://www.math.umd.edu/~wmg/gstom.pdf (projective images of a domain with a corner converge to a triangle)

Our file is a Lean-checked proof of this, not a new result in substance.

## References

- M. Lassak, S. J. Szarek, arXiv:2611.21947.
- W. Stromquist, *The maximum distance between two-dimensional Banach spaces*, Math. Scand. 48 (1981) (value 3/2; cited from secondary sources, not read).
- J.-P. Benzécri, *Sur les variétés localement affines et localement projectives*, Bull. SMF 88 (1960) (background, not read).
