# arXiv:2611.21947, Problem 29 (prob:rectangles): the answer is NO (counterexample in dimension 3)

## Source
"Banach-Mazur distance and related methods of comparing convex bodies", arXiv:2611.21947, Section 7.4, Definition 9, Theorem 31, Problem 29.

## Statement
Definition 9: for a class D of convex bodies, d^class_BM(C, D) = inf { lambda : D in D, h_lambda a homothety with positive ratio lambda, D ⊂ C ⊂ h_lambda(D) }.
K^n is the class of all rectangular parallelotopes in E^n (any orientation).
Theorem 31 (Lassak): d^class_BM(C, K^2) <= 2 for all planar convex bodies C.
**Problem 29.** Does this generalise to d^class_BM(C, K^n) <= n for every n and every convex body C in E^n? (Makeev asked the same question.)

The brief is accurate.

## Verdict
**Disproved.** For the tetrahedron T with vertices A=(0,0,0), B=(2,2,1), C=(0,-1,-1), D=(1,0,0) we have d^class_BM(T, K^3) > 3. Numerically the value is 53/17 ≈ 3.1176. That value is attained at the frame (0,2,-3), (2,3,2), (13,-6,-4), and multistart optimisation over SO(3) finds nothing lower. Only "> 3" is proved, and only "> 3" is used.

Lean: `solution.lean` was accepted by the checker as a disproof (`theorem solution : ¬ Statement`), id `own_arXiv_2611_21947_prob_rectangles_4c51cbe6`. The only axioms are propext, Classical.choice and Quot.sound.

## Proof
T = { v : λ_1, ..., λ_4 >= 0 } with
λ_1 = y - z, λ_2 = y - 2z, λ_3 = x - 2y + 2z, λ_4 = 1 - x + z.
These are the barycentric coordinates: they sum to 1, and λ_j vanishes on every vertex except one, V_j, where it equals 1 (V_1 = B, V_2 = C, V_3 = D, V_4 = A). Their gradients are q_1=(0,1,-1), q_2=(0,1,-2), q_3=(1,-2,2), q_4=(-1,0,1). Since x = Σ λ_j(x) V_j, we get Σ_j V_j q_j^T = I and Σ_j q_j = 0.

For a vector v put G(v) = Σ_j |q_j·v|. Put W(v) = max_k v·V_k − min_k v·V_k (the width of T in direction v, for unit v).

**Lemma 1 (inner box).** Let P = { x : |b_i·(x−c)| <= r_i, i=1,2,3 } with b an orthonormal frame and r_i > 0. If P ⊂ T, then Σ_i r_i G(b_i) <= 1.
*Proof.* For each j, the corner c − Σ_i r_i sign(q_j·b_i) b_i lies in P ⊂ T. So λ_j(c) − Σ_i r_i |q_j·b_i| >= 0. Summing over j and using Σ_j λ_j = 1 gives the claim.

**Lemma 2 (outer box).** If T ⊂ h(P) for a homothety h of ratio l > 0, then W(b_i) <= 2 l r_i.
*Proof.* h(P) has width 2 l r_i in direction b_i.

So for any admissible l, with F(b) := Σ_i W(b_i) G(b_i)/2, we get
F(b) <= Σ_i l r_i G(b_i) <= l.

**Lemma 3.** For every v, W(v) G(v) >= 2|v|^2. Equality holds only if v lies on one of three lines: LA = R(2,-1,-1), LB = R(0,2,-3) or LC = R(2,3,2).
*Proof.* Let p_j = v·V_j, let M and m be the maximum and minimum of the p_j, and put μ=(M+m)/2 and h=(M−m)/2 = W/2. From Σ V_j q_j^T = I and Σ q_j = 0 we get
|v|^2 = Σ_j (q_j·v)(p_j − μ) <= Σ_j |q_j·v| h = G W / 2.
Equality forces, for each j, either q_j·v = 0, or q_j·v > 0 with p_j = M, or q_j·v < 0 with p_j = m. Checking all 81 sign cases leaves only the three lines. These are the double normals of T. LA = R(2,-1,-1) is the perpendicular from vertex A to edge CD. LB is the common perpendicular of edges AD and BC. LC is the direction of edge BC. Lean checks the whole case analysis in lemma `core`.

**Lemma 4.** Among LA, LB, LC only LB and LC are orthogonal: (2,-1,-1)·(0,2,-3) = 1, (2,-1,-1)·(2,3,2) = −1 and (0,2,-3)·(2,3,2) = 0. So no orthonormal frame has all three vectors on these lines.

**Conclusion.** Each term of F(b) is >= 1 by Lemma 3. If F(b) = 3, every b_i would lie on one of the three lines, and Lemma 4 rules that out. So F > 3 on the compact set of orthonormal frames. F is continuous, so it attains a minimum μ > 3 there. Every admissible ratio l is then >= μ, so d^class_BM(T, K^3) >= μ > 3. The set of admissible ratios is non-empty: a small cube inside T and its homothetic copy of ratio 200 work. So the infimum is not the degenerate sInf ∅. T is a convex body: it is compact, convex and has nonempty interior.

## Verification code
- `check.py` and `search.py`: an exact rational enumeration of all candidate double-normal directions of T, of the valid ones, and of the orthogonal pairs and triples among them. The output is three double normals, one orthogonal pair and no orthogonal triple. It also computes the frame value 53/17.
- `numeric.py`: a numerical minimum over SO(3). It gives 3.11764705..., which is 53/17. This is evidence only.
- `solution.lean`: the full formal disproof, accepted by the checker.

## Formal statement (Lean)
- `IsRectangularParallelotope P`: there are an orthonormal basis b, a centre c and r_i > 0 with P = { x : |⟪b_i, x−c⟫| <= r_i for all i }.
- `ratios C`: the set of l > 0 such that some rectangular parallelotope P and some centre z satisfy P ⊂ C ⊂ homothety z l '' P.
- `dClassBM C`: sInf (ratios C).
- `Statement`: for all n >= 1 and all C convex, compact and with nonempty interior in EuclideanSpace ℝ (Fin n), dClassBM C <= n.

## What remains uncertain
Nothing in the disproof. The exact value 53/17 is supported only numerically. Problem 29 could still be asked in a weakened form, for example with a bound other than n.

## Prior art
- Ran cloud/prior.py: there were no hits that settle the problem.
- GitHub phrase searches hit the rate limit.
- Zenodo, Palomar and Semantic Scholar are blocked from this machine and were not searched.
- The survey (November 2026) lists the problem as open.
