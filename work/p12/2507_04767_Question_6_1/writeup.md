# Question 6.1 of "Billiards and Hofer's Geometry": the map AP → completion of BM is injective

**Source.** M. Berezovik, K. Kliakhandler, Y. Ostrover, L. Polterovich, *Billiards and Hofer's Geometry*,
arXiv:2507.04767v3 (16 Oct 2026), Question 6.1: "Is the map AP → \overline{BM} injective?"

**Verdict.** Yes. The proof below quotes Theorems 3.1, 4.2 and 4.5 of the paper only for the existence of the map
and the approximation property of Step 0. The Lean file `solution.lean` proves injectivity for every map with that
approximation property; it also proves the positivity of displacement energy used in Step 3 (see "Lean"). The
argument has not been refereed.

## Setting

S¹ = R/Z and A = S¹×(−1,1), with closure Ā. B is the set of marked billiard tables, that is, counterclockwise
arc-length parametrized smooth closed convex curves γ: S¹ → R² of length 1 with positive curvature. Its billiard
map is ψ_γ(q,p) = (Q,P), where p = ⟨u,γ'(q)⟩, P = ⟨u,γ'(Q)⟩, u = (γ(Q)−γ(q))/|γ(Q)−γ(q)|.
P is the set of marked convex polygons of perimeter 1, regarded as counterclockwise arc-length curves
β: S¹ → R². AB = B/SE(2) and AP = P/SE(2). BM carries the Hofer metric d_H (it contains all the maps ψ_γ).
The map in question is the composition AP → \overline{AB} → \overline{BM}. The first arrow Ψ is that of
Theorem 4.2; the second is the extension of the 4-Lipschitz map [γ] ↦ ψ_γ of Theorem 3.1.
We identify R² with C. "Edge" always means open edge, a parameter interval of S¹.

**Theorem.** Let β₁, β₂ ∈ P, and let α_i, α'_i ∈ B converge uniformly to β₁ and β₂. If
d_H(ψ_{α_i}, ψ_{α'_i}) → 0, then β₁ = Tβ₂ for some T ∈ SE(2).

**Corollary (answer to Question 6.1).** AP → \overline{BM} is injective.

## Step 0. The Theorem implies the Corollary

*Claim: for every β ∈ P there are α_i ∈ B with α_i → β uniformly and [α_i] → Ψ([β]) in \overline{AB}.*

Suppose first that β(0) is not a corner. Then Ψ([β]) is the limit of the classes of the normalized corner
smoothings γ̃_s ∈ C (Theorem 4.5), where C is the set of smooth convex, not necessarily strictly convex, curves
with metric d_C. As s → 0, γ̃_s → β uniformly with a suitable centre of homothety, since the smoothing changes β only
in O(s)-neighbourhoods of the corners and changes lengths by O(s). B is d_C-dense in C, so choose α_s ∈ B with d_C(α_s, γ̃_s) < s.
The proof of Lemma 5.1 applies verbatim in C and gives max|α_s − γ̃_s| ≤ d_C(α_s, γ̃_s). So α_s → β
uniformly and [α_s] → Ψ([β]).

If β(0) is a corner, the paper defines Ψ([β]) = lim_{r→0} Ψ([β(·+r)]). Take r_k → 0 with β(r_k) not a corner.
By the first case choose α_k ∈ B within 1/k of β(·+r_k) uniformly and with [α_k] within 1/k of Ψ([β(·+r_k)]).
Since β is 1-Lipschitz, max|α_k − β| ≤ 1/k + |r_k| → 0, and [α_k] → Ψ([β]). This proves the claim.

If [β₁] and [β₂] have the same image in \overline{BM}, take such sequences α_i, α'_i. Then ψ_{α_i} and ψ_{α'_i}
converge in \overline{BM} to the same point, so d_H(ψ_{α_i}, ψ_{α'_i}) → 0, and the Theorem gives [β₁] = [β₂]. ∎

## Step 1. Convergence of tangents

**Lemma 1.** Let α_i ∈ B converge uniformly to β ∈ P. Then α_i' → β' uniformly on compact subsets of each edge.

*Proof.* Let [a,b] lie in an edge, on which β' = e, and let a < a₁ < b₁ < b. We prove convergence on [a₁,b₁]; since a, b
are arbitrary this suffices. The average of ⟨α_i',e⟩ over [a,a₁] is ⟨α_i(a₁)−α_i(a),e⟩/(a₁−a) → 1. So there is
t_i ∈ [a,a₁] with α_i'(t_i) → e, and likewise t_i' ∈ [b₁,b] with α_i'(t_i') → e. Write α_i' = e^{iθ_i} with
θ_i: R → R continuous. It is increasing because the curvature is positive, and θ_i(t+1) = θ_i(t)+2π. Normalize so that
θ_i(t_i) → arg e. Then θ_i(t_i') = arg e + 2πk_i + o(1), and by monotonicity k_i ∈ {0,1} for large i.

Suppose k_i = 1 for infinitely many i. For these i, θ_i runs over [t_i', t_i+1] from arg e + 2π + o(1) to
arg e + 2π + o(1), so α_i' → e uniformly on [b,a+1]. Hence β has direction e there too, and β' = e at all
non-corner points of S¹. This contradicts ∫_{S¹} β' = 0. So k_i = 0 for large i, and by monotonicity
θ_i = arg e + o(1) uniformly on [t_i,t_i'] ⊃ [a₁,b₁]. ∎

## Step 2. Convergence of billiard maps at good points

For β ∈ P call (q,p) ∈ A *good* if q lies in an edge and the ray from β(q) in the direction u with
⟨u,β'(q)⟩ = p, pointing to the interior side, leaves the polygon at a point β(Q) of another edge. Let G_β be the set of good
points, and define ψ_β(q,p) = (Q,P) on G_β with P = ⟨u,β'(Q)⟩.
* G_β is open and ψ_β is continuous on it, because the ray crosses the edge containing β(Q) transversally.
* G_β is dense: for each q in an edge, only finitely many p are not good, namely the directions of the corners not
  on that edge.

**Lemma 2.** Let α_i ∈ B converge uniformly to β ∈ P. Then ψ_{α_i} → ψ_β uniformly on compact subsets of G_β.

*Proof.* Since ψ_β is continuous on the open set G_β, it is enough to show: if (q_i,p_i) → (q,p) ∈ G_β, then
(Q_i,P_i) := ψ_{α_i}(q_i,p_i) → ψ_β(q,p) = (Q,P). It suffices to find in every subsequence a further
subsequence with this property, so assume Q_i → Q* ∈ S¹. Let u_i be the unit chord vectors.

*Case Q\* = q.* The short arc between q_i and Q_i eventually lies in a compact part of the edge containing q, so by Lemma 1
α_i' = β'(q) + o(1) uniformly on it. The chord α_i(Q_i) − α_i(q_i) is ± the integral of α_i' over that arc, so
u_i = ±β'(q) + o(1), and p_i = ⟨u_i,α_i'(q_i)⟩ accumulates only at ±1. This contradicts p_i → p ∈ (−1,1).

*Case Q\* ≠ q.* By uniform convergence and equicontinuity (all α_i are 1-Lipschitz), α_i(q_i) → β(q) and α_i(Q_i) → β(Q*) ≠ β(q).
So u_i → u* = (β(Q*)−β(q))/|β(Q*)−β(q)|, and by Lemma 1 p = lim⟨u_i,α_i'(q_i)⟩ = ⟨u*,β'(q)⟩. By convexity u*
points to the closed interior side of the edge at q, and p ≠ ±1, so u* is the vector u in the definition of ψ_β(q,p).
The open segment from β(q) to β(Q*) has direction not tangent to the edge, so it lies in the interior of the polygon, and
the ray leaves the polygon at β(Q*). Hence Q* = Q. As Q lies in an edge, Lemma 1 gives
P_i = ⟨u_i,α_i'(Q_i)⟩ → ⟨u,β'(Q)⟩ = P. ∎

## Step 3. ψ_{β₁} = ψ_{β₂} on G := G_{β₁} ∩ G_{β₂}

G is open and dense in A. Suppose ψ_{β₁}(x) ≠ ψ_{β₂}(x) for some x ∈ G. By continuity there is an open disc U ∋ x
with compact closure Ū ⊂ G such that ψ_{β₁}(Ū) and ψ_{β₂}(Ū) are disjoint. They are compact, so by Lemma 2 (applied to
α_i → β₁ and to α'_i → β₂), ψ_{α_i}(Ū) ∩ ψ_{α'_i}(Ū) = ∅ for all large i. Put φ_i = ψ_{α'_i}^{-1}ψ_{α_i} ∈ Ham(A,∂A).
Then φ_i(U) ∩ U = ∅. By Remark 2.9, d_H(id,φ_i) ≥ ẽ(U) > 0, where ẽ(U) is the displacement energy of U in A.

On the other hand d_H(id,φ_i) = d_H(ψ_{α'_i},ψ_{α_i}). Indeed, if ψ_s is a Hamiltonian path from ψ_{α'_i} to ψ_{α_i}
with Hamiltonian H_s, then ψ_{α'_i}^{-1}ψ_s is one from id to φ_i with Hamiltonian H_s∘ψ_{α'_i}. This has the same
oscillation, and extends continuously by 0 to ∂A because ψ_{α'_i} is a homeomorphism of Ā. The converse is the same. So
d_H(ψ_{α_i},ψ_{α'_i}) ≥ ẽ(U) > 0 for all large i, contradicting the hypothesis. ∎

## Step 4. Recovering the marked polygon

This adapts the proof of Lemma 3.4. It starts from a non-corner parameter instead of 0, so the case where a marked point is
a corner needs no separate treatment.

Choose q ∈ S¹ in an edge E₁ of β₁ and in an edge E₂ of β₂ (only finitely many parameters are excluded). Replace β₂ by Tβ₂
with T ∈ SE(2) so that β₁(q) = β₂(q) = 0 and β₁'(q) = β₂'(q) = 1. This does not change ψ_{β₂}. The set F of p ∈ (−1,1)
with (q,p) ∉ G is finite.

For p = cos φ ∉ F with φ ∈ (0,π), Step 3 gives a common value (Q,P) = ψ_{β₁}(q,p) = ψ_{β₂}(q,p). The chord
direction is u = e^{iφ} for both polygons. At Q the chord leaves each polygon transversally, so β_j'(Q) = e^{i(φ+θ)},
where θ ∈ (0,π) and cos θ = P. Hence β₁'(Q) = β₂'(Q).

Which Q arise? Each Q outside the closure of E₁ and not a corner of β₁ is hit, for β₁, by exactly one p(Q) ∈ (−1,1),
and different Q have different p(Q), since a ray from β₁(q) leaves the polygon only once. So all but finitely many
Q ∉ E₁ have p(Q) ∉ F, and

  β₁'(Q) = β₂'(Q) for all but finitely many Q ∈ S¹∖E₁.

By symmetry the same holds for all but finitely many Q ∈ S¹∖E₂. On E₁ ∩ E₂ both derivatives equal 1. These three sets
cover S¹, so β₁' = β₂' except at finitely many points. Since β₁(q) = β₂(q), integration gives β₁ = β₂. ∎

This proves the Theorem and, with Step 0, the Corollary.

## Remarks

1. The only property of the approximating tables that is used is uniform convergence of the arc-length curves. So the
   Theorem holds for *any* tables converging to the polygons, not only the corner smoothings of Theorem 4.2.
2. The Corollary implies Theorem 4.6 of the paper, since the map factors through \overline{AB}.
3. The argument gives no quantitative lower bound for the Hofer distance.
4. What is quoted, not reproved: existence and choice-independence of the map (Theorems 3.1, 4.2, 4.5, and density of B in C),
   and positivity of the displacement energy of nonempty open sets in A (Remark 2.9, after Lalonde–McDuff).

## Numerical sanity check (not part of the proof)

`check_convergence.py` tests Lemma 2 on one irregular pentagon, approximated by the level sets of
(Σ_i ⟨n_i,x⟩_+^m)^{1/m}, at 200 random good points with q and Q at parameter distance > 0.02 from corners:

| m | C⁰ distance | max error in Q | max error in P |
|---|---|---|---|
| 20 | 4.1e-3 | 1.9e-2 | 1.6e-1 |
| 80 | 1.0e-3 | 1.8e-3 | 4.7e-6 |
| 320 | 2.6e-4 | 4.5e-4 | 2.9e-12 |
| 1280 | 6.4e-5 | 1.1e-4 | 1.9e-12 |
| 5120 | 1.6e-5 | 2.8e-5 | 1.9e-12 |

## Prior art

On 2026-12-25 v3 of the paper still lists the question as open. Web searches and the local lookup found no later
answer; arXiv:2602.12896 (open problems in billiards and quantitative symplectic geometry) has no text match for this
paper or its Hofer completion. A GitHub issue search for the topic gave nothing relevant, but most GitHub topic queries hit a rate limit. Not searched: Zenodo, the Palomar registry, Semantic Scholar.

## Lean

`solution.lean` is a complete formal proof (@@STATUS@@). `Statement` reads: every map
J: AP → completion of (BM, d_H) such that each J[β] is the limit of billiard maps ψ_{α_n} of smooth tables α_n → β in C⁰
is injective. What is and is not formalized:

* Formalized: tables, marked polygons (corner markings allowed), AP as a quotient by SE(2), Hamiltonian paths, Hofer length, d_H as
  a pseudometric on BM, and Mathlib's completion of BM. Maps of the annulus are written as equivariant maps of
  its universal cover R×[-1,1]. BM is the set of maps joined to ψ_D by a Hamiltonian path, which is ψ_D·Ham(A,∂A).
* Not formalized: that the paper's map exists (Theorems 3.1, 4.2, 4.5) and has the property in the hypothesis on J
  (Step 0 above). So the file does not itself show that such a J exists.
* Sanity checks in the file: the circle is a table, its billiard map is ψ_D(q,p) = (q + arccos(p)/π, p), and ψ_D ∈ BM.

The formal proof differs from the text above in three places.

**Positivity of displacement energy.** Instead of quoting Lalonde–McDuff, the file proves: for y₀ ∈ R×(-1,1) and r > 0 there
is c > 0 such that every Hamiltonian path from f to g of length < c admits x with f(x), g(x) both within r of y₀.
Suppose no such x exists. After a cutoff, H_s has compact support in the plane and its flow moves the ball B(y₀,r/2) off B(y₀,r).
Let K ≥ 0 be a small bump at y₀ with |∇K| ≤ r/8, supported in B(y₀,r/4). On closed discrete loops (q_i,p_i), i ∈ Z/(N+1), put
  F(q,p) = Σ p_i(q_{i+1} − q_i) − (1/N) Σ_{i<N} H_{i/N}(q_{i+1},p_i),  k(q,p) = K(q_0,p_N).
1. If k ≠ 0 at a loop, then |∇(F + tk)| ≥ δ > 0 for all t ∈ [0,1]. Otherwise the loop is an almost closed discrete orbit; by a
   discrete Gronwall estimate the flow would take a point of B(y₀,r/2) back near y₀.
2. So following −k∇(F+tk)/|∇(F+tk)|² for t ∈ [0,1], in small Euler steps, gives for each η > 0 a continuous map Θ at bounded distance from the
   identity with F∘Θ + k∘Θ ≤ F + η.
3. The quadratic part Σ p_i(q_{i+1} − q_i) is ≤ 0 on E = {p = const − Dq} and ≥ 0 on {p = const + Dq, q_0 = a, p_N = b}, where (Dq)_i = q_{i+1} − q_i.
   By Brouwer's theorem Θ(E) meets the second set for (a,b) = y₀.
4. Hence K(y₀) ≤ 2·(1/N) Σ max|H_{i/N}| + η. Letting N → ∞ and η → 0, K(y₀) ≤ 2∫ osc H_s ds.
Brouwer's theorem is not in Mathlib and is proved in the file (Milnor–Rogers volume argument).

**Tangents.** Lemma 1 is proved by compactness: a limit e' of tangents α_n'(t_n), t_n → t, satisfies e' × (β(s) − β(t)) ≥ 0 for all s,
and differentiability of β at the non-corner t forces e' = β'(t). No turning number is needed.

**Recovery.** Fix a common non-corner Q and use chords ending at Q. No openness or density of good points is needed: the energy
estimate gives points x_n whose images under both billiard maps tend to the same (Q,P), and the limits of the two chords
have the same starting parameter q and the same angles at both ends.

## References

* M. Berezovik, K. Kliakhandler, Y. Ostrover, L. Polterovich, *Billiards and Hofer's Geometry*, arXiv:2507.04767v3.
* F. Lalonde, D. McDuff, *The geometry of symplectic energy*, Ann. of Math. 141 (1995), 349–371 (cited via the paper).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, Section 12.3 (cited via the paper).
