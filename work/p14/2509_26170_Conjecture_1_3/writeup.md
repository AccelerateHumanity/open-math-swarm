# A counterexample to Conjecture 1.3 of arXiv:2509.26170

**Source.** X. Wang, Y.-L. Qin, B. Xia, *The existence of unexpected automorphisms in direct product graphs*, arXiv:2509.26170, Conjecture 1.3.

**Statement.** Let (Γ, Σ) be a nontrivial graph pair without loops, where Σ is bipartite. Then (Γ, Σ) is stable if and only if Γ is stable.

**Conventions (from the paper).** Graphs are finite, undirected, without multiple edges, possibly with loops. In Γ×Σ, (u,i) ~ (v,j) iff u ~ v and i ~ j. (Γ, Σ) is *stable* if Aut(Γ×Σ) = Aut(Γ)×Aut(Σ), acting componentwise; Γ is stable if (Γ, K₂) is. The pair is *nontrivial* if Γ, Σ are coprime connected twin-free graphs and exactly one of them is bipartite. *Coprime* means that no graph D of order > 1, loops allowed, satisfies Γ ≅ Γ'×D and Σ ≅ Σ'×D.

**Verdict.** The conjecture is false. The "only if" part is Theorem 1.4(a) of the paper; the "if" part fails for a loopless graph Γ on 12 vertices and Σ = P₄.

## The example

Let Δ have vertex set {0,1}², with (a,b) ~ (c,d) iff (a,d) ≠ (0,0) and (c,b) ≠ (0,0). So 11 is adjacent to all four vertices (itself included), 01 and 10 carry loops, 01 ≁ 10, and 00 is adjacent only to 11. This is the graph of Lemma 5.4 of Wang and Gao, arXiv:2606.02203. They show that Δ is stable and (Δ, P₄) is unstable, so the conjecture fails if Γ may have loops. They prove the conjecture when all direct-prime factors of Γ are loopless.

Put **Γ = Δ × K₃** and **Σ = P₄**. Γ has no loops because K₃ has none, but its factor Δ has. Write vertices of Γ as (x,k), x ∈ Δ, k ∈ {0,1,2}.

**Basic properties.** The vertices (11,0), (11,1), (11,2) form a triangle, so Γ is not bipartite. Every (x,k) is adjacent to (11,p) for p ≠ k, so Γ is connected. N(x,k) = N_Δ(x) × ({0,1,2} \ {k}), and the sets N_Δ(x) are nonempty and pairwise distinct, so Γ is twin-free. P₄ is connected, twin-free, bipartite and loopless.

**(Γ, P₄) is unstable.** Let L be the graph on {0,1} with 0 ~ 1, 1 ~ 1, 0 ≁ 0. Then P₄ = K₂ × L. Write vertices of Γ×P₄ as (a,b,k,e,i) with (a,b) ∈ Δ, k ∈ K₃, e ∈ K₂, i ∈ L. Vertices (a,b,k,0,i) and (c,d,l,1,j) are adjacent iff k ≠ l and L(a,d), L(b,c), L(i,j) all hold; there are no edges between vertices with equal e. Define τ by

- (a,b,k,0,i) ↦ (i,b,k,0,a),
- (c,d,l,1,j) ↦ (c,j,l,1,d).

After applying τ the three conditions become L(i,j), L(b,c), L(a,d), so τ is an automorphism (an involution). It is not componentwise: it sends (0,0,0,0,0) to itself and (0,0,0,0,1) to (1,0,0,0,0), so the Γ-coordinate of the image of (00,0) depends on the P₄-coordinate.

**Γ is stable.** Let τ be an automorphism of Γ×K₂. Any two vertices of Γ are joined by a walk of length 4, so the K₂-coordinate of τ(u,e) depends only on e, and it is a permutation of K₂. Hence τ(u,0) = (αu, ·), τ(u,1) = (βu, ·) with bijections α, β of V(Γ) such that u ~ v ⇔ αu ~ βv (and then also u ~ v ⇔ βu ~ αv). It suffices to show α = β, for then α ∈ Aut Γ and τ is componentwise.

α and β preserve degrees. The degrees of (00,k), (01,k), (10,k), (11,k) are 2, 4, 4, 8. So α, β preserve the sets {(00,·)}, {(11,·)} and {(01,·),(10,·)}.

1. (11,k) ≁ (11,k), so α(11,k) ≁ β(11,k). Both have the form (11,·), so they are equal. Write α(11,k) = β(11,k) = (11,s(k)); s is a permutation.
2. For any (x,k) and p ≠ k, (x,k) ~ (11,p). So the K₃-coordinates of α(x,k) and β(x,k) differ from s(p) for both p ≠ k, and both equal s(k).
3. The Δ-coordinates agree for x = 00, 11 by degrees. Let x ∈ {01,10}, and {k,p,q} = {0,1,2}. Then (x,k) ~ (x,p) ~ (x,q) ~ (x,k), hence α(x,k) ~ β(x,p) ~ α(x,q) ~ β(x,k). All four have Δ-coordinate in {01,10}, and 01 ≁ 10, so all four have the same Δ-coordinate.

So α = β. ∎

**Γ and P₄ are coprime.** Suppose Γ ≅ Γ'×D and P₄ ≅ Σ'×D with |D| > 1. Then |D| ∈ {2,4}.

*D is not bipartite*, since Γ maps homomorphically to D and Γ is not bipartite.

*|D| = 4.* Then Σ' is one vertex, with a loop because P₄ has edges, so D ≅ P₄ is bipartite, a contradiction.

*|D| = 2*, D = {a,b}. If a ≁ b, then the D-coordinate is constant along edges of P₄, hence constant since P₄ is connected; contradiction. So a ~ b. If both a and b have loops, (s,a) and (s,b) are twins in P₄; contradiction. If neither has a loop, D is bipartite; contradiction. So, up to names, a has no loop and b has one: D ≅ L.

It remains to show that Γ ≇ Γ'×D for this D. Suppose it is. For x ∈ Γ': N(x,a) ⊆ N(x,b), and N(x,b) \ N(x,a) consists of vertices with D-coordinate a. Any two vertices with D-coordinate a are non-adjacent. Let v₀ = (00,0) ∈ Γ, so N(v₀) = {(11,1),(11,2)}. The only vertex v with N(v) ⊆ N(v₀) is v₀. If v₀ = (x,b), then N(x,a) ⊆ N(v₀) would give (x,a) = v₀, impossible. So v₀ = (x,a). Let u = (x,b) ≠ v₀; then N(u) ⊇ {(11,1),(11,2)}, so u = (y,0) with y ∈ {01,10,11}. If y = 01 or 11, N(u) \ N(v₀) contains (01,1) and (01,2), which are adjacent; if y = 10 it contains (10,1) and (10,2), which are adjacent. But both have D-coordinate a, a contradiction. ∎

So (Γ, P₄) is a nontrivial pair without loops, P₄ is bipartite, Γ is stable and (Γ, P₄) is unstable. ∎

## Verification

- `solution.lean`: the statement and the disproof in Lean 4 with Mathlib, following the argument above.
- `verify.py` (networkx, independent of the Lean file) counts automorphisms. For Γ = Δ×K₃: |Aut Γ| = 12, |Aut(Γ×K₂)| = 24 = 12·2, |Aut(Γ×P₄)| = 72 > 24 = 12·2. It also tests all graphs with loops on 6 vertices that have the degrees a cofactor of L would need (264 labelled graphs); none gives Γ.
- The same script gives the same behaviour for Δ×K₄ (48, 96, 288) and Δ×C₅ (20, 40, 120). For these two, coprimality with P₄ was not proved here.

## Remarks

The construction is the Wang–Gao example multiplied by K₃; the new points are that the product stays stable and coprime to P₄. It does not contradict their Theorem 1.3, since Δ is a factor of Γ with loops. Their proof of Lemma 5.4 calls P₄ prime. When loops are allowed P₄ = K₂×L, so it is not prime; their conclusion that Δ and P₄ are coprime still holds because Δ is prime of order 4 and not isomorphic to P₄.

**Prior-art search.** Web searches found only the two papers below. Most GitHub searches failed on a rate limit (one, for "stability graph pairs direct product", returned nothing), and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so an earlier disproof there cannot be excluded.

## References

1. X. Wang, Y.-L. Qin, B. Xia, arXiv:2509.26170.
2. X. Wang, X. Gao, *Stability of nontrivial graph pairs*, arXiv:2606.02203.
