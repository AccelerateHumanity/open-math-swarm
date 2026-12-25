# Berkovich's question (Kourovka 4.13): noninner automorphisms of order p

Target: `NonInnerAutomorphism.berkovich_non_inner_automorphism_order_p`

    theorem berkovich_non_inner_automorphism_order_p
        (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
        (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a) :
        ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p

This is exactly the source question. There are no junk values or edge cases: G is finite,
nonabelian (hence nontrivial), and `orderOf φ = p` is exact order.

## Finding: settled affirmatively in an arXiv preprint

M. Yasir Kizmaz, *Berkovich's conjecture on noninner automorphisms of order p*,
arXiv:2611.29482v1 (22 Nov 2026), 18 pages. Corollary 1.1 (from Theorem A, p odd, and
Theorem B, p = 2) is the formal statement, for all primes and with no extra hypothesis.
It is a preprint; no refereed version was found. The author states that language models
were used in preparing it. The credit for the result is his; nothing below is ours
except the checking.

## What was checked

The full text was read, and the proofs of Theorems A and B were followed line by line by one
AI agent. No gap was found. This is not a formal verification or a referee report.
Section 8, Corollaries 3.5 and 5.3 and the paper's GAP computation are not needed for the
statement and were not checked. Results the paper quotes were taken as known: Shapiro's lemma,
and Gorenstein, Finite Groups, 5.4.10 (p-groups with no noncyclic abelian normal subgroup).

## Skeleton of the proof

Notation: E is maximal among normal elementary abelian subgroups of P; G = P/E; D = C_P(E);
Z = Z(P); V = Ω_1(Z); W = [E,P]; Y = {y in D : [P,y] <= E}; n = dim E;
b_L(M) = dim Der(L,M) - dim M. Actions are on the right and α(g) = g δ(g).

1. If some automorphism trivial on E and on P/E is noninner, it has order p: done.
   Otherwise E is "saturated", and counting gives p^(dim H^1(G,E)) = |Y : EZ|.
2. Lemma 2.1: b_H(M) <= [L:H] b_L(M). In case of equality, derivations lift through
   Map(L/H,M) -> M and Map(L/H,M) -> Map(L/H,M)/M. Hence an equivariant s : E -> M that
   extends to a derivation on the preimage of H extends to all of P (Lemma 2.2), and
   restriction H^2(L,M) -> H^2(H,M) is injective (Corollary 2.3).
3. If D = E, then P = E ⋊ G with E free over F_p G (Prop. 3.2).
   If D > E and b_G(E) <= 0 (automatic for p odd), then D/E and Z are cyclic, Y^p = Z,
   b_G(E) = b_U(E) = 0 for the subgroup U of order p in D/E, and E is free over <x> for
   every x in G of order p outside D/E (Prop. 3.4).
4. p odd: take a P-invariant hyperplane F of E (so W <= F) and s : E -> V with kernel F and
   image a line. By step 2, 1+s lifts to an automorphism trivial on P/E. It has order p
   because s^2 = 0 and p is odd (Lemma 2.5). It is noninner because an inner one would make
   (q-1)^2 = 0 on a nonzero free F_p<q>-module with q of order p (Lemma 4.1).
5. p = 2, b_G(E) > 0: then Y = EJ with J = Q_8 = <y,t>, and E is free of rank one over
   F_2[P/Y]. With B = E<y>, t inverts B. A noninner γ trivial on B and P/B exists, and
   conjugation by t composed with γ is a noninner involution (Prop. 6.1, 6.2, 6.4).
6. p = 2, D = E: 1+s lifts to an involution, noninner unless P = D_8; D_8 is done directly.
7. p = 2, b_G(E) <= 0, D > E: n >= 3, and an involution restricting to 1+s on E with s of
   rank one and image in V is noninner (Lemma 7.2). If P = HE with H proper, a homomorphism
   P -> V gives such an involution (Lemma 7.3). Cases:
   - G has a normal four-subgroup: s can be chosen so that the lift has order 2 (Prop. 7.4);
   - otherwise G is dihedral or semidihedral of order >= 16, or generalized quaternion.
     Dihedral, Q_8, or dim E^R = 2 (R cyclic of index 2): P = HE with H proper (Lemma 7.5).
     Remaining groups, |R| = m >= 8, E^R = V: n <= m/2. If n < m/2 the lift is corrected by a
     derivation into a cyclic group of order 4 (Prop. 7.7). If n = m/2 then again P = HE with
     H proper (Prop. 7.8).

## Points examined with particular care

- Lemma 4.3(ii): the transfer sum is (πd)(g^[G:U]), which vanishes since G is noncyclic and so
  its exponent divides |G|/p = [G:U].
- Proposition 7.7: β²(g) = g s(δ(g)) f(g)² = g v^(θ+j) = g with j ≡ θ mod 2. This uses
  δ(b) = 0, which needs n < m/2, and f(u) = 1, which needs 4 | m/2.
- Proposition 7.8: k² ≡ 1 mod m for k = -1 and k = m/2 - 1; ker X² = EX^(n-2) <= EX needs n >= 3.
- The case list for G in step 7 is exhaustive (D_8 has a normal four-subgroup).

## Other literature

W. Xu, arXiv:2512.20048, also proposes a proof for all primes. Kizmaz writes that some steps
there "do not hold as stated". That paper was not checked here and is not relied on.

## Not done, and sources not reached

No Lean proof was attempted: it would be long (derivation counting, H^2 restriction, Shapiro in
degree 2, classification of 2-groups without noncyclic abelian normal subgroups).
The Palomar registry and Zenodo were blocked, and GitHub issue/PR search was rate limited on
every attempt, so a Lean proof posted there could have been missed.
Web search extracts showed no Lean proof and no published objection to the preprint.
