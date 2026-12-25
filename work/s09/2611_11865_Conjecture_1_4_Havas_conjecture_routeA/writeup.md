# Havas' conjecture (arXiv:2611.11865, Conjecture 1.4), route A (counterexample search)

## Source and exact statement
Z. Xing, S. Zheng, *Schur multiplier exponents of finite p-groups: bounds and critical-class phenomena*, arXiv:2611.11865v1, Conjecture 1.4:

> For each prime p > 3, let G_p be the largest quotient of <a,b,c,d | [b,a]=[d,c]> of exponent p and nilpotency class at most 2p-1. Then M(G_p) is isomorphic to C_{p^2} x C_p^{a_p} for some a_p >= 0.

By Theorem 1.3(2) of the paper (M(G) = C_{p^2}^b x C_p^a with b in {0,1} for 4-generator groups of exponent p and class at most 2p-1), this says exactly that exp M(G_p) > p. A counterexample (route A) would be a single prime p > 3 with exp M(G_p) = p. The brief is accurate apart from one point, explained in Reduction 2 below: the element to test is [b,a]^p [d,c]^{-p}, not [b,a]^p alone.

Known case: p = 5 (Vaughan-Lee, arXiv:2008.06848, by a 46-hour p-quotient computation; |G_5| = 5^4122, and the p-class-10 quotient of the covering group has order 5^13330). Every other prime p >= 7 is open.

## Verdict: no progress (no counterexample, no proof)
This session did not settle any prime p >= 7. I give two exact reductions, checked by hand from the paper's lemmas. Then I explain why the decisive computation was out of reach here.

### Reduction 1: W is one-dimensional
In the notation of Section 7.1 of the paper, W is the kernel of Λ²B -> G'/γ3(G), where B = G/G' = F_p^4. Modulo γ3, G_p is the class-2 exponent-p group with the single relation, so G'/γ3(G) = Λ²B/<w> with w = b∧a + c∧d. Hence W = <w>, and by Proposition 7.1, M(G_p) has exponent p^2 iff β(w) = m^p ≠ 1. Here m = [b,a][c,d] lies in M(G_p), which is central in the Schur cover G̃ = F/[R,F].

### Reduction 2: the decisive element
Put x = [b,a] and y = [c,d] in G̃. Since m = xy is central, y = x^{-1}m commutes with x, so m^p = x^p y^p = [b,a]^p [d,c]^{-p}. By Lemma 7.2, both p-th powers lie in T = γ_{2p}(G̃), which is elementary abelian. By Lemma 7.9, [b,a]^p = Z(a,b), where Z(X,Y) is one fixed universal F_p-combination of commutator words of multiweight (p,p). So

**Conjecture for p ⟺ Z(a,b) ≠ Z(c,d) in T = γ_{2p}(G̃_p).**

The relation is homogeneous for the Z^3-grading Z^4/(e_a+e_b-e_c-e_d). So only the components of multiweight (p-t, p-t, t, t), for 0 <= t <= p, can matter. G̃_p is the largest 4-generator group H with H^p central, class at most 2p and [b,a][c,d] central.

### Why no computation was done
- A counterexample needs a proof that Z(a,b) = Z(c,d) in T. That is a statement about the whole weight-2p layer of G̃_7.
- A graded Lie model with only the p-Engel or (p-1)-Engel identities does not give that layer. In class 2p, the group power relations have corrections: for example, [z, x^p] contains the term [z,x]^p, which lies in γ_{2p} and is the element Z itself.
- So a correct model in weight 2p means redoing a nilpotent-quotient or p-quotient computation of a 4-generator class-14 group over F_7. The free Lie algebra alone has about 3*10^5 dimensions in multiweight (4,4,3,3), and the group is too large for existing p-quotient data structures (Vaughan-Lee, Section 5).
- On a shared 4-CPU machine I could not do this reliably within this session. A wrong "computation" would be worse than none.

## What remains
- Compute Z(X,Y) explicitly for p = 7 from the 2-generator group V (Section 3; class 14, V^p central). This is much smaller than G_7.
- Then decide whether Z(a,b) - Z(c,d) vanishes in the (p-t,p-t,t,t) components of the weight-14 layer of G̃_7.

## Prior art check
- prior.py: no hits. Its GitHub searches were partly cut off by the rate limit; Zenodo, Palomar and Semantic Scholar were blocked.
- Web search: I saw only extracts, which showed nothing beyond the paper and Vaughan-Lee's work and slides. I did not read the full text of any source except the two arXiv papers.

## References
- Z. Xing, S. Zheng, arXiv:2611.11865 (2026).
- M. Vaughan-Lee, Schur's exponent conjecture -- counterexamples of exponent 5 and exponent 9, arXiv:2008.06848 (Int. J. Group Theory 2021).
