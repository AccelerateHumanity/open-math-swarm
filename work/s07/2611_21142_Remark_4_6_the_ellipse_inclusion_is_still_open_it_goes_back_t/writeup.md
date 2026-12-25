# Ellipse inclusion for the solutions of f_n(λ) = F_{n+1}

**Source.** M. O. Oyengo, arXiv:2611.21142, Remark 4.6 (stated as open). It goes back to Gullerud-Johnson-Mbirika, arXiv:2201.08490, Conj. 5.4/5.5, and Davis-Farnsworth, arXiv:2510.02008, Conj. 1.1 and Thm 3.5 (n ≡ 0 mod 4).

**Statement.** Let f_n(λ) = det(A(P_n) − λI). For every n ≥ 1, every λ ∈ C with f_n(λ) = F_{n+1} satisfies (Re λ)²/5 + (Im λ)² ≤ 1.

**Verdict.** True. The proof below is complete, and `solution.lean` was accepted by the checker.

**How new is this? Please read.** The argument is short, and most of the result was within reach of the literature. Wang-Zhang, arXiv:1703.04243, Theorem 4.8, computes the minimum of |U_n| on a Bernstein ellipse: for n odd, and for n even above a threshold ρ*_n, it is attained exactly at the ends of the minor axis. With the minimum principle this gives the statement for n odd and for even n ≥ 4 (threshold: F_{n+1} ≥ n+1); n = 2 is checked by hand (λ = ±√3). It equally gives the "if" directions of the modulus part of Theorem B below. We found no source that draws this conclusion; Remark 4.6 calls it open. What is offered here is an elementary, uniform proof and a formal verification.

## Proof

Put N = n+1 and −λ = 2cos θ with θ = s+it (cos is onto C). As f_n(λ) = U_n(−λ/2), the equation gives

    sin Nθ = F_N sin θ.                                         (1)

Since Re λ = −2cos s cosh t and Im λ = 2 sin s sinh t, if |t| ≤ t0 := log φ (φ the golden ratio; cosh t0 = √5/2, sinh t0 = 1/2), then
(Re λ)²/5 + (Im λ)² = (4/5)cos²s cosh²t + 4 sin²s sinh²t ≤ cos²s + sin²s = 1.
So it suffices to show |t| ≤ t0. Replacing θ by −θ, suppose t > t0.

**Lemma.** For N ≥ 2 and t > t0: cosh Nt > F_N cosh t and sinh Nt > F_N sinh t.

*Proof.* For 0 < u < t, cosh Nt cosh u > cosh Nu cosh t. Indeed, by product-to-sum this is
cosh(Nt+u) + cosh(Nt−u) > cosh(Nu+t) + cosh(Nu−t), and Nt+u > Nu+t > 0 and Nt−u > |Nu−t|.
Take u = t0. By Binet, F_N = (φ^N − (−1/φ)^N)/√5 ≤ 2cosh(Nt0)/√5 = cosh(Nt0)/cosh t0. This gives the first inequality.
Next, sinh Nt cosh t − cosh Nt sinh t = sinh((N−1)t) > 0, so sinh Nt/sinh t > cosh Nt/cosh t > F_N. ∎

F_N is real, so the real and imaginary parts of (1) are

    sin Ns cosh Nt = F_N sin s cosh t,   cos Ns sinh Nt = F_N cos s sinh t.

By the Lemma, sin²Ns ≤ sin²s, strictly if sin s ≠ 0, and cos²Ns ≤ cos²s, strictly if cos s ≠ 0. Since sin s and cos s are not both 0, adding gives 1 < 1, a contradiction. ∎

## Theorem B: general translates U_n(z/a) − ωU_n(iκ/a), |ω| = 1

Not formalized in Lean. Let n ≥ 1, a, κ > 0, C = |U_n(iκ/a)|, and let E be the closed ellipse x²/(a²+κ²) + y²/κ² ≤ 1.

1. If ω = ±1, all zeros lie in E.
2. If n is odd, all zeros lie in E for every unimodular ω.
3. If n is even, all zeros lie in E for every unimodular ω **if and only if** C ≥ n+1.

So the inclusion suggested in Remark 4.6 is false for general ω and small κ. Example: n = 2, a = 2, κ = 1 has C = 2 < 3, so some unimodular ω gives a zero outside E.

*Proof.* Let sinh t0 = κ/a, z = a cos θ, N = n+1; E is |t| ≤ t0. C = sinh(Nt0)/cosh t0 for N even and cosh(Nt0)/cosh t0 for N odd.

(2) N even. For |t| > t0, |sin Nθ|² − C²|sin θ|² = sinh²Nt + sin²Ns − C²(cosh²t − cos²s) ≥ sinh²Nt − C²cosh²t > 0, because sinh Nt/cosh t = tanh Nt · (cosh Nt/cosh t) is strictly increasing on t > 0.

(1) For n odd this is (2). For n even U_n(iκ/a) = ±C is real, so sin Nθ = ±C sin θ. For t > t0, cosh Nt > C cosh t and sinh Nt > C sinh t as in the Lemma, and the argument above applies.

(3) N odd. |sin Nθ|² − C²|sin θ|² = [cosh²Nt − C²cosh²t] + [C²cos²s − cos²Ns].
The first bracket is positive for |t| > t0. With s = π/2 + r, |cos Ns| = |sin Nr| ≤ N|sin r| = N|cos s|, so if C ≥ N the second bracket is ≥ 0 and there is no zero outside E.
If C < N, take t = t0 and small r ≠ 0. The first bracket is 0 and the second is C²sin²r − sin²Nr < 0, so |U_n(z/a)| < C at a boundary point of E. As |U_n| → ∞ along an outward ray, |U_n(z/a)| = C at some z outside E, and z is a zero for the unimodular ω = U_n(z/a)/U_n(iκ/a). ∎

## Checks

- Roots of f_n(λ) = F_{n+1} at 60 digits for n = 2, 6, ..., 26, 38, 54, 102: the maximum of x²/5 + y² − 1 was always negative (−0.4 at n = 2, −1.6e-5 at n = 102).
- `check_general.py` tests Theorem B for n ≤ 14, nine values of κ and 721 phases: no mismatch.
- The brief said the modulus bound alone fails for n ≡ 2 (mod 4). By part 3 it fails only for n = 2.

## Lean

`solution.lean` proves the exact statement, with f_n defined as the determinant of Mathlib's adjacency matrix of `SimpleGraph.pathGraph n` minus λI. Checker: PASS, id `own_arXiv_2611_21142_Remark_4_6_d5df62b3`; axioms propext, Classical.choice, Quot.sound.

## What is not claimed, and what was not searched

- The literal claim that the roots lie *on* an ellipse (Conj. 5.4) was refuted at n = 8 by others: GitHub kolinhuang0427/open-math-results, target `gullerud-2201.08490-conj5.4`.
- GitHub the-omega-institute/trureturing issue 45422 (18 Dec 2026) preregisters the least confocal ellipse for these translates. We saw it only through a page summary, which reported no proof. It pointed us to Wang-Zhang.
- GitHub lefttosolve2/open-math-agents PR 110538 states only Oyengo's Theorem 4.1.
- Zenodo, Semantic Scholar and the Palomar registry could not be reached; some GitHub searches were rate limited. Oyengo's dissertation was not seen. Novelty is therefore not certain.

## References

arXiv:2611.21142; arXiv:2510.02008; arXiv:2201.08490; arXiv:1703.04243 (H. Wang, L. Zhang, Jacobi polynomials on the Bernstein ellipse).
