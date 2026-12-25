# The density of a random minimizer passes 2/(w+1) only once

**Source.** S. Golan, A. M. Shur, *Expected Density of Random Minimizers*, arXiv:2410.16968v2, Section 5, first paragraph: "the only remaining point of interest is to prove that for every σ the density passes the limit value 2/(w+1) only once (see Remark 2 and Tables 1, 2)".

**Verdict.** True. Proved below with the explicit crossing point, and formalized in Lean 4 (`solution.lean`), starting from the definition of the density of a minimizer.

## Statement

σ ≥ 2 is the alphabet size and w ≤ k. DR_σ(k,w) is the expected density of the minimizer with a uniformly random order on the σ^k k-mers and windows of w consecutive k-mers.

**Theorem.** Put W(2) = W(3) = 17, W(4) = 19 and W(σ) = 2σ+10 for σ ≥ 5. For all 2 ≤ w ≤ k,

* DR_σ(k,w) > 2/(w+1) if w < W(σ),
* DR_σ(k,w) < 2/(w+1) if w ≥ W(σ).

Both inequalities are strict, so the value 2/(w+1) is not attained for w ≥ 2. (For w = 1 the density is 1 = 2/(w+1) for every order.) This agrees with the authors' tables: 17 for σ = 2 and 30 for σ = 10.

## Known facts used (all of them are reproved in the Lean file)

Let P(p) be the number of primitive words of length p, so Σ_{d|n} P(d) = σ^n. Theorem 2 of the paper: DR_σ(k,w) = 2/(w+1) + Dev(w)/σ^{w+k} for w ≤ k, where Dev does not depend on k and Dev(1) = 0. Lemma 7, formula (7):

(w+1)(w+2)(Dev(w+1) − Dev(w)) = −wP(w+1) + Σ_{p=1}^{w} P(p) σ^{w−p} (2σ + (w−2p)(σ−1)).

So only the sign of Dev(w) matters.

## Proof

**1. Normalisation.** Let ρ_p = 1 − P(p)/σ^p ≥ 0 be the proportion of non-primitive words (ρ_1 = 0) and let T(w) be the right side of the formula divided by σ^w. As Σ_{p=1}^{w}(2σ + (w−2p)(σ−1)) = wσ + w,

T(w) = w + wσρ_{w+1} − Σ_{p=1}^{w} ρ_p (2σ + (w−2p)(σ−1)),  and  Dev(w+1) − Dev(w) = σ^w T(w)/((w+1)(w+2)).

Subtracting two consecutive values,

T(w+1) − T(w) = 1 + (w+1)σρ_{w+2} − (σ+w+1)ρ_{w+1} − (σ−1) Σ_{p=1}^{w} ρ_p.  (*)

**2. Bound.** The number of non-primitive words of length p is at most Σ_{d≤p/2} σ^d ≤ 2σ^{⌊p/2⌋}, so ρ_p ≤ 2σ^{−⌈p/2⌉}.

**3. T is strictly decreasing for w ≥ 16, and for w ≥ 10 if σ ≥ 5.** The exact values of ρ_1,…,ρ_8 give, for w ≥ 8,

σ Σ_{p≤w} ρ_p ≥ σ Σ_{p≤8} ρ_p = 1 + 2/σ + 1/σ² + 3/σ³ − 1/σ⁴ + 1/σ⁵ ≥ 1 + 2/σ + 1/σ² + 2/σ³.

Hence (σ−1)Σρ_p ≥ ((σ−1)/σ)(1 + 2/σ + 1/σ² + 2/σ³) = 1 + 1/σ − 1/σ² + 1/σ³ − 2/σ⁴. With h = ⌈w/2⌉, step 2 gives (w+1)σρ_{w+2} ≤ (4h+2)/σ^h.

* σ ≥ 3: in the stated ranges 4h+2 ≤ σ^{h−3} (induction on h), so this term is at most 1/σ³, and 1/σ − 1/σ² − 2/σ⁴ = (σ³−σ²−2)/σ⁴ > 0. So (*) is negative.
* σ = 2: for h ≥ 8 we have 7(4h+2) ≤ 2^h, so the term is at most 1/7, while the lower bound above for (σ−1)Σρ_p equals 1.25. Again (*) is negative.

This is the main point: beyond a short initial range the *normalised* increment is monotone, so the increment changes sign at most once.

**4. End of the argument for σ = 2, 3, 4, 5.** Exact rational evaluation gives Dev(w) > 0 for 2 ≤ w < W and Dev(W) < 0, with W = 17, 17, 19, 20. Since Dev(W) < Dev(W−1), T(W−1) < 0. By step 3 (W−1 ≥ 16) T(w) < 0 for all w ≥ W−1, so Dev decreases from W on and stays negative.

**5. σ ≥ 6.** From step 2, Σ_{p=11}^{w} ρ_p ≤ 4σ^{−6}/(1−1/σ) ≤ 5σ^{−6}. Let U(w) be the explicit function w − Σ_{p≤10} ρ_p(2σ+(w−2p)(σ−1)).

(a) *T(w) > 0 for 1 ≤ w ≤ 2σ+8.* For w ≤ 10, T(w)σ^w is an explicit polynomial in σ (Lemma 8 of the paper); after σ = t+6 all its coefficients are nonnegative. For w = 2σ+8 and p ≥ 11 the weight 2σ+(w−2p)(σ−1) is at most 2σ², so T(2σ+8) ≥ U(2σ+8) − 10/σ⁴, and

U(2σ+8) = 10/σ³ − 10/σ⁴ + 8/σ⁵ − 18/σ⁶ + 14/σ⁷ − 24/σ⁸ + 12/σ⁹,

so the bound is positive for σ ≥ 6. By step 3 T is also positive for 10 ≤ w ≤ 2σ+8. Hence Dev(w) > 0 for 2 ≤ w ≤ 2σ+9.

(b) *Dev(2σ+10) < 0.* The explicit polynomials and step 3 give T(w) ≤ 3 for all w ≥ 1. By induction Dev(w) ≤ σ^w/(w(w+1)) for w ≥ 2: the step needs (w+2)/w + 3 ≤ σ, true as (w+2)/w ≤ 2. For w ≥ 19 the weights are at least −wσ, so T(w) ≤ U(w) + 2w/σ⁹ + 5w/σ⁵. Add the last three increments to the bound for Dev(2σ+7), multiply by (2σ+10)(2σ+11)/σ^{2σ+9}, and use (2σ+10)(2σ+11) ≤ (7/5)(2σ+7)(2σ+8), ≤ (5/4)(2σ+8)(2σ+9), ≤ (6/5)(2σ+9)(2σ+10). It is enough that

(7/5)σ^{−2} + (5/4)σ^{−2} T⁺(2σ+7) + (6/5)σ^{−1} T(2σ+8) + T(2σ+9) < 0, where T⁺ = max(0,T).

After inserting the upper bounds and σ = t+6 the left side is −N(t)/(20(t+6)^{11}), N having only positive coefficients (leading term 20t^{10}, constant term 269269989).

(c) As in step 4, Dev(2σ+9) > 0 > Dev(2σ+10) gives T(2σ+9) < 0, and by step 3 Dev(w) < 0 for all w ≥ 2σ+10. ∎

## Verification

* `check.py`: compares brute force over all words of length w+k with the formula (σ = 2, 3, 4, small k), and checks the crossing point in exact arithmetic for 2 ≤ σ ≤ 40 and σ = 60, 100, with w up to max(60, 3σ+30).
* `solution.lean`: complete Lean 4 proof. It defines the marked positions of a word, the density as the limit of the expected marked fraction in random words (`tendsto_expectedDensity` proves that the limit exists), and DR as the average over all orders. It proves the gamechanger description, Lemmas 1 and 2, the periodicity lemmas, Theorem 2 (`DR_formula`), the recurrence (`Dev_succ`), and the theorem with its explicit crossing point (`crossing`). `Statement` is the existence of a single separating constant for each σ; the bound W > 2 there says that both sides occur.

The checker accepted `solution.lean` as `own_arXiv_2410_16968_Section_5_first_parag_c505cb20` (axioms: propext, Classical.choice, Quot.sound).

## Relation to earlier work

The repository google-deepmind/formal-papers-2024 (folder `arxiv/2410.16968`) contains a Lean formalization of the whole paper by an AI system. Its file `HorizontalThresholds.lean` proves the single threshold for σ = 2 (w = 17) and σ = 10 (w = 30), the two alphabets of the paper's tables. We found no statement there for arbitrary σ. We used none of its code and found it only after our own proof was complete. Its README also points out a misprint in Lemma 8 of the paper: in Δ_σ(7) the last term should be −7σ, not −5σ. The proof above computes these polynomials from the formula for T and does not use the printed ones.

## What remains uncertain

The mathematics is machine-checked. "Passes only once" is read as in Remark 2 of the paper: one constant separates the zones DFR > 2 and DFR < 2 for 2 ≤ w ≤ k. The range w > k is not treated.

Novelty is less certain than correctness. Web searches and GitHub code search found no proof for all σ, but GitHub refused every search of issues and pull requests (rate limit), and Zenodo, Semantic Scholar and the Palomar registry could not be opened from this machine.

## Credit (December 25, 2026): two alphabet sizes were done before

For alphabet sizes 2 and 10 the single-threshold law was already proved in Lean by the project google-deepmind/formal-papers-2024 (arxiv/2410.16968, file HorizontalThresholds.lean, committed December 5 to 7, 2026): https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2410.16968 . We do not claim those two cases as new. For general alphabet size we found no earlier source.

## References

1. S. Golan, A. M. Shur, Expected Density of Random Minimizers, arXiv:2410.16968v2 (2024).
2. N. J. Fine, H. S. Wilf, Uniqueness theorems for periodic functions, Proc. Amer. Math. Soc. 16 (1965) 109–114.
3. google-deepmind/formal-papers-2024, arxiv/2410.16968 (Lean formalization of the paper; thresholds for σ = 2 and σ = 10).
