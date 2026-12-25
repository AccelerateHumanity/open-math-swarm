# Referee report (literature lens): Erdős 1143, claimed lower bound extremal(α,u) ≥ u^{6/11}

## Verdict
The claim is not refuted: the bound looks correct. It is not new in substance, though. It follows directly from a reduction already published by Green and Ruzsa, which the write-up does not cite. The Θ-question in the target is still open.

## What I checked
- **Lean file** /root/lab/fc/FormalConjectures/ErdosProblems/1143.lean. For α ≥ 3 we have ⌊αM⌋₊ ≥ 3M. An interval (a, a+k] with k ≥ 3p contains x, x+p, x+2p with p | x, since the first multiple is ≤ a+p. All three lie in S = multiples P a k.
- **G = {(x_p, x_p+2p)}.** The map (a,b) ↦ a−b is injective on G, because the values −2p are distinct. The sums lie in 2·S, which has at most |S| elements.
- **Katz–Tao, arXiv math/9906097v3** (I read the full text from the local copy):
  - Theorem 1.1 states (2) ≤ N^{2−1/6}, with no constant. The only hypotheses are #A, #B, #C ≤ N, in any abelian group.
  - The Section 3 proof matches the write-up's summary. The Lemma 2.1 constant 2^{-n} is removed by the tensor-power trick.
  - Applying it with A = B = S gives u ≤ |S|^{11/6}. Correct.
- **Consistency with known constructions.** Ruzsa's upper bound is (u log u)^{2/3} at α = 3, and 6/11 < 2/3. Lemm (arXiv 1404.3745v2, read) and the Katz–Tao counterexamples bound the sums-differences exponent from the other side. They do not contradict a 6/11 lower bound. I found no theorem that contradicts the claim.

## Prior art the write-up missed
Green and Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, arXiv 1712.02108 (read from the local copy, v1):
- Section 4, "A problem of Erdős and Selfridge", is about exactly this problem.
- Their Conjecture 5 is the u^{1−γ_k} lower bound for blocks of length k·p_N.
- Proposition 4.1 shows F'_k(N) ≤ G_k(N) ≤ k F'_k(N). Here G_k(N) is this problem's extremal quantity for integer ratio k. F'_k(N) is the smallest size of a set containing k-term APs with N distinct common differences.
- The proof of the lower half is the same observation as the claim: the multiples of p_i in the block contain a k-term AP with difference p_i.
- They also say the problem is equivalent to the arithmetic Kakeya (sums-differences) conjecture, and that the best known sums-differences exponent is 1.675… (Katz–Tao 2002).

So the link "Erdős–Selfridge blocks ↔ APs with distinct differences ↔ sums-differences" was published in 2017. The bound u^{6/11} is the k = 3 case of that reduction combined with Katz–Tao 1999. The write-up's sentence "None of the sources I could reach mentions a link between this problem and the Bourgain/Katz–Tao sums-differences bounds" is therefore wrong.

Two consequences:
1. **The open question.** Through Green–Ruzsa Proposition 4.1, the Θ-question for integer α is equivalent, up to a factor k, to the growth of F'_k(N). The exact order of F'_k(N) is an arithmetic-Kakeya-type problem, and nobody has solved it.
2. **Larger α.** The write-up says it is "unchecked" whether the many-slope Katz–Tao bound applies for large α. Green and Ruzsa's equivalences (Conjectures 1', 2, 3) suggest that longer APs do give access to more slopes. So exponents better than 6/11 may already follow from known results for large α. I did not verify this quantitatively.

## Sources I could not open
- erdosproblems.com/1143, the Plasma wiki page [Pl26], Zenodo and Palomar.
- The body of GitHub issue 1976, and PR 6007 (I saw only a search extract mentioning PR 8739).
- cloud/prior.py timed out.
- I saw the PRs on TheJustinSunPrize/awards (#5730, #5835) and CGandGameEngineLearner/goldbach-proofs (#7650) only as search extracts. Per those extracts they contain other bounds (an inclusion–exclusion bound and a pairwise 4(u−1) ≤ N^2 bound), not u^{6/11}.

## References
- N. Katz, T. Tao, *Bounds on arithmetic projections, and applications to the Kakeya conjecture*, arXiv math/9906097, Theorem 1.1.
- B. Green, I. Z. Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, arXiv 1712.02108, Conjecture 5 and Proposition 4.1.
- M. Lemm, *New counterexamples for sums-differences*, arXiv 1404.3745.
- N. Katz, T. Tao, *New bounds for Kakeya problems*, arXiv math/0102135.
