# arXiv:2603.29973, Conjecture 3.3, identity (3.5): false as printed because of a sign misprint

**Source.** Zhi-Wei Sun, *Various conjectural series identities*, arXiv:2603.29973v3, Conjecture 3.3 (dated 2026-01-25), eq. (3.5), on page 9 of the PDF. I checked the rendered page: the term before (27k+13)/(6k+3) has a minus sign.

**Statement as printed.** Let H_n = sum_{j=1}^n 1/j. The claim is

  sum_{k>=0} binom(2k,k)^2 binom(3k,k)/(-8640)^k * ( (9k+1)(H_{2k} - 2H_k) - (27k+13)/(6k+3) ) = 48 log 3 / (sqrt(15) pi).

**Verdict.** False as printed, so this is a disproof. The left side is -4.3203723660..., and the right side is +4.3340127810....
With `+ (27k+13)/(6k+3)` the identity holds numerically to 90 digits (check.py). So the misprint is almost certainly the sign, and the intended identity remains open. I did not prove the corrected identity.

## Proof that the printed identity is false

Write a_k = binom(2k,k)^2 binom(3k,k)/(-8640)^k and t_k = a_k * B_k, where B_k is the bracket.

1. **Coefficient bound.** binom(2k,k) <= 4^k and binom(3k,k) <= 2^{3k} = 8^k. Hence |a_k| <= (16*8/8640)^k = (2/135)^k.
2. **Bracket bound.** We have 0 <= H_n <= n, so |H_{2k} - 2H_k| <= 2k. Also 0 <= (27k+13)/(6k+3) <= 5. Hence |B_k| <= (9k+1)*2k + 5 = 18k^2 + 2k + 5.
3. **Polynomial bound.** For k >= 1, 18k^2 + 2k + 5 <= 7 * 4^k, by induction. The base case is 25 <= 28. For the step, 4(18k^2+2k+5) - (18(k+1)^2 + 2(k+1) + 5) = 54k^2 - 30k - 5 > 0 for k >= 1.
4. **Term bound.** Steps 1 to 3 give t_k <= |t_k| <= 7 (8/135)^k for k >= 1. The first term is t_0 = 1*(0 - 13/3) = -13/3.
5. **Partial sums.** By induction, S_{n+1} := sum_{k=0}^{n} t_k <= -23/6 - (1/2)(8/135)^n.
   - Base case: S_1 = -13/3 = -23/6 - 1/2.
   - Step: S_{n+2} <= -23/6 - (1/2) r^n + 7 r^{n+1} with r = 8/135. This is at most -23/6 - (1/2) r^{n+1} because (1/2)(1-r) = 127/270 >= 7r = 56/135.
6. Every partial sum with at least one term is therefore <= -23/6. So the limit, if it exists, is <= -23/6 < 0. But 48 log 3/(sqrt 15 pi) > 0, which is a contradiction.

## Lean

`solution.lean` formalizes the printed statement. `Statement` says that the partial sums of the series, with Mathlib's `harmonic`, tend to `48 * log 3 / (sqrt 15 * pi)`. The file proves `theorem solution : ¬ Statement` using exactly the argument above. The checker accepted it in disproof mode with id own_arXiv_2603_29973_Conjecture_3_3_eq_3_5_8d99b081. It uses only the axioms propext, Classical.choice and Quot.sound.

## What remains uncertain

- The corrected identity, with + (27k+13)/(6k+3), is supported only numerically (90 digits). It is unproved here. It presumably follows from the modular or Dirichlet-L-value methods for harmonic Ramanujan-type series (Sun and Zhou, arXiv:2602.12091), but I did not check this.
- The companion identity (3.6) holds numerically as printed, and I did not treat it here.

## Prior art and sources

- I ran cloud/prior.py. GitHub hits name the paper, including formal-conjectures issue and PR #9889/#9890 ("Add Sun harmonic number series, Section 3"). I could not open that PR (the repository is not enabled for this session), so I do not know whether it records the sign. Some GitHub keyword searches were not run because the quota was used up.
- I found no report of this sign error. Zenodo, Semantic Scholar and Palomar were blocked from this machine and were not searched. I could not read the He Zenodo record. Web searches returned extracts only.
- The same kind of sign misprint in (3.4) was disproved in this project in the neighbouring folder 2603_29973_Conjecture_3_2_eq_3_4_...; this file follows the same Lean template.
