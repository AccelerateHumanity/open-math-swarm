# OeisA399998.total_and_asymptotic: literature check

**Verdict: not refuted, as a partial and conditional claim.** The target stays open. The sources I could reach show no
earlier resolution, no disproof and no mention of oscillation. One attribution must be fixed: part (2) is already public.

## Prior art

1. **Part (2), "sqrt 2 is the only possible limit", is already public, in a stronger form.**
   lefttosolve2/open-math-agents PR #123501 (masmt555; commit c50c94d, 30 Nov 2026),
   file `reductions/oeis-a399998.R1.lean`, read from git; I did not compile it:
   - `upper_forces_lower`: if a <= C sqrt n eventually, then a >= D sqrt n eventually whenever C^3 D < 2.
   - `lower_forces_upper`: the converse direction, whenever C^3 D > 2.
   - `straddles`: for K^4 = 2, a(n) > C sqrt n infinitely often for each C < K, and a(n) < C sqrt n infinitely often for
     each C > K. So limsup R >= sqrt 2 >= liminf R, which contains part (2).
   - `square_hit_equivalence`: the asymptotic is equivalent to a one-sided bound on first visits to square levels.
   The write-up says only that sections 1 and 2 "may overlap". It should cite this for (2).
   I did not find identity (1), the map R -> 2/R, or the conditional disproof (3) there.
2. **Consistency.** These theorems do not contradict the claim. In terms of R they give (liminf R)(limsup R)^3 >= 4 and
   (limsup R)(liminf R)^3 <= 4. The predicted values near 1.26 and 1.58 give about 4.97 and 3.16. Also, `straddles`
   says R must exceed any number below sqrt 2 infinitely often, as the claim predicts.
   If the target is false because the limit fails, hypothesis H2 of PR #123501 is false too (it is equivalent to the asymptotic).
3. PR #185421 (shika198610) reduced index safety to two hypotheses. The first was refuted at k = 1474 and the PR withdrawn
   (erratum in shika198610/mathematical-research-log, read). It concerns totality only.
4. PR #266016 (DoyeonKim3604, 12 Dec 2026; body and part of the Lean file read) reduces totality to two open hypotheses and
   says the asymptotic question remains open. It reports safety through 10^12.
5. google-deepmind/formal-conjectures PR #8170 (body read) only adds the statement. Main still marks it `research open`.
6. lean4human ...4F0D PR #2 (body read) proves only a statement on the continuous model and calls the discrete asymptotic
   a separate question. The README of ...4F0E (read) treats the problem as open.
7. MathWorld, "Cestnik's Nested Recurrence" (search extract only): totality open, asymptotic conjectured.
8. arXiv: 2612.13970, 2611.15815, 2604.02404, 2604.06237 and 2609.33421 have no occurrence of "Cestnik" in their text.
   Search extracts of 1307.0153 and 1509.02613 concern other recurrences.

## Independent checks

- Own C program: no failed lookup for n <= 1.3e9; S(1024) = 762576; S(3578272) = 8393241924326;
  S(1.3e9) = 1068630967866261470; max R on [3578272, 1.3e9] = 1.29993; R in [1.22380, 1.92898] for 1024 < n <= 1.3e9;
  max |E|/n = 0.000300 for 2^30 < n <= 1.3e9. All agree with the write-up.
- Identity (1): no failure for n < 3e8, and the derivation is correct.
- Section 3: I read Steps A to C and rechecked the main constants (1.52, then 1.33, then 1.50; window ratios q_j). I found no error.
  This was a hand check outside my main lens, not a full proof review.
- The hypothesis on E beyond 1.3e9 is unproved, as the claim says. "Strong evidence that it is false" is a heuristic judgement.

## Not opened

OEIS page (its text was read as quoted in the Lean4Human repository), Zenodo, Palomar, Semantic Scholar, lean4human 4F0E issue 2,
the discussion threads of the Open Math Agents pull requests, and most GitHub issue searches (rate limited). A mention of
oscillation in those places cannot be excluded.
