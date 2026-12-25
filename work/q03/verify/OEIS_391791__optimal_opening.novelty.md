# OeisA391791.optimal_opening: literature check

**Verdict: refuted.** The sentence "The general statement remains open", and "no earlier resolution", are contradicted by
a public, merged Lean 4 disproof of the same statement. The finite data for 10 <= n <= 26 were not found to be wrong.

## Earlier resolution (claimed disproof)
- Repository lefttosolve2/open-math-agents, `proofs/oeis-a391791.lean` (13071 lines, credit @cole-dav, developed with Claude),
  PR #303798; review issue #324121. Read here from commit 0c210ec (git blob 14db69e7).
- Statement refuted (`statements/oeis-a391791.lean`): for all n > 9 and c in 1..n,
  U (n-1) ({1..n} \ c) c 0 <= U (n-1) ({1..n} \ m) m 0 with m = (n+3)/2.
  U is the same recursion as `continuation` (Finset supremum instead of a list fold), so this is the
  formal-conjectures statement up to a routine translation.
- Final theorem: `OMA.disproof : not (type_of% main)`, from lemma `ay4`: there is N such that for all n >= N opening with
  m - 1 scores strictly more than opening with m. No explicit n is given.
- Method: p = P(opening basket wins) - P(it loses) after opening m, rho = the same for the basket receiving coin m - 1.
  Exchanging the two coins shows rho > p makes m - 1 strictly better. The file then proves p = O(n^(-1/3)) and rho >= g n^(-1/4).
- Checked by me: files read in part (statement, header, definitions of the main propositions, final assembly, end);
  the exchange step is correct (rho - p = -2 E[sign D; coin m-1 in the other basket], exactly the first-order gain);
  a text scan of the proof finds no sorry, axiom, native_decide, macro, elab or implemented_by.
- Not checked: the file was NOT compiled, and the estimates for p and rho were not verified by hand. The file says it had
  no human expert review. That Lean accepted it with only the standard axioms, and the opening/merge dates (2026-12-16 / 2026-12-19),
  are known to me only from search extracts of PR #303798 and issue #324121.

It is consistent with the claim's data: the file itself says the conjecture holds for 10 <= n <= 28 by exact computation.

## Earlier computations
- The same file header states exact verification for 10 <= n <= 28, which covers the claimed range 10..26.
- elder-plinius/V3R1T4S PR #802 (search extract only): a(23)..a(25), with a(25) = 4164198462, optimal coin confirmed for 10..25.
- OEIS A391791 (search extract only): terms to a(22) = 405700861, matching the write-up; still lists the statement as a conjecture.

## Data check
Independent DP (`scratch/verify/391791_novelty_dp.py`), n <= 14: a(10..14) = 21819, 52204, 123190, 287044, 661329, with unique optimum
(n+3)/2. Agrees with the write-up. n = 26 was not recomputed.

## Correction to the write-up
Replace "remains open" by: a public Lean disproof for all sufficiently large n exists (not compiled here); report the computation
only as a reproduction of earlier finite checks. The write-up's caution about large even n was justified.
The next useful step is compiling that file and transferring it to the `openingScore`/`a` definitions, with credit.

## Not opened
oeis.org, Zenodo, Palomar registry, GitHub issue and PR pages (API refused for these repositories, search rate limited).
