# OeisA182510.conjecture1 - literature referee

**Verdict: not refuted. The claimed facts hold and I found no resolution, but every partial result in the claim was already public, some of it in stronger form.** The claim must not be presented as new.

## Mathematics (quick own check)
- Own C iteration to n = 10^11 (`scratch/verify/z182510.c`): zeros 0, 6, 11, 23, 36, 42, 48, 54; max |a(n)| = 528506592734367359. Agrees.
- State period is exactly 3*2^k for k <= 20; least period of the value sequence alone is 3*2^k for k <= 14.
- Read the induction proof: the recurrence v(n) = v(n-1)+v(n-2)+1 mod 2, 3-periodicity, and p in {T, 2T} are correct.
- The Lean statement is the same in the lab copy and in current main (only conjecture2 was changed, commit 2c600810, PR #6601). It is still `research open`.

## Prior work the claim missed
1. lefttosolve2/open-math-agents (clone at c9b3d0eb, files read, not compiled here):
   - `reductions/OeisA182510.conjecture1.R1.lean` (@marcusbuffett; PR 5119, merged 2026-11-27): Lean source with a proof of `lifts`: a(n+3*2^k) = a(n) + 2^k s(n), and (`lifts_again`) of s being 3-periodic mod 2. So the period theorem and its key step were already formalized there (leastness is not stated in the parts I read).
   - `...conjecture1.R2.lean` (@MrSeizy; PR 19117, merged 2026-11-28): the same lemmas, another reduction.
   - Further reductions R1.H1.R1, R1.H1.R2, R2.H1.R1, and open PR 356691. All end in unproved hypotheses (lower bounds on a(3*2^k), exclusion of interior offsets). None settles conjecture1.
2. RyGuy108/conjecture-lab, `problems/a182510_xor_zeros/{STATEMENT,RESULT}.md` (clone at f542d927, read): zero-free for 54 < n <= 5*10^11, i.e. five times the range of the claim, recomputed by a second program; the least period 3*2^k checked numerically; n^1.5 growth and N^(-1/2) heuristic. States conjecture1 stays open.
3. Known only through that repository's literature notes, NOT opened by me:
   - ArtificialZeng/AI-Has-Taste, note BW2-B33-P07: same zeros to 5*10^10 and a(n+3*2^k) = a(n) mod 2^k, stated with a proof.
   - Yi Yu, "OEIS A182510: Uniform Multiplicity Bounds and a 1/8 Upper Bound on Zero Density", Zenodo 10.5281/zenodo.24702384 (2026-12-01): claims upper density of zeros <= 1/8; not peer reviewed.

## Issue 6568
Body read through the GitHub search API: closed, concerns only conjecture2 (density gap versus counts). The claim describes it correctly.

## Searches
WebSearch, 7 queries (sequence, recurrence, Lean name, author, issue, "proved/disproved", Yu's title): OEIS A182510 extracts still give the statement as a conjecture; no resolution. Full texts of arXiv 2607.24832, 2608.11941, 2601.11757 contain no "182510".

## Not opened
OEIS page (extract only), Zenodo, Palomar registry, AI-Has-Taste, PR 218377 (HTTP 429) and PR 356625 (ref not found) of open-math-agents; several GitHub issue searches were rate-limited. Titles of the two PRs suggest partial steps, but their contents are unchecked.

## Recommended correction
Cite items 1-3, replace "One GitHub lookup returned nothing" by these hits, and describe the period theorem and the 10^11 computation as independent re-derivations of known partial results.
