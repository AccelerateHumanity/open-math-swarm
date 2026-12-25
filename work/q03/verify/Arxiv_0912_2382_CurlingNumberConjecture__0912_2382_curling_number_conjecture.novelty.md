# Literature referee report: Arxiv.«0912.2382».curling_number_conjecture (partial result)

Verdict: **not refuted** under the literature lens. No source reached states the theorem r(m) -> infinity for all integer seeds, resolves the conjecture, or contradicts the claim. The write-up's prior-work section is incomplete and needs the corrections below before it is used.

## Must be added to the write-up

1. **github.com/fireheartjerry/curling-number-conjecture-research** (public repository; commit ff64d47, 2026-07-29; natural-language notes, unrefereed). The write-up does not mention it. It treats hypothetical counterorbits over any integer alphabet and overlaps heavily:
   - `research/reductions.md` Lemmas 1 and 3: tail values come from the seed, and steps up are at most 1. This is Lemma 1 of the claim.
   - `research/reductions.md` Lemmas 5 and 6: 2 occurs infinitely often (via Mignosi-Restivo-Salemi 1998), and the recurrent values form an interval {2,...,M}. So the interval part of Corollary 2, with a = 2, is stated there, without Hughes's T2.
   - `research/one_sided_threshold_ancestry.md` Theorem 1 and Corollary 2: runs of values >= k (k >= 3) are uniformly bounded. This matches Lemma 3 once a = 2, by a different proof. Theorem 3: late maximizing roots at labels >= 4 are bounded, which gives r(m) -> infinity along steps with c_m >= 4.
   - `research/golden_bad_cuts.md`, "Removing a finite context from a fixed-origin tower": if a fixed-origin tower exists, all but finitely many of its roots, at the least such origin, are autonomous seeds. This is a conditional relative of Corollary 1.
   - Mega ledger section 10 (also the Frontier-Descent Memo): a binary counterexample implies one whose seed is an exact square or cube and never needs earlier context.
   - What it does **not** contain, as far as I found: the theorem itself. It leaves infinite fixed-origin square and cube towers open, and the claimed theorem excludes exactly these.
   I read the notes named here in the relevant parts and searched the rest by keyword; the archive has 437 files. I did not check its proofs.
2. **Yi Yu, three Zenodo preprints (30 Nov and 1 Dec 2026)**, doi:10.5281/zenodo.24703427, 24711952, 24711964: explicit step bounds for restricted seed families. Hughes's README says his T3 contains their reach-1 statements but none of their step bounds. "Known partial results: Hughes and Mukhi" is therefore incomplete. Seen only through search extracts and Hughes's README.
3. Computational, less important: github.com/Sajidsaj/curling-number-search (Omega(n) for n = 49 to 52; unrefereed). Seen in README extracts.

## Cited sources checked

- arXiv:math/0602498: Corollary 6 reads "The sequence A(m) contains every integer >= m", as cited. Section 5.1 (Finiteness Conjecture) already remarks that new values force a 1 and that an infinite orbit is bounded.
- arXiv:1212.6102 and 0912.2382: state the conjecture as open; keyword scan and selected passages only. Theorem 23 of 1212.6102 (merging with Gijswijt's sequence) assumes the conjecture; no conflict.
- Mukhi, PDF in his repository: Theorem 10 and Corollary 12 are for seeds over {2,3} only, as claimed, and his induction and square step match the attribution. The claim is consistent with his theorem.
- Hughes, README and Challenge.lean: T2 is for every nonempty integer seed, as claimed. T12 matches Lemma 2. Lean not run.
- Formal Conjectures main (local clone): statement still `research open` with `sorry`, and identical to the file reviewed.

## Proof check (done because the public archive lists the excluded case as open)

I re-derived Lemmas 1 to 3, both cases of the theorem and both corollaries by hand and found no gap. In particular:
- Case c = a: the first copy ends at f, r(f) >= s gives an a-th power of length <= p inside it, and shifting by (a-1)p stays inside the power.
- Case c >= a+1: the interval [s+q'-R, s+q'+cq-1] does have period q, which needs only q >= R, q' >= 2q and c >= 2. It gives R+1 consecutive values >= a+1.
- `scratch/verify/curling_pigeon.py`: the pigeonhole step held on 4000 random constructions; the first 4 in A^(2) is at 42 and the first 5 in A^(3) at 343, matching the published values.

## Searches

Nine WebSearch queries (conjecture status, proof or counterexample, Lean, Hughes, Mukhi, Yi Yu, Finiteness Conjecture, Gijswijt's sequence, OEIS comments). MathWorld extract: general conjecture open; Hughes 2026 cited. One GitHub repository search ("curling conjecture") succeeded with 4 results.

## Not opened or not completed

- Zenodo, Palomar, OEIS, MathWorld and Semantic Scholar pages (extracts only, or nothing).
- GitHub issue and pull-request searches: rate limited every time, so discussion there is unchecked.
- `cloud/prior.py`: timed out without output.

Suggested wording: "the sources that could be reached show no earlier statement of the theorem; parts of Lemma 1, Lemma 3 and Corollary 2 appear in the July 2026 public archive of fireheartjerry."
