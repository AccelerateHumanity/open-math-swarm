# Erdos778.erdos_778.parts.ii: literature check of the partial claim

Verdict: REFUTED AS A LITERATURE/STATUS CLAIM. The mathematics is not contradicted by anything found.
The flaws are the prior-art account and the status given for 9 <= n < N0.

## Flaw 1: stronger public claims are missing
The write-up names only Didin/Pimenov (n >= 3^158) and solved-conjectures issue 893 as prior claims, and says
"the formal target stays open for 9 <= n < N0". Public claims made before 2026-12-25 cover far more:

1. https://github.com/srfahd/erdos-778 (Fahd AfwAllah). Cloned; README.md, proof.md, stars.md, SUBMISSION3.md read.
   - Claims Bob wins the (1:2) game for EVERY n > 3, i.e. exactly the formal target, by ranges 4-7, 8-10, 11-20,
     21-41, 42-56, 57-71, 72-86, 87-130, 131-135, n >= 136.
   - Git dates: n >= 136 on 2026-12-22 00:36 +0100 (stars.md); all n > 3 on 2026-12-22 02:19 +0100 (SUBMISSION3.md).
   - Stated status: AI-devised, no human review, no formal verification. The repository says that erdosproblemaday.com
     reviewed it as PARTIAL (submission wnfcdu): finite checks reproduced, potential arguments left for review.
   - stars.md alone (a 6-section hand proof) gives n >= 136, against 5.4e31 here. I read it and saw no error, but this
     was not a full referee check. I recomputed its final inequality F(n,k) < 3^(C(k,2)-2k+5) with my own code: it
     holds at the top of every interval for k = 11..1099, starting at n = 136. Programs in the repository were not run
     and the proofs for 21-135 were not checked.
2. Zenodo 25331825, "Partial solution of upgraded #778 for 1:1 case, full solution for 1:2 case and relative results on
   clique games". Search extract only: v5, about 17 December 2026, says the (1:2) problem is completely solved,
   with small n the hardest part.
3. Zenodo 24566781, the earlier version. Search extract only: about 26 November 2026, open only for n <= 690.
4. n = 8, 9 for (1:2): erdosproblemaday.com/day/778-bob-wins-k8-and-the-large-n-claim-refereed and
   kairossignal.com/proofs. Search extracts only. So n = 9 was already reported, while the write-up lists it as
   uncovered (it does mention a certificate for 8, 9 in passing).

So the explicit threshold 5.4e31 is no improvement on the public record: 690 and 136 were claimed earlier, as was the
full statement. Whether those claims are correct is not established here. "Open" may stand only in the sense
"no reviewed or formal proof seen".

## Flaw 2: citation of Cambie-Provoost
"Cambie-Provoost report agreeing results up to n = 8" follows a list that starts with the (1:2) game. In
arXiv 2505.03497v2, Proposition 9 reports 3 <= n <= 8 for the unbiased Clique(n) only. I found no (1:2) clique
computation there; it conjectures that case and proves (1:3) for all n >= 4 (Theorem 8).

## What holds
- No contradiction with a known theorem: the result agrees with arXiv 2410.18304v2 (Theorem 3, bias 4 for large n;
  Conjecture 1) and with the bias-2 conjecture in arXiv 2505.03497v2.
- verify.py re-run: 444 intervals verified, k = 136..300. The argument itself was not refereed under this lens;
  see the separate correctness report.
- 3^158 is confirmed by the text of trureturing issue 9481 and by a search extract of Zenodo 21940324.
- Formal Conjectures main still marks parts.ii as research open.

## Repair
Cite items 1-4, drop any suggestion that the threshold improves the record, change the status sentence, and correct the
Cambie-Provoost sentence. What remains is an independent proof of a weaker, already claimed statement.

## Not opened
All Zenodo records, erdosproblems.com (page and forum), erdosproblemaday.com, kairossignal.com, Palomar registry,
Guy 1983. solved-conjectures issue 893, and formal-conjectures issues 940 and 10670, were seen only as search
extracts (GitHub API rate limit, or not served here).
