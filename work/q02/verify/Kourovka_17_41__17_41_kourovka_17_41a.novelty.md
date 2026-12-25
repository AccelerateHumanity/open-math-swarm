# Referee report: Kourovka 17.41(a), partial result (lens: literature/novelty)

**Verdict: not refuted.** The claim is a conditional assembly of published theorems. It is consistent with every source I could reach, and it does not contradict any known theorem. The problem is still open: no source I reached resolves 17.41(a) or (b), or the orthogonal case.

## Checked
- **Kourovka v51, 17.41** (read, /root/lab/papers/1401.0300v51.txt, line 5567). The editors' comment lists (b) for almost simple groups with alternating, sporadic, PSL, PSU and PSp' socle (Baikalov 2017; Burness 2023; Baykalov JGT 28 (2025) and IJAC 35 (2025)). It also lists the Vdovin reduction and Burness's maximal case. There is no comment on orthogonal or exceptional socles, and no resolution.
- **Vdovin, arXiv:1011.4341v4** (read). Theorem 1 has the form the claim quotes. The text says Theorem 1 "reduces both parts of Problem 1 to almost simple groups".
  - **Lemma 11** (p. ~8) already proves the claim's Step 1, and proves more: if S is solvable and k = max{Base(G), 6}, then Reg(G,k) >= 5.
  - So the claim's Step 1 is not new; it is a weaker special case of Vdovin's own lemma.
  - It also means the "What remains" condition is stronger than needed. By Lemma 11, base size **<= 7** (not <= 6) for solvable T in the orthogonal almost simple groups would be enough for (a).
  - This is an overstatement of the remaining gap, not a false step.
- **Exceptional socle.** Burness-Liebeck-Shalev 2009 gives b <= 6 for every primitive action of an exceptional almost simple group. I saw this only in search extracts and citations, and checked it via 2511.08705 through the earlier correctness report. Since solvable T is contained in a core-free maximal subgroup, b(TL,T) <= 6. Burness (arXiv:2006.10510v3, read in part) gives b <= 3 only for *maximal* soluble H, so it does not by itself cover arbitrary solvable T.
- **Orthogonal case still open.** Baykalov arXiv:2408.08510 (search extract, and the earlier report read it) says the orthogonal paper is "being prepared". The Crossref record of the IJAC paper (search extract) says the same. Searches found no 2025-2026 posting of it.
- **Zheng, arXiv:2611.32149v1** (read the introduction). It treats 17.41(a) and (b) as open and proves a different result: the optimal Babai-Goodman-Pyber exponent b0 ≈ 3.8141. It does not contradict the claim.

## Novelty
The ingredients and the reduction are all explicit in the literature. Vdovin even remarks that the Cameron-conjecture base-size results are relevant, and his Lemma 11 removes the regular-orbit condition for k >= 6. So "(a) holds unless an excluded orthogonal composition factor occurs" is an immediate corollary of published results. Specialists very likely know it.

I found no source that states this corollary explicitly. That is not evidence it is new.

## Sources not opened
- Burness-Liebeck-Shalev 2009 and Baykalov IJAC 2025 (search extracts only).
- Baikalov 2017 and Burness 2023 (only cited).
- Zenodo, the Palomar registry, and GitHub issue/PR search (not run).
