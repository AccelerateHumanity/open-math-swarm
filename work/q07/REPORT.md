# Slice q07: summary (unreviewed working notes)

40 problem files, 65 entries, all files completed. Nothing here is a claim of a new result.

## Accepted by the Lean checker (both are formalization issues, and both results were already known)
- `DedekindNumber.M_eq` (Wikipedia/DedekindNumber.lean): the statement asks only for some function equal to M, so Kisielewicz's 1988 formula closes it. It misses the efficiency question in the docstring. An earlier Lean proof is joelcanary/kisielewicz-dedekind-lean (PALOMAR-2026-11-24-000019). Entry: `final/Wikipedia_DedekindNumber_b292f62e.json`.
- `Erdos1172.erdos_1172.part1` (ErdosProblems/1172.lean): a corollary of the Erdős–Rado theorem (1956) as written, tagged open, probably a mis-transcription of ω₃ → (ω₂+2)²_ω (Baumgartner–Hajnal–Todorčević, p. 2). Earlier Lean proofs are in tokengr1nder/Erdos1172 and lefttosolve2/open-math-agents. Entry: `final/ErdosProblems_1172_bc0d77cf.json`.

## Settled elsewhere (credit to others; not checked by compiling)
- `Erdos1117.erdos_1117.part.b`: false, by Yunpeng Li, arXiv:2610.15067, Corollary 2; recorded in formal-conjectures PR 8187.
- `Erdos1172.erdos_1172.part2`, `part3`: proved in Lean by tokengr1nder/Erdos1172 (commit 7f82f613) and in lefttosolve2/open-math-agents.
- `Buchi.buchi_problem`: Lean proof by Evan Sinclair Smith, github.com/evnsnclr/buchi-palomar (PALOMAR-2026-12-19-000026, linked in formal-conjectures PR 11127). A second proof is by Alpöge, an anonymous collaborator and Claude (AndrewVSutherland/alpoge-anon-claude). `buchi_problem_M5` stays open: Xiao, arXiv:2412.16740, claims it, but the paper is unrefereed.
- `Hall.weak_hall_conjecture`: Lean proof by Sigurd Høystad, github.com/saasom/weak-hall-conjecture (PALOMAR-2026-12-19-000152, linked in PR 11141). It rests on OpenAI's machine-checked but unrefereed abc development (openai/math).

## Partial results (they survived the correctness referee; neither is new in substance)
- `Erdos1143.erdos_1143`: extremal(α,u) ≥ u^{6/11} via Katz–Tao. The novelty referee notes that this follows from Green–Ruzsa (arXiv:1712.02108, Prop. 4.1) together with Katz–Tao.
- `Erdos1131.erdos_1131.parts.i`: exact values M(2)–M(7). The novelty referee found a public claimed resolution for all n (Howe, Huffman, Kohlmeyer, Kruer, github.com/Ghuffy1/erdos-1131-exact-minimum, Nov 2026), and the n = 4 cubic was already published.

## Formalization flaws
- DedekindNumber.M_eq and Erdos1172.part1 (above).

## Limits of this run
- The GitHub search API was over its limit for most of the run and GraphQL is refused here, so many issue and pull request searches did not run. To compensate, all 8,451 pull request heads of formal-conjectures were fetched with git and checked for changes to each file.
- The Palomar registry, Zenodo, arXiv, the OEIS, erdosproblems.com and Wikipedia were blocked. Literature work used web-search extracts and arXiv's bulk copy.
- Auto mode stopped one write of the Agrawal triage notes file. The result (no progress) is saved in `items/Wikipedia_Agrawal.json`.
