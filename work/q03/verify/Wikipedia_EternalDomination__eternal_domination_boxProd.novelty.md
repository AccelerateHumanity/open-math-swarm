# Literature check: EternalDomination.eternal_domination_boxProd

Verdict: not refuted. The sources I could reach show no earlier resolution, and the partial claims contradict no theorem found. The data agree with published data wherever I could compare them.

## Status of the question
- Read: Klostermeyer, Mynhardt, *Domination, Eternal Domination, and Clique Covering*, arXiv:1407.5235 (Discuss. Math. Graph Theory 35 (2015) 283-300). Question 7.9 is exactly the target; this is the original source ("the Vizing-like problem for eternal domination seems challenging"). The write-up does not cite it.
- Read (passage): the same authors' survey, arXiv:1407.5228, Problem 10.7. It asks the question and refers to the paper above, as claimed.
- Search extract only: Driscoll, Klostermeyer, Krop, Magnant, Taylor, AKCE Int. J. Graphs Comb. 17 (2020) 708-712. It proves g(G strong H) >= a(G) g(H) and gives families with strict inequality for the Cartesian product. The extracts do not claim a resolution. The full text could still contain more.
- Web searches (several wordings, up to 2026) gave no proof or counterexample.

## Consistency with known results
- **A.** The Cartesian product is a spanning subgraph of the strong product, so A follows at once from the AKCE theorem. The write-up mentions that theorem but should say A is a corollary, hence known.
- **B.** No statement of t(G box H) >= t(G)t(H) found in the literature. I read the proof and found no error.
- **C.** Uses the Klostermeyer-MacGillivray bound as quoted in the Lean file. I read the proof and found no error.
- **Prisms.** Krim-Yee, Seamone, Virgile, arXiv:1902.00799 (abstract and introduction read): infinitely many G have g(G) = t(G) and g(G box K2) < t(G box K2). So g < t does occur on products. This is compatible with B and with the target.
- **D, values of g.** MacGillivray, Mynhardt, Virgile, *Eternal Domination and Clique Covering*, arXiv:2110.09732 (relevant passages read): Proposition 17 gives g = t up to 9 vertices, and Table 9 lists exactly two connected 10-vertex graphs with g < t, `IEhbtj{ro` and `IEhbtn{ro`. These are the write-up's two exceptions, string for string. This part of D was already published and should be cited.
- **D, enumeration.** OEIS A177439 (search extract; data from G. Royle) gives 10, 17, 370, 5530 vertex-critical graphs on 7, 8, 9, 10 vertices. Passing to complements and allowing joins, the write-up's connected counts 1, 0, 8, 7, 353, 5159 (n = 5..10) predict 1+1+8 = 10, 10+7 = 17, 17+353 = 370, and 370+5159+1 = 5530 (the last 1 is two copies of C5). All agree. The extract gives 1 for n = 6 where these counts predict 2 (K6 and the wheel W5); W5 is vertex-critical, so the OEIS term looks wrong, not the write-up.
- 5528*5529/2 = 15,282,156, as claimed.

## Not checked
- I did not rerun the independent-set search over the pairs or the attacker search for the four C5 pairs. Neither has a published counterpart that I found.
- Not opened: AKCE full text and conference abstract, OEIS page, Zenodo, Palomar registry, Virgile's thesis.
- GitHub issue and pull-request searches mostly failed on the rate limit; the one that answered showed only PR 9377, which added the statement. The local clone has only 5 pull-request branches, none touching this file; its main branch still has the target as `research open`.

## Suggested corrections (not flaws in the claim)
1. Cite arXiv:1407.5235, Question 7.9, as the origin.
2. State that A is a corollary of the AKCE theorem.
3. Cite arXiv:2110.09732 for the g < t graphs, and A177439 as a check on the counts.
