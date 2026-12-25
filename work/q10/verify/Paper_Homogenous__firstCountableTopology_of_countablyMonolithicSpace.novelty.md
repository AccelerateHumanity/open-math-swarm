# Referee report (literature lens): Homogeneous.firstCountableTopology_of_countablyMonolithicSpace

Verdict: not refuted as a modest partial claim. Part A is a published result of Arhangel'skii, not just "possibly folklore". The problem itself is not resolved by the claim, and the sources reached show no resolution.

## Literature
* A is known. Search extracts of Arhangel'skii, "On power homogeneous spaces", Topology Appl. 122 (2002) 15-33, state that every omega-monolithic compact space of countable tightness is first countable at a G_delta-dense set of points, and that an omega-monolithic locally compact power homogeneous space of countable tightness is first countable. The second contains A. The survey of Arhangel'skii and van Mill, "Topological Homogeneity" (Recent Progress in General Topology III, 2014), also states the dense-set fact (extract). Cite these for A.
* B uses only Arhangel'skii 1969 and Cech-Pospisil. The same Cech-Pospisil argument under c < 2^{omega_1} is in Juhasz-van Mill, "On sigma-countably tight spaces", arXiv:1607.00517 (extract). Standard.
* C, D, E: no earlier statement found. No contradiction with a known theorem found.
* Problem 15: Arhangel'skii 2013 (Bul. Acad. Stiinte Repub. Mold. Mat. 73, 37-46) lists it as open, posed in 1987 (extract). No later resolution found.
* Open Math Agents (local clone, 25 Dec 2026): the reduction R1 splits on separability; H1 (separable) is proved, H2 (non-separable) is described as open. This agrees with the claim. The absorbing-space construction in the Problem 14 proof (Rules/Valid, pairwise clopen tests, masks, root vertices) is as described in D; its first part was read, not compiled.

## Mathematics, re-derived by hand
* A: correct. Countable stages have compact metrizable closure; tightness makes the union closed; compactness gives the contradiction.
* B: correct.
* C: correct. (2)=>(1): Z = P x Z, so P absorbs P, and the swap gives homogeneity; countable products preserve omega-monolithicity. (1)=>(2): use Y^omega.
* D: correct under its hypothesis (uncountably many non-G_delta default points at vertices without mask restrictions). The one-line summary omits the "no mask" restriction; the write-up states it.
* E: correct. Since w(Y) >= k always, it only excludes the case k = w(Y) = w(Y)^omega.

## Not opened
Seen only as search extracts: Arhangel'skii 2002 and 2013, Arhangel'skii-van Mill 2014, Juhasz-van Mill (a word search of the bulk text for "monolithic" gave nothing). Not seen: Arhangel'skii 1987, Zenodo, Palomar registry. The GitHub issue/PR API was rate-limited; the only hit was the known PR 94405.
