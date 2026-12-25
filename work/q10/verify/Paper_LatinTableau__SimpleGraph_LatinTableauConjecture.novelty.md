# Literature referee: LatinTableau.SimpleGraph.LatinTableauConjecture (partial claim)

**Verdict: not refuted, but the prior-art section is materially incomplete and must be corrected.**
I found no published resolution of the full conjecture, no contradiction with a known theorem, and no false step in the
proof of Theorem 1 on reading. However, stronger public results exist, and the key tool is in a paper the claim itself cites.

## Prior work the claim misses

1. **P. Wu, Q. Peng, "The Latin Tableau Conjecture for at most five distinct row lengths"**, v1.1.0, 5 Dec 2026,
   doi:10.5281/zenodo.24833810, https://github.com/zxcipo753/latin-tableau-five-lengths (repository cloned; introduction, reduction and
   README read). Main theorem: the conjecture holds for every Ferrers diagram with at most five distinct positive row lengths,
   with no bound on size. Unrefereed, computer-assisted, AI-assisted; I did not check its proof or run its code.
2. **P. Wu, Q. Peng, "Dominant colorings of Ferrers diagrams with few distinct row lengths"**, Dec 2026, doi:10.5281/zenodo.24833929,
   https://github.com/zxcipo753/ferrers-dominant-colorings (README read). Claims all diagrams with at most three distinct row lengths.
3. **P. Wu, Q. Peng, "Antidiagonal peeling, entropy flows, and multi-budget reductions for the Latin Tableau Conjecture"**, 9 Dec 2026,
   https://github.com/zxcipo753/antidiagonal-peeling-entropy-flows-latin-tableau-conjecture (abstract read). Treats the general case as open.
4. **Chow, Fan, Goemans, Vondrak, arXiv:math/0205288, Section 7** (read), which the claim lists as a reference without mentioning this:
   * Lemma 5: for the line graph of ANY bipartite graph, a uniform stable set cover (= CDS-colouring) exists iff there is a chain of
     k_i-stable sets of maximum size at the breakpoints of the CDS. With two distinct CDS values the chain is trivial, so such graphs are CDS-colourable.
   * Its proof uses alternating-path switching to make the difference of consecutive chain members have degree at most k_i - k_{i-1}.
     For two blocks this is exactly the key step of Theorem 1 (a maximum a-colourable F whose complement has degrees at most D - a).
   * Proposition 12 = Folkman and Fulkerson 1969, Theorem 3.1: a criterion for edge colourings of bipartite graphs with at most two distinct class sizes.
   Theorem 1 is therefore a mild extension: Lemma 5's two-block step plus equitable colouring, allowing spread 1 inside each block.
   The literal statement with spread 1 was not found in a source I could open.
5. R. McAuley, "A constructive AI proof of the Latin Tableau Conjecture with applications", academia.edu/144327967 (2025): claims the full conjecture.
   Seen only as a search extract, which calls it an attempt; not accepted by any source found. It should be listed as an unverified claim.
6. S. Petkov, Hexagon 2612.01620 (lambda_1 <= 2 lambda_l): seen only through a search extract of MathWorld, as the claim says.

## What this does to the claim

* Computed (`scratch/verify/lt_novelty.py`): in the 9x9 box Theorem 1 covers 12363 of 48619 diagrams (claim's number confirmed; also 247, 801, 2255, 5587 for n=5..8).
  1305 of them have at most two CDS values and follow directly from Lemma 5 of math/0205288.
  **All 12363 have at most five distinct row lengths**, so none is outside the Wu-Peng theorem.
* `lt_novelty2.py`: in block-size enumeration and random samples I found Theorem 1 applying only for at most 4 distinct row lengths
  (no case among all block sizes <= 2 with 5 or 6 lengths, nor in about 0.3 million, 0.19 million and 0.13 million random diagrams with 5, 6, 7 lengths).
  This is an observation, not a proof. If the Wu-Peng theorem is correct, Theorem 1 adds no Young diagram seen in these tests; its remaining content is the short, computer-free
  proof and the validity for general bipartite graphs.
* The exhaustive run over 58,996 diagrams with 3 distinct row lengths tests a case that Wu-Peng claim to have proved. Only the samples with 6 or more lengths go beyond their theorem.

## Required corrections

* Replace "no source was found" by a citation of math/0205288 Lemma 5 and Proposition 12 (Folkman-Fulkerson, de Werra).
* Add the three Wu-Peng preprints, and say that they cover all diagrams with at most five distinct row lengths if correct.
* Do not present "no size limit" as the distinguishing content.

## Checked and consistent

* arXiv:2408.04086: 12x12 verification, first four parts, Proposition 1 (de Werra), Figure 2 with CDS (5,3,1) not colourable: all as cited.
* PR 11680 diff read: it states the wide partition conjecture, a different statement.
* arXiv:2511.10548 and 2610.29291 treat wide partitions; neither settles this conjecture.
* arXiv:1807.06556 Lemma 2 (augmenting paths for k-edge-colourable subgraphs of bipartite graphs) is close to the augmentation step; it does not state Theorem 1.
* Proof of Theorem 1 read line by line: no gap found. The computations with HiGHS/CP-SAT were not re-run here.

## Not opened

Zenodo pages, academia.edu paper, Petkov preprint, Folkman-Fulkerson 1969 and de Werra 1971 originals, Palomar registry, Semantic Scholar;
GitHub issue/PR search was rate limited, and Open Math Agents pull requests 268283 and 305843 were not read.
The sources I could reach show no earlier accepted resolution of the full conjecture.
