# Referee report: arXiv:2405.01863, Section 8, question (7)

**Result: no flaw found (refuted = false). Whether the result is new remains open.**

**Statement.** Compared with the text of v2: it is the paper's question. The colour of the first edge is indeed not prescribed there.

**Proof.** I re-derived every step of writeup.md by hand: Lemma 1 (Tutte count, including one large component), pieces P1/P2,
Lemma 2 (orbit argument, the merged cycle for b <= a, all four combinations), Lemma 3, S1/S2 and the four types with their mirror
images, Lemma 4 (i)-(iv) with the special cases r = 1, r = 2, m = 2, i = m-1, Lemmas 5-7, and Section 4 (1)-(4). All hold.
In particular, the path starting blue in Lemma 4(i) and in the I+/I- case is legitimate, because the cover is minimal over both starting
colours; and the "all cycles are of type H+ or I+" reduction follows from Lemma 6 for cycles that have several types too.

**Own computations** (`referee/brute.cpp`, exact subset DP over all pairs x, y; no code shared with the author):
- K_5 and K_9: all regular colourings with the red neighbourhood of vertex 0 fixed (2 and 14634; the latter times 70 is 1024380,
  the number of labelled 4-regular graphs on 9 vertices). No failure.
- K_13: 6000 and K_17: 150 random or structured colourings. No failure.

**Author's SAT script.** Read, and rerun for K(3,3), K(4,4), D(3,4) and G(2;2), (4;2), (2;2,2), (1;3,2), (3;2,3), (2;3,3), (4;2,2),
(2;2,2,2), (1;7): all UNSAT. This includes two shapes the author had not rerun after the script was corrected. I did not rerun the
other shapes or `proof_algorithm.py`; the proof does not depend on them.

**Literature.**
- Section 6 of the source paper quotes Bang-Jensen, Gutin and Yeo (1998) as: an alternating Hamilton *ab*-path exists iff the vertices
  can be covered by an alternating ab-path and disjoint alternating cycles. With that, Lemma 1 alone would answer the question.
  With prescribed ends the quoted form is false: `referee/k7_quoted_theorem.py` gives a K_7 with such a cover and no alternating Hamilton
  ab-path. Search extracts give the 1998 theorem without prescribed ends. The write-up should mention this.
- W. S. Chou, Y. Manoussakis, O. Megalakaki, M. Spyratos, Zs. Tuza (1994): an extract says that they characterise, for 2-edge-coloured complete graphs, alternating
  paths with given ends through a given vertex set. Taking all vertices, this may be a criterion for the present
  problem, from which the result might follow. This is the main novelty risk and should be read before any claim of novelty.
- No source stating the result was found by cloud/prior.py or web searches.
- Not opened: the 1994 paper (numdam.org) and the Bang-Jensen-Gutin survey (cs.rhul.ac.uk), both unreachable here; Bang-Jensen-Manoussakis 1995
  and Manoussakis 1995 (no accessible copy found). Not searched: Zenodo, Palomar, Semantic Scholar citations; some GitHub queries were rate-limited.

**Minor.** The write-up says "more than 100000 runs", the claim says over 130000. The proof is not formalised (`draft.lean` contains `sorry`).
