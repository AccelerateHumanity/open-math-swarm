# Literature check: Arxiv.«2611.07082».k4_free_balanced_bipartition

Verdict: not refuted (partial, conditional claim). Two attribution/strength remarks to add.

## Findings
- No proof or disproof of the 425/6498 bound in the sources reached (WebSearch, formal-conjectures main and PR 10961,
  open-math-agents, shaivsaga/formal-math-shelf). The last repository says "Unrestricted 425/6498 conjecture remains open".
- Input (B), sum <= n^2/9, is confirmed by search extracts only: extracts of arXiv:2605.05346 (Balogh, Buczek, Grzesik, Kuc) and
  arXiv:2611.07082, which says the n^2/9 conjecture of Balogh, Clemen and Lidicky was recently proved.
- PR 10961 (diff read): only a bound strictly below 0.0671. Described correctly.
- Open Math Agents files read, not run: R1 (bipartite), R1.H1 (triangle-free), R2 (3-colourable unconditional; joins with a regular
  triangle-free graph under cited estimates H1). Described correctly.
- Derivation rechecked by hand: |e(A)-e(A^c)| <= S/2 + n/2; max <= n^2/18 + S/4 + o(n^2); 64/6498 = 32/3249, so S <= 128/3249 n^2;
  S <= n(maxdeg-mindeg)/2 gives 256/3249 = (16/57)^2. Correct. No conflict with the sharp example (S = 425/3249 n^2).

## Remarks (not refuting)
1. The regular case is known and unconditional. Xu and Zhang (arXiv:2412.13485, extract) say Reiher's sparse-half theorem
   (arXiv:2108.07297, some half spans <= n^2/18) implies the balanced-partition conjectures for regular graphs. The write-up
   presents it only "under (B)" and does not cite this. 
2. The same argument from Reiher's theorem needs no (B): e(A^c) <= n^2/18 + S/2 + O(n), so the conclusion holds for
   S <= (64/3249) n^2, hence for maxdeg-mindeg <= (128/3249) n. (B) only doubles the range. The claim is thus a routine extension.
3. Unmerged open-math-agents PR 247941 (header read) also states the case of graphs within n^2/1000 edge deletions of 3-colourable; not mentioned.

## Limits
Not opened: arXiv papers (extracts only), Zenodo, Palomar, Semantic Scholar. GitHub issue search was rate limited; cloud/prior.py
listed 9 items by title. The numerical search was not rerun. No near-regular version was found in the extracts, but the full papers could not be checked.
