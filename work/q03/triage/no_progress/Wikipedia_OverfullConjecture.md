# Wikipedia/OverfullConjecture.lean: no_progress

Target: `OverfullConjecture.overfull_conjecture`

```lean
theorem overfull_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V < 3 * G.maxDegree →
      (G.chromaticIndex = G.maxDegree ↔ ¬ HasOverfullSubgraph G)
```

The formal statement is the Chetwynd-Hilton Overfull Conjecture for ALL finite simple graphs: n < 3*Delta implies (chi'(G) = Delta iff no induced S with Delta(G[S]) = Delta(G) and e(G[S]) > Delta*floor(|S|/2)). Read against the source, no formalization flaw found: the inequality is strict, so the Petersen graph minus a vertex (n=9, Delta=3) is excluded; n=0, n=1 and Delta=0 are excluded by the hypothesis; induced subgraphs suffice. No new mathematics was produced here. Literature found: (1) Chen-Folz-Shan, arXiv:2611.32763v3, Theorem 1.1, claims it for all n >= n0 (n0 not explicit) already for Delta > 2*floor((n-1)/8)-1, with a linked Lean repository. (2) In the public Open Math Agents repository, the forward direction for n >= 2^99 (step R3.H1) and the reverse direction (R3.H3) have Lean proof files at every leaf, and a reduction file derives the range n < 2^99 from the single level Delta = floor(n/3)+1 together with an Edmonds step that also has a proof file. That level is reduced to four statements about critical/regular graphs, for which I found no proof files on its main branch. (3) As reported in arXiv:2607.10947, the conjecture is known for n <= 10, for Delta >= n-3 and for Delta = 4. So on the sources reached, the all-orders formal statement remains unsettled for a finite range of orders, far beyond exhaustive search. One leaf file (R3.H1.R1.H2.R1.H1.R1.H2) is listed but could not be fetched (HTTP 429), so its content was not seen. None of these external Lean files was compiled here, and the preprint proofs were not checked.

## Next step
Prove or refute the base level Delta = floor(n/3)+1 for n < 2^99, e.g. one of the four Open Math Agents leaves (R3.H2.R1.H2.R1.H1 to H4). Separately, bridging the n >= 2^99 result to the Formal Conjectures definitions would give a large-order variant, not the target.

## References
- Chen, Folz, Shan, Sharp bounds for the Overfull Conjecture in graphs and multigraphs, arXiv:2611.32763v3 (introduction and Theorem 1.1 read; proof not checked)
- https://github.com/Altifina-Dev/overfull-lean commit 318aa42f (README, Statements.lean and V60Main.lean read in part; not compiled)
- https://github.com/lefttosolve2/open-math-agents commit 0c210ece, files wp-overfull-conjecture.* (reductions read in part; not compiled)
- Chen, McDonald, Shan, Towards the Overfull Conjecture II, arXiv:2607.02270 (abstract read)
- Ge, Gutin, Qi, arXiv:2607.10947 (introduction read; source for the small cases)
- Brinkmann, Steffen, Chromatic-index-critical graphs of orders 11 and 12, European J. Combin. 19 (1998) 889-900 (search extract only)

## Checks and limits
- The leaf check of the Open Math Agents tree was a listing of files on its main branch plus a text search for `sorry`, axioms and `native_decide`; nothing was built. Its definitions (line-graph chromatic number, not necessarily induced subgraphs) differ from the target's.
- No counterexample search was run.
- Not reachable: Palomar registry, Zenodo. cloud/prior.py had not returned results; the GitHub issue and pull request searches were run directly instead, on the phrase "overfull conjecture".
