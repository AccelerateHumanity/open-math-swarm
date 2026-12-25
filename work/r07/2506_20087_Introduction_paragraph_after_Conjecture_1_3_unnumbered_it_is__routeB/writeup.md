# Route B: duplicate of route A (conjecture false)

**Source.** O.-H. S. Lo, *On minors of non-hamiltonian graphs*, arXiv:2506.20087v1, Introduction, paragraph after Conjecture 1.3.

**Statement.** Every minor-minimal 4-connected non-hamiltonian graph G has an odd number of vertices and is bipartite, with one part consisting of (|V(G)|+1)/2 vertices of degree 4.

**Verdict: duplicate.** Route A refuted the statement with a graph on 11 vertices and 25 edges and has an accepted Lean disproof. The proof is in route A's folder; nothing here is needed for it.

## Independent check of route A

- The graph is K_{4,6} with parts {p0..p3}, {s0..s5}, minus p0s0, p1s1, p2s2, plus a vertex t joined to s0, s1, s2, p3 (graph6 `J?D|uro{F_?`). `filt.cpp`, written before route A's result was seen, reports it 4-connected, non-hamiltonian, not of the conjectured form, and minor-minimal. The minimality test goes through all contractions and, in each, searches for a 4-connected non-hamiltonian spanning subgraph.
- Route A's Lean file was recompiled: no errors, axioms propext, Classical.choice, Quot.sound.

## Computations made here (by computer, not proved)

Bipartite graphs with parts k+1 and k and minimum degree at least 4 (nauty genbg), tested for exact minor-minimality with `filt.cpp`:

| order | edges tested | minor-minimal graphs found |
|---|---|---|
| 9 | all | 1 (K_{4,5}) |
| 11 | all | 3 (24 edges each) |
| 13 | 28 to 31 | 13 (28 edges each) |
| 15 | 32 and 33 only | 16 |

All of these have the conjectured form.

Of all connected graphs on 10 vertices with minimum degree at least 4 and 20 to 24 edges, 6 are 4-connected and non-hamiltonian, and none is minor-minimal.

Replacing one vertex of the larger part by an adjacent pair (`split.cpp`, orders 12 and 14, base graphs with no edges inside the smaller part; for order 14 only base graphs with 28 to 30 edges) gave no minor-minimal graph. Route A's example has an edge inside the smaller part, p3t, which these searches leave out.

An attempt to reduce 34-vertex Petersen inflations to a minor-minimal graph did not finish and shows nothing.

## Not settled

Whether every minor-minimal 4-connected non-hamiltonian graph has odd order, or has a vertex set T whose deletion leaves |T|+1 components.

## Prior art

prior.py and two web searches found no earlier resolution. GitHub issue search was mostly rate-limited; Zenodo, Semantic Scholar and the Palomar registry could not be opened.
