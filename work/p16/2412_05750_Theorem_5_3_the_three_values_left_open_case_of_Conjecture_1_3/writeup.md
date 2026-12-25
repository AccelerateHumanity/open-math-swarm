# The Coprime BHR Conjecture for the support {1, 6, 18}: v = 47, 49, 59

**Source.** O. Agirseven, M. A. Ollis, *A Coprime Buratti-Horak-Rosa Conjecture and Grid-Based
Linear Realizations*, arXiv:2412.05750v2, Conjecture 1.3 and Theorem 5.3.

**Definitions.** Vertices 0,...,v-1; the edge {x,y} has length min(|x-y|, v-|x-y|). A multiset L of
size v-1 is realizable if some Hamiltonian path of K_v has L as its multiset of edge lengths.
Conjecture 1.3: if supp(L) is contained in {1,...,floor(v/2)} and every element of L is coprime to
v, then L is realizable. It "holds for a set" when it holds for all multisets with that set as
support. Theorem 5.3 proves it for {1,6,18} except possibly for v = 47, 49, 59.

**Statement.** For v in {47, 49, 59} and all a, b, c >= 1 with a+b+c = v-1, the multiset
{1^a, 6^b, 18^c} is realizable.

**Verdict.** True. With Theorem 5.3 of the paper, the Coprime BHR Conjecture therefore holds for the
support {1,6,18} at every v for which it applies. The other values of v rest on the paper's
theorem, which was not re-proved or formalized here.

## Proof

There are C(45,2) = 990 triples for v = 47, 1081 for v = 49 and 1596 for v = 59, 3667 in
all. For each, `certificates.txt` contains a line `v a b c p_0 ... p_{v-1}` giving an explicit
Hamiltonian path. All triples are covered directly, so no reduction from the paper is used, in
particular not its list of ten remaining cases for v = 59.

`verify.py` checks independently of the search that each line is a permutation of 0,...,v-1, that
its edge lengths are {1^a,6^b,18^c}, and that every triple occurs. Output:
`all 3667 multisets verified`.

`solution.lean` proves the same statement in Lean 4 with Mathlib. The paths, translated to start at
0, are coded as numbers whose base-6 digits are the steps +1,+6,+18,-1,-6,-18; the kernel evaluates
a checker (`decide +kernel`, no `native_decide`) that is proved sound in the file.

## How the paths were found

`search.cpp` walks on the Hamiltonian paths of the circulant graph on Z_v with lengths 1, 6, 18.
A move is a Posa rotation: join an end of the path to a neighbour w and delete the edge at w that
closes the cycle. This changes one edge length. Wang-Landau (flat-histogram) weights on (b,c) push
the walk to rarely seen triples. Runs of at most 150 seconds per v found every triple.

    g++ -O2 -o search search.cpp
    ./search 47 150 1 ; ./search 49 150 1 ; ./search 59 150 1

`gen.py` builds `solution.lean` from `head.lean`, `certificates.txt` and `tail.lean`.

## Prior art and what remains uncertain

No earlier settlement was found by 25 December 2026. arXiv:2502.00164 and arXiv:2507.00059 were
searched as text and do not mention this support or these orders. The open formal-conjectures pull
request 10006 only states the general conjecture. GitHub issue search was partly rate-limited;
Zenodo, the Palomar registry and Semantic Scholar could not be reached. The realizability claim
itself has no known gap.

## References

- arXiv:2412.05750, arXiv:2502.00164, arXiv:2507.00059
