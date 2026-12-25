# Szymanski's conjecture: triage and computations in dimensions 5 and 6

**Target.** `SzymanskiConjecture.szymanski_conjecture : ∀ n (σ : Equiv.Perm (Fin n → Bool)), RoutesOn n σ Set.univ`.
`RoutesOn` asks for paths p v from v to σ v, pairwise without a common dart (directed edge). The statement matches
the usual conjecture. n = 0 and fixed points are harmless (nil path). No formalization flaw was found.

**Status.** Not settled here. No resolution was found in the sources we could reach. Reported in the literature (seen in the file's docstring
and search extracts, papers not opened): true for n ≤ 4 (Baudon, Fertin, Havel 2001); false for shortest paths when
n ≥ 5 (Lubiw 1990). Later "strong counterexamples" (Briët et al., Combinatorica) are, by the title, about shortest-path routing.

**Prior partial results that overlap with ours.**
- Boppana and Raghavendra, "Optimal self-routing of linear-complement permutations in hypercubes" (1990), treat affine
  permutations in every dimension, with an extension to circuit-switched cubes according to a search extract. We could not open the paper, so we do not know
  whether it already gives dart-disjoint routing. We therefore claim no novelty for the affine computation below.
- The GitHub project 1337isnot1337/solved-conjectures (`results/szymanski-almost-all`, issue 1479) says it is self-audited without independent review. It claims
  routing for all but a fraction O(n^(-10^-6)) of requests (Lean-formalized according to its README), and full routing of every permutation that differs from the antipode
  on at most four starts, in every dimension. The latter covers our transposition and 3-cycle cases. It states that the conjecture remains open.
  We read the README, ANTIPODAL-REPAIR, REVIEW and FOUR-START in part, and did not check the proofs or run the code.
- A pull request Okidoki9903/unsolved-science#1747 (title: "cut saturation & Q_1 edge-disjoint routability") was seen by title only (GitHub rate limit).

**Verdict: no_progress** on the target; what follows is supporting computation.

**Computation.** Every affine permutation x ↦ Ax + t (A in GL_5(F_2), t in F_2^5) of Q_5 can be routed.
- Reduction: routability is invariant under conjugation by coordinate permutations and by translations. Conjugating by
  translation by s changes t by (A+I)s. So it is enough to take A up to simultaneous row/column permutation and t modulo im(A+I).
- `route affine 5` enumerates these 175036 pairs, and finds a routing for each. Each routing is re-checked in the program
  (endpoints, consecutive darts, no dart used twice).
- `burnside.py` computes the expected number of pairs independently by Burnside: 21004320/120 = 175036 (n = 4: 1942). Both agree.

**Other permutations tested, all routed.** a denotes the antipodal map, which uses all n·2^n darts, so these are the instances with least slack.
- n = 5 and n = 6: all a∘(transposition) and a∘(3-cycle) up to translation (961 and 3969 instances).
- n = 5: 101000 random a∘(product of at most 8 transpositions); 3000 random permutations; the 56 end points of
  hill climbs that maximise the router's effort.
- n = 6: 200 random a∘(product of at most 8 transpositions).
- For n = 6 the first router run (`route.cpp`) left 160 instances open. They fall into 19 classes under coordinate permutations and
  translations (`cls6.txt`), and `route2.cpp` (same algorithm, slower cost growth, more iterations) routed all 19.
  An exact SAT run on them (`sat.py`) was stopped without output; it contributes nothing.

**Limits.** This is a computation in C++, not a Lean proof. Routings were checked in memory, not saved. The random tests and
hill climbs are evidence only: n = 5 for all permutations remains open, as does the general conjecture.

Code: `work/q03/scratch/Wikipedia_SzymanskiConjecture/`.
