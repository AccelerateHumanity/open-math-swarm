# Paper/ReedOmegaDeltaChi.lean

**Status: both open targets remain unsettled. No proof or counterexample was found.**

## Formal statements
- `ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture`: for every `G : SimpleGraph V`, `V : Type`, `2 * chromaticNumber ≤ ecliqueNum + emaxDegree + 2` in ℕ∞.
- `ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs`: the same for `Fintype V`, with `cliqueNum` and `maxDegree`.

For finite values this says χ ≤ ⌈(ω+Δ+1)/2⌉, which is Reed's conjecture. No formalization flaw was found (the empty graph gives 0 ≤ 2; infinite ω or Δ makes the statement trivial).

## Checked in Lean: the two targets are equivalent
`work/q10/lean/Paper_ReedOmegaDeltaChi/Equiv.lean`, theorem `Swarm.equivalence`. It compiles without `sorry`; axioms propext, Classical.choice, Quot.sound. It was compiled with the checker's probe mode only: it is not a proof of a target, so it has no PASS id.

Finite ⇒ infinite: if ω+Δ = ∞ there is nothing to prove. Otherwise ω+Δ = m. Every finite subgraph H has ω(H) ≤ ω and Δ(H) ≤ Δ, so 2χ(H) ≤ m+2 and H is ⌊(m+2)/2⌋-colourable. By De Bruijn–Erdős (Mathlib `nonempty_hom_of_forall_finite_subgraph_hom`) so is G. Infinite ⇒ finite: the extended parameters are at most the finite ones. This is a standard compactness argument, not progress on the conjecture.

## Smallest open case
Δ ≤ 4 follows from Brooks. Kang and Rosenfeld (arXiv:2309.10876, Conjecture 3) name as the smallest open triangle-free case: every 5-regular triangle-free graph is 4-colourable. Grünbaum conjectured the opposite. They prove the triangle-free bound for Δ ≥ 524. Goedgebeur (arXiv:1707.07581, Claim 10) gives the triangle-free case up to 24 vertices, and up to 31 vertices when χ ≥ 6. So a triangle-free counterexample has at least 25 vertices. Rabern (arXiv:math/0604499) proves the conjecture when the complement is disconnected, when χ > ⌈n/2⌉, when α ≤ 2, and when Δ ≥ n − √(n+7).

## Search for counterexamples (none found)
Program: `work/q10/scratch/Paper_ReedOmegaDeltaChi/s.cpp`. It computes ω exactly and looks for a proper colouring with ⌈(ω+Δ+1)/2⌉ colours; each colouring found is re-verified edge by edge. Cases covered by Brooks or by Δ+1 colours are skipped.
- All circulant graphs with 11 ≤ n ≤ 33 (connection sets up to multipliers), degree ≥ 5: 35,977 graphs needed a test and all satisfy the bound (`circ.txt`).
- Random Cayley graphs of permutation groups of order 16 to 128, degree 5 to 12: 11,015,746 samples (with repetitions), including 6,250,553 of degree 5 and triangle-free; all satisfy the bound (`cay.txt`, seed 7). This is a sample, not an exhaustive check, and is limited to vertex-transitive graphs.
- A run for n = 34 to 38 did not get a compute slot and was not done.

## Sources not reached
The GitHub issue and pull request search was rate-limited on every attempt; Zenodo, the Palomar registry, Semantic Scholar, erdosproblems-type pages, Open Problem Garden and MathOverflow were not opened. A resolution posted only there could have been missed. Web searches showed no resolution. No local copy of a Formal Conjectures pull request changes this file.
