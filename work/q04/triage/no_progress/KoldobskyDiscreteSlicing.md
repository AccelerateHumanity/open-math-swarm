# KoldobskyDiscreteSlicing: koldobsky_discrete_slicing_linear, koldobsky_discrete_slicing_general_lattice

## Formal statements
- `koldobsky_discrete_slicing_linear`: there is C > 0 such that for all n ≥ 2 and every convex, compact, origin-symmetric K ⊆ EuclideanSpace ℝ (Fin n) whose ℤ^n points span ℝ^n, some y ≠ 0 satisfies
  #(K ∩ ℤ^n) ≤ C · n · vol(K)^{1/n} · #(K ∩ y^⊥ ∩ ℤ^n).
- `koldobsky_discrete_slicing_general_lattice`: the same statement for Λ = T(ℤ^n), with vol(K)/|det T| in place of vol(K).

## Formalization check (faithful)
- The spanning hypothesis puts ±v_1..±v_n (linearly independent lattice points) in K. So K contains their convex hull, which has volume ≥ 2^n/n! > 0. The rpow therefore has a positive base, and no statement is vacuous.
- K is compact, so K ∩ ℤ^n is finite and `ncard` is the true count, with no junk value of 0.
- y ranges over all nonzero real vectors, matching the source problem. Only lattice hyperplanes matter in any case.
- The general-lattice version is equivalent to the ℤ^n one: apply T⁻¹, which gives vol(T⁻¹K) = vol(K)/|det T| and maps central hyperplanes to central hyperplanes. Both say d_n = O(n).

## Literature status
- Best published upper bound: d_n = O(n^2 ω(n)/log n), about O(n^3 log^2 n) with the Reis–Rothvoss flatness bound (Freyer–Henk, PAMS 2024, arXiv 2303.15976).
- O(n) is known only when vol(K) ≤ c^{n^2} (Regev, arXiv 1608.04945). O(n) is also known for unconditional bodies (Alexander–Henk–Zvavitch).
- Lower bound Ω(n) from the cross-polytope (Alexander–Henk–Zvavitch 2017).
- **Unverified claim.** A Zenodo preprint, "The dimension dependence of Koldobsky's central lattice slicing inequality" (DOI 10.5281/zenodo.24596275, about Nov/Dec 2026, author listed by a mirror as Yiheng Fang), claims exactly the linear bound C·n. I saw only search-engine extracts of its abstract, because zenodo.org and the mirror cannot be reached from here. The proof sketch in the abstract has two parts:
  - The section perpendicular to a minimum-width lattice direction has lattice width at least half of w(K).
  - Volume estimates handle large width, and a parity argument handles small width.
- I found no arXiv version, no journal version and no expert confirmation. Experts stalled at n^2 ω(n) for about 3 years, so this claim needs careful refereeing.

### Check of the first sketched step (my own argument)
The first step is true and elementary. Take y primitive in the dual lattice, attaining the minimal lattice width w = 2h_K(y). Let H = y^⊥. Every primitive dual direction of H ∩ ℤ^n lifts to z + t·y with z ∈ ℤ^n, and
h_{K∩H}(z) = inf_{t∈ℝ} h_K(z + t y).
Let t = t_0 + s with t_0 ∈ ℤ and s ∈ [0,1]. Symmetry and subadditivity give
h_K(z + t y) ≥ h_K(z + t_0 y) − s·h_K(y) ≥ w/2 − s·w/2.
The same bound holds with 1 − s, using t_0 + 1. Hence 2h_{K∩H}(z) ≥ w/2.
This step alone does not give O(n). The difficult part is comparing discrete and continuous counts without losing factors in n. I could not read that part of the preprint.

## Verdict
Open, no_progress. I make no claim. Next step: obtain the full text of the Zenodo preprint (it needs zenodo.org access) and referee its large-width volume-estimate step and its small-width parity step.

## Sources not opened
zenodo.org, globalresearchspace.com, Palomar registry, Semantic Scholar. GitHub issue search was rate-limited.
