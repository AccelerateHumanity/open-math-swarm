# Erdos778.erdos_778.parts.ii: correctness check of the partial claim

Verdict: NOT refuted. The partial statement (Bob wins for n >= 53972103595008291268474687193089 and for 4 <= n <= 8)
holds. The write-up has one small false coverage statement, repaired below. The formal target (all n > 3) is not settled,
as the claim says.

## Argument (each step rederived)
- Lean encoding: Alice wins iff omega(blue) <= omega(red), Alice moves first, a short last turn takes what is left. Matches.
- Potential: Alice adds exactly (r-1)phi(e), Bob subtracts phi(f) and never raises phi; first move at most a factor r. Correct.
- Round: psi(f1) >= psi(f2) >= tau while two star edges are free, psi(e) <= psi(f2), so Omega drops by at least eta*tau. Correct.
- Consequences 1-3, the deletion bound 2T/(t+1), the degree bound D+t, and shrinking C_i to integer size: correct.
  The size recursion is increasing in M for all parameters used (checked), so running it from a covers [a,b].
- End: v_1..v_{k+1} is a blue clique; red cliques meet the blue clique V* in at most one vertex, so omega(red) <= k. Correct.
- Tail k >= 301: constants, j! >= 3*101^j, the value at k = 301 and the growth step were checked exactly;
  the recursion was also run directly for k = 301..340. Correct.

## Defect found (routine, does not change the result)
"N0 <= n <= N(300) covered by 444 intervals" is not literally true. The intervals stop at
7809078586636081764916321107255489540450242126658719729854038671360, but N(300) as defined (with n^k/k!) is
7809078620475638618248985349726147004519135682809574578417544316728. About 3.4e58 values of n lie in neither range.
They are covered by the same parameters k=300, r=2.8, g=100, t=2000: (A) holds exactly at N(300), and the recursion
from the lower end of the gap finishes at 35965678 >= 1. An interval should be added to ranges.json.

## Data (own code, scratch/verify/e778/)
- ranges_check.py: all 444 intervals satisfy (A) and (R) in exact arithmetic, no internal gaps, k = 136..300.
- gap.py: the missing interval above.
- solve.cpp (own (1:2) solver, clique-bound pruning, sound relabelled memo): Alice wins n = 2, 3; Bob wins n = 4..8.
- sim.py: strategy played for k = 3, 4 on 10 vertices against random, star-first and greedy Alice;
  every per-round and per-stage inequality held exactly (541 rounds). An illustration, not a proof.

## Sources
- Consulted in extract, local text: arXiv 2505.03497v2 (bias 3 for all n >= 4, bias 2 conjectured) and 2410.18304v2
  (Theorem 3, bias 4 for large n). Both state what is quoted. Their proofs were not checked. The n <= 8 computation located
  in 2505.03497 is for the (1:1) clique game; I did not find one for (1:2) there.
- Not opened: Zenodo 21813052 and 21940324, the two GitHub issues, erdosproblems.com, Palomar registry, Guy 1983.
  Priority and the quoted 3^158 threshold were not examined under this lens.
