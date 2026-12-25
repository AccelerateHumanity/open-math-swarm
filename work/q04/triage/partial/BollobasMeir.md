# Arxiv.«2603.22010».bollobas_meir / bollobas_meir_three: triage notes

## Formal statements
`tourSum k x = ∑ i : Fin n, (√(∑ j, (x i j - x (finRotate n i) j)^2))^k`, the closed tour. For n = 1 it is 0, and for n = 2 each edge counts twice, which is what the source intends.
- `bollobas_meir`: for every k ≥ 4 and every finite X ⊆ [0,1]^k, some bijection σ : Fin |X| ≃ X has tourSum ≤ 2·k^(k/2), where the power is a real rpow.
- `bollobas_meir_three`: k = 3, with bound 2^(7/2).

These match Conjecture 1.6 of Gordeev (arXiv 2603.22010) and Conjecture 5.5 of Balogh–Clemen–Dumitrescu (arXiv 2310.02839, scaled form). We found no formalization flaw. The edge cases X = ∅ and |X| = 1 give 0 ≤ bound. Points are distinct because X is a Finset, but the supremum is unchanged, since clusters of nearly equal points are allowed.

## Prior art
- Sources read in full (local arXiv copies): Gordeev, arXiv 2603.22010v1, and BCD, arXiv 2310.02839v3.
- Web searches found no resolution. The MathWorld entry and Gordeev's slides were seen only as search extracts.
- `prior.py`: the GitHub searches were rate-limited, and Zenodo, Palomar and Semantic Scholar are blocked on this machine, so none of these were searched.
- fc-main: the file is unchanged since it was added in #9871.

Known results:
- c_k ≤ 2e(k+1)k^(k/2), and c_k = k^(k/2)(2 + o(1)) (Gordeev).
- BCD Thm 1.4: for k ≥ k0 (about 29), the conjecture holds for every X ⊆ {0,1}^k.
- c_3 ≥ 2^(7/2), from the even-weight code. For k = 4 there are two extremal sets: the antipodal pair and the 8-point even-weight code.

The conjecture is open for every fixed k ≥ 3.

## Partial computational result (new as far as the reachable sources show; computer check, not Lean)
Claim: the conjecture holds for every X ⊆ {0,1}^4 and every X ⊆ {0,1}^5.

- k = 4 (`k4.cpp`). Every one of the 65519 subsets with |X| ≥ 2 was enumerated, and Held–Karp with the exact integer weights h^2 (h = Hamming distance) gives the optimal tour. The maximum is 32 = 2·4^2, reached by exactly 10 sets: the 8 antipodal pairs and the 2 parity codes. The distribution was 2:32, 4:24, …, 30:32, 32:10.
- k = 5 (`k5.cpp`). Write X = X0 ∪ X1, split by the last coordinate, so X0 and X1 are subsets of {0,1}^4.
  - If one part is empty, X lies in a 4-face. The best tour there has cost ≤ 64, using weights h^(5/2).
  - Otherwise splice: take a Hamiltonian u→v path of X0 and a Hamiltonian x→y path of X1 (a single point when |Xi| = 1), joined by the edges u–x and v–y. Their weights are (1 + d(u,x))^(5/2) and (1 + d(v,y))^(5/2). Minimize over u, v, x, y. This is an upper bound on the optimal tour.
  - X0 was taken up to the 384 symmetries of the first 4 coordinates (402 classes), and X1 ranged over all subsets, giving 26.3M pairs.
  - Every pair has a spliced tour ≤ 100, except one class, the antipodal pair (cost 2·25√5 ≈ 111.80). The bound is 2·5^(5/2) = 111.80, so the margin is ≥ 11.8, which is far larger than any float32 rounding error.
  - Conclusion: max over X ⊆ {0,1}^5 = 2·5^(5/2), and it is attained only by antipodal pairs.
- The splice criterion of BCD's greedy argument (`thr.py`, `thr2.py`), with known A(n,d) bounds, does not reach small k. It works only for k ≥ 12.

## Heuristic search (continuous points)
`hc.cpp`: hill climbing plus annealing over point sets in [0,1]^k, with an exact Held–Karp optimal tour cost. It was run for k = 3, 4, 5 and n ≤ 10, 40 s per case; the k = 6, 7 runs were not finished.
- The ratio optimal/bound never exceeded 1.000000.
- The maximizers found were always (clusters at) the known vertex configurations.
- This is evidence only, not proof.

## What remains
The full continuous statements are open. A proof for k = 3 or k = 4 would need a sharp argument, and current methods lose a factor of k. Tractability is 1.

Scripts: /home/user/open-math-swarm/work/q04/scratch/Arxiv_2603_22010_BollobasMeir/
