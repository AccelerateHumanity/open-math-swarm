# Arxiv/2612.03591/OlsonConstants.lean: Erdős threshold and Subocz conjecture

Verdict: **partial** (finite computation and an elementary reduction). Neither target is resolved.

## Formal statements

* `Arxiv.«2612.03591».erdos_olson_threshold`: for every finite abelian `G : Type` and `A : Finset G`,
  `Real.sqrt (2 * |G|) ≤ |A| → ¬ IsZeroSumFree A`.
* `Arxiv.«2612.03591».subocz_conjecture`: `olsonConstant G ≤ olsonConstant (ZMod |G|)` for every finite abelian `G`.

I found no formalization flaw. Zero-sum free sets are closed under subsets, and the set in the `sInf`
contains `|G|`, so `olsonConstant G` is 1 + (largest size of a zero-sum free subset). The trivial group
satisfies both statements (`√2 ≤ |A| ≤ 1` is impossible).

## Prior art (seen through search extracts only; no paper was opened)

* Han, Liu, Zhong (arXiv:2612.03591): both statements for all sufficiently large orders.
* Subocz (2000): values of Ol(G) for all abelian groups of order at most 55; cyclic groups of even order to 64.
* Selfridge's conjectured value for even n, maximal zero-sum free size ⌊√(2n-3)⌋ in C_n, equals ⌈√(2n)⌉-1 for
  even n. So the lower bound below is a known kind of construction; no novelty is claimed for it.
* No proof for all orders and no counterexample was found. arxiv.org, zenodo.org and the Palomar registry
  could not be opened. For issue 9801 and pull requests 9802 and 11462 only the merged code was read, not the
  discussion; that code leaves both targets as `sorry`.

## 1. For even order, Erdős's threshold implies Subocz's inequality

**Claim.** Let n = 2m. (a) C_n has a zero-sum free set of every size t with t² < 2n.
(b) If the Erdős threshold holds for one group G of order n, then Ol(G) ≤ Ol(C_n).
(c) If it holds for C_n, then Ol(C_n) = ⌈√(2n)⌉.

**Proof.** (a) For 0 ≤ i < t put level l(i) = ⌊(i+1)/2⌋, that is 0,1,1,2,2,..., and a(i) = l(i) + m·((i+1) mod 2).
The levels sum to ⌊t²/4⌋ ≤ t²/4 < m. In particular each l(i) < m, so the a(i) are distinct integers in
[0, 2m). Suppose a nonempty set I of indices has Σ a(i) ≡ 0 mod 2m. Modulo m this gives m | Σ_I l(i) < m,
so all levels in I are 0 and I = {0}. But a(0) = m is not 0 mod 2m, a contradiction.
(b) Let A be a zero-sum free set in G of size Ol(G) - 1. The threshold gives |A|² < 2n, so by (a) C_n has a
zero-sum free set of the same size.
(c) (a) and the threshold together say the largest zero-sum free size is the largest t with t² < 2n. ∎

(b) is proved in Lean, without sorry and with only the standard axioms, as `Swarm.subocz_of_threshold_even` in
`work/q01/lean/Arxiv_2612_03591_OlsonConstants/EvenOrder.lean`; (a) is `Swarm.exists_zeroSumFree` there. This was
compiled with the checker's `--probe` mode. It was not submitted, because it proves neither target.

For odd order, size t in C_n is reached by {1,-2,3,...,t} once n > t(t+1)/2 - 2 (t ≥ 4), so given the Erdős
threshold only t²/2 < n ≤ t(t+1)/2 - 2 is left to treat.

## 2. Exhaustive computation

**Result.** For every abelian group G with 2 ≤ |G| ≤ 128: no zero-sum free set of size ⌈√(2|G|)⌉ exists, and
Ol(G) ≤ Ol(C_|G|). So any counterexample to either statement has order at least 129.
This is a computation, not a Lean proof. Per-order results, with Ol(C_n), are in `summary_2_128.txt`.

Program `zsfg.cpp`, driver `drive.py`, in `work/q01/scratch/Arxiv_2612_03591_OlsonConstants/`; logs `r*.txt`.

* Depth-first search over subsets, carrying the bitset S of all subset sums (including the empty sum). An
  element x can be added iff -x is not in S; afterwards elements whose negative is in the new S are discarded.
* Pruning: for disjoint A, B with A∪B zero-sum free, |Σ(A∪B)| ≥ |Σ(A)| + |Σ(B)| (nonempty sums), a standard
  lemma. With r elements to add, the branch is cut if |Σ(S)| + F(r) > n-1, where F(1..7) = 1,3,5,8,13,19,24 are
  the published minima (Eggleton–Erdős; Gao et al.; Yuan–Zeng), and F(r) = 24 + (r-8) for r ≥ 8 follows from them.
  The result relies on those published values.
* Symmetry: in the first four levels one representative is tried per orbit of the pointwise stabilizer in a
  subgroup of Aut(G) (all of Aut(G) if it has at most 20000 elements); a processed orbit is then excluded.

Checks: `brute.py`, a separate naive program without pruning or symmetry, gives the same Ol(G) for all 44 abelian
groups of order 2 to 28. `verify_witnesses.py` rechecks every zero-sum free set printed for a cyclic group.
No run timed out.

## What remains open

Orders above 128 and below the threshold in the Han–Liu–Zhong theorem. I could not read whether that threshold is
explicit. Closing the gap needs an effective |Σ(A)| ≥ ⌈|A|²/2⌉ for all zero-sum free A with |A| ≥ 17 or so; I have no
argument for that.
