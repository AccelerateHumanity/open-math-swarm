# Referee report, correctness lens: WOWII GraphConjecture40.conjecture40 (partial result)

Verdict: NOT refuted. Every step checked holds. The conjecture itself stays open; the claim says so.

## Formal statement
Read the statement and the definitions of `pathCoverNumber`, `largestInducedForestSize`, `b`. All values are integers, so the
statement is 2f >= p + b + 1. For connected bipartite G, b = n. The write-up matches.

## Steps re-derived by hand
- Lemma 1: S with B\Lambda(S) induces stars; adding one y in Lambda(S) joins distinct star centres, so no cycle. Correct.
- Theorem 2: trimming B-ends leaves j <= k alternating paths with 2(a-j) edges; tau <= a-k. Cases (a)-(d) correct.
- Addendum (e): the maximum deficiency of G' is at most k (also for S empty and S not containing x0); deleting x0 loses at most one edge. Correct.
  The two-copies example is right: no y meets all optimal S, and G has a linear forest with 12 >= 2*4+1 edges.
- Proposition 3: both cases correct, including a = 2.
- Theorem 4: adding k full vertices gives the double Hall property; deleting t of them from the cycle leaves t <= k paths; the cases
  a = 1 and a = 2 are handled correctly.
- Corollary 5: correct.

## Cited sources (opened as text)
- arXiv:2310.05248: Conjecture 1, "Conjecture 2 implies Conjecture 1" and Theorem 5 (maximum degree at most 3, no further condition) say
  what is claimed.
- arXiv:2502.10903v2: Theorem 1.5 is stated for snp and 3 <= |X| <= 7, |Y| unrestricted. "dHp implies snp for |X| >= 3" is asserted there
  as not difficult; I checked it (any two X-vertices have two common neighbours, so deleting one vertex cannot disconnect G[S u Lambda(S)]).
- The proofs of these two theorems were not refereed; the result depends on them.
- Ozols's repository: the README and the related-work section agree with what the write-up says about them.

## Independent computation
Own C++ code (`work/q10/scratch/verify/gc40_correctness.cpp`): f by all vertex subsets, p and the smallest path cover of A by subset DP,
k by all S. No code shared with the claimant.
- All connected bipartite graphs with (a <= 3, b <= 7) or (a = 4, b <= 5), as labelled A and multisets of neighbourhoods: 14011 instances.
- 5675 random connected ones with 3 <= a <= 7 and 9 <= n <= 13, of which 3083 have maximum degree <= 3.
Checked: Lemma 1 (both parts), smallest cover of A <= k, l >= 2(a - cover), l >= 2 tau, l >= 2 tau + 1 under (a), (b), (c) or k = 1,
the bound in (e), and Conjecture 40 itself. No failure. 1284 and 376 instances lie in the class the write-up leaves open (k >= 2,
n + p even, no optimal S with Lambda(S) nonempty, f = b + k), so that gap is real for the method. Condition (d) was checked by hand only.

## Remarks, not flaws
- The missing unit is needed for the conjecture, so 2f >= p + b alone proves Conjecture 40 for a graph only when n + p is odd or (b)-(e) or k = 1 applies.
- Not opened: issue 4702 (GitHub rate limit), Zenodo, Palomar, the WOWII page, L. Rutz's candidate proof. One web search for the latter
  and one for a resolution of the Lavrov-Vandenbussche/Salia conjectures (extracts only) showed none in the finite case. Novelty was not judged.
