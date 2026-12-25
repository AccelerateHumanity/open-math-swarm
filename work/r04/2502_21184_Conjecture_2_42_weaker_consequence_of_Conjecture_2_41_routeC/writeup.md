# Conjecture 2.42 is false: Möbius value −2, found through a 6-cycle in a conflict graph

Source: A. Khoroshkin, I. Makedonskyi, *Bubble sort and Howe duality for staircase matrices*,
arXiv:2502.21184v5, Conjecture 2.42.

**Verdict: the conjecture is false.** Three explicit intervals with μ = −2 are given below, for #S = 9, 11 and 12.
Each was checked by the defining recursion, directly from the definition (`verify_direct.py`).
The 11- and 12-element examples were found here. The 9-element one was found by the agent on route B of
this project, working at the same time, and is re-checked here with separate code.

## Statement

(S,≻) is a finite poset with an injective order-reversing v: S → {1<…<m} such that v(s)<v(t)<v(r) and s≻r
imply t≻r (Definition 2.1). D_S(λ) is the set of compositions d ∈ Z_{≥0}^m whose nonzero entries are the parts
of λ, with d_l = 0 for l ∉ v(S), and d_{v(s)} ≥ d_{v(t)} whenever s≻t (Definition 2.3, Notation 2.7). The order is
induced from the strong Bruhat order of S_mλ whose minimum is the decreasing rearrangement:
x ≤ y iff every decreasingly sorted prefix of x is entrywise ≥ the one of y. (Definition 1.15 literally compares
inversion sets; (1.18), the reference to [BB, Th. 2.1.5] and the examples show that the strong order is meant.)

**Conjecture 2.42.** The Möbius function of D_S(λ) takes values in {−1,0,1}.

## Counterexamples

S = {s_1,…,s_m}, v(s_i)=i, and the only relations are s_i ≻ s_{i+1} for i in the list. Such an S satisfies
Definition 2.1: the sets S_{⪰s} are {i} or {i,i+1}, and there is no index strictly between i and i+1.
Bars mark the two-element chains.

| m | relations i | a | b | size of [a,b] | μ(a,b) |
|---|---|---|---|---|---|
| 9 (route B) | 2,4,7 | 5 (6 3) (3 2) 4 (5 1) 2 | 3 (5 2) (4 1) 3 (6 2) 5 | 443 | −2 |
| 11 | 3,6,8 | 2 5 (7 0) 4 (6 3) (5 1) 4 2 | 0 2 (5 1) 4 (7 3) (5 2) 6 4 | 5738 | −2 |
| 12 | 3,6,9 | 2 4 (5 0) 6 (8 1) 2 (7 3) 6 4 | 0 2 (4 1) 3 (6 2) 5 (8 4) 6 7 | 8572 | −2 |

In the last two rows one part of λ is 0. This is allowed (the nonzero entries form λ), and adding 1 to
every entry gives an isomorphic poset without zeros. The first row has λ = (6,5,5,4,3,3,2,2,1).

*Verification.* `verify_direct.py` lists all z with a ≤ z ≤ b by extending prefixes, testing only
S-dominance and the prefix criterion, sorts them by a linear extension and applies
μ(a,a)=1, μ(a,z) = −Σ_{a≤y<z} μ(a,y). It prints the values in the table. The search below is not used in the verification.

A finite check on 443 elements settles the conjecture. A hand computation for the 9-element example, and a proof
that μ is unbounded, are in the write-up of route A of this project.

## How the 11- and 12-element examples were found (heuristic, not needed for the proof)

Let every ≻-chain of S and every group of equal parts have size at most 2. Replace a and b by the least permutations
over them. By Rota's formula for Galois connections and Verma's theorem, μ(a,b) is, up to sign, the signed count
Σ(−1)^{ℓ(x)−ℓ(a)} over the permutations x ≤ b in the double coset of a. When the double coset is free, x is a set of
"column swaps" (exchange the entries of a chain) and "row swaps" (exchange two equal values).
Let D(n,t) = #{i≤n : a_i≥t} − #{i≤n : b_i≥t}. A column swap at positions n,n+1 uses up 1 of D on a vertical segment in
column n, a row swap uses up 1 of D on a horizontal segment in row t. So a column swap and a row swap which are both
available exclude one another exactly when the segments cross at a cell with D=1.

If only these pairwise exclusions matter, μ is ± the signed count of independent sets of a bipartite graph.
By the theorem of Chudnovsky, Scott, Seymour and Spirkl (the Kalai–Meshulam conjecture), such a count can leave {−1,0,1} only if the graph has
an induced cycle of length divisible by 3; in a bipartite graph the shortest one is a 6-cycle, whose count is
1−6+9−2 = 2. It is therefore natural to look for three vertical and three horizontal segments crossing in
a hexagon. `hexagon.py` states the existence of such a,b as a constraint problem for the solver CP-SAT:

* m = 9, 10: no solution (this excludes only this particular pattern, with three separate swaps of each kind and no entry
  shared by two swaps that exclude each other; the 9-element example above lies outside it);
* m = 11: solution found (`hexmin.py`, which also minimizes ΣD);
* m = 12: solution found in seconds.

The pairwise description is not proved here, and it needs care when two swaps share an entry. An earlier version of the
model omitted the extra cell used in that case and returned a pair with μ=+1. This is why only the
recursion counts as verification.

## Relation to known cases

* λ with distinct parts: values in {−1,0,1} (Corollary 2.34 of the paper). No contradiction: all λ above have repeated parts.
* Earlier work in this project (branch cloud/p13) reported no violation for #S ≤ 8 by exhaustive computation, so #S = 9 would be minimal.
  That computation was not repeated here.
* All three examples have S a disjoint union of chains, that is, they are intervals in double coset posets
  S_I\S_m/S_J with the Bruhat order.
* Conjecture 2.41 (shellability) had already been refuted in this project; Conjecture 2.42 was the weaker statement left.

## Prior art and uncertainty

The tracker lookup and two web searches showed nothing settling the conjecture; three of the four GitHub phrase searches were
rate-limited, and Zenodo, the Palomar registry and Semantic Scholar could not be opened. The theorem on independent sets is
quoted from memory and is used only as motivation.

Lean: no separate formalization was made on this route, because route B is formalizing the 9-element example.

## References

* A. Khoroshkin, I. Makedonskyi, arXiv:2502.21184v5.
* G.-C. Rota, On the foundations of combinatorial theory I, 1964.
* M. Chudnovsky, A. Scott, P. Seymour, S. Spirkl, Proof of the Kalai–Meshulam conjecture, Israel J. Math. 238 (2020).
