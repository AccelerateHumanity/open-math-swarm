# Conjecture 13 of arXiv:2301.10578 is false

**Source.** M. Dębski, J. Grytczuk, P. Naroski, M. Śleszyńska-Nowak, *Strongly proper connected coloring of graphs*, arXiv:2301.10578v2, Section 3, Conjecture 13 (journal version: Annals of Combinatorics, 2023, doi 10.1007/s00026-023-00676-w; only the arXiv version was read).

**Statement (verbatim).** "Let P be any honest property of sequences. Then there exists a constant t(P) such that every 2-connected graph G satisfies P-c(G) ≤ t(P)."

`P-c(G)` is the least number of colours in an edge colouring of `G` in which every two vertices are joined by a path whose colour sequence satisfies P. P is *honest* if (i) nonempty blocks of sequences with P have P; (ii) if S, T have P and use disjoint alphabets, then ST has P; (iii) there are arbitrarily long sequences with P over some finite alphabet.

**Verdict.** False. The disproof is accepted by the Lean checker (`solution.lean`, theorem `Swarm.solution : ¬ Swarm.Statement`, id `own_arXiv_2301_10578_Conjecture_13_baf6411f`, axioms propext, Classical.choice, Quot.sound only).

## The property

Let Q be: **equal terms occur only at positions that are congruent mod 3.** Equivalently, the colours can be labelled by residues mod 3 so that the label goes up by 1 at every step.

Q is honest. (i) Differences of positions do not change in a block. (ii) If S, T have disjoint alphabets, two equal terms of ST lie both in S or both in T. (iii) 123123123... has Q. Also Q is invariant under reversal and under renaming colours, and here m(Q) = 3. Q does not have the extra property (ii)' under which the authors prove the conjecture: S = abcd and T = ea have Q, the last term of S is not in T, the first term of T is not in S, but abcdea has a at positions 1 and 6.

## The graphs

Theta(N, L) consists of two hubs s, t and N internally disjoint s–t paths ("ears") of length L. For N ≥ 2, L ≥ 3 it is 2-connected (delete one vertex: every other vertex still reaches a remaining hub along its ear, and the hubs, if both remain, are joined by another ear).

**Theorem.** If L ≥ t + 2, 3 ∤ L and N > t^L, then Q-c(Theta(N, L)) > t. Hence Q-c is unbounded on 2-connected graphs.

*Proof.* Suppose at most t colours are used and any two vertices are joined by a path with property Q. Since N > t^L, two ears E, E' have the same colour word a_1 a_2 ... a_L, read from s to t. Since L − 1 > t, there are i < j ≤ L − 1 with a_i = a_j.

For 1 ≤ p ≤ L − 1 let x_p, x'_p be the vertices of E, E' at distance p from s along the ear. Take a path from x_p to x'_p whose word has Q. It leaves E through a hub.

*Case 1: through s.* The word begins a_p a_{p−1} ... a_1. If the path enters E' from s, the next term is a_1 again, so two consecutive terms are equal, contradicting Q. It cannot re-enter E: if p > 1 the vertex x_1 is used, and if p = 1 it is the start. So it enters a third ear and follows it to t, giving a block M of length L. From t it must enter E', as entering a further ear would lead back to s, and re-entering E would lead back to x_p. (If it reaches t, E is still blocked at x_p.) So the word is

  a_p a_{p−1} ... a_1 · M · a_L a_{L−1} ... a_{p+1}.  (1)

The term a_m stands at position p + 1 − m if m ≤ p, and at position p + L + (L + 1 − m) = p + 1 − m + 2L if m > p.

*Case 2: through t.* By symmetry the word is a_{p+1} ... a_L · M · a_1 ... a_p; the term a_m stands at position m − p if m > p, and at position m − p + 2L if m ≤ p.

Take p = j. Both a_i and a_j lie on the same side, so in either case Q gives i ≡ j (mod 3).

Take p = i. Then i ≤ p < j, so the terms lie on different sides, and in either case Q gives j − i ≡ ±2L (mod 3). With i ≡ j this gives 3 | 2L, so 3 | L, a contradiction. ∎

For example, given t, L = 3t + 4 and N = t^L + 2 work; these are the values in the Lean file.

## Lean

`Statement` quantifies over all P on finite lists of natural numbers (colours) satisfying the three conditions, asks for one t, and then for every finite simple graph with at least three vertices that is connected and stays connected after deleting any one vertex, for an edge colouring with at most t colours on the edges such that any two distinct vertices are joined by a path whose colour word, read from one of its ends, has P. Allowing either reading direction, and requiring at least three vertices, only makes the statement weaker, so the disproof covers the other readings too.

## Computer check

`check.py` goes through all colourings of small graphs Theta(N, L) with t colours, up to permuting ears, and tests Q-connectedness over all simple paths. Output (`check.out`):

```
@@OUT@@
```

These cases are a sanity check of the definitions only; the proof does not depend on them.

## What this does not settle

- The authors also wonder about 3-connected graphs. The graphs here have a 2-vertex cut, and nothing is proved here about 3-connected graphs. (For 4-connected graphs their Theorem 12 gives Q-c ≤ 6.)
- Conjecture 14 of the paper is not addressed.
- Prior art: the lookup script and several web searches found no earlier settlement. Zenodo, the Palomar registry and citation lists could not be opened, and one GitHub search was refused by a rate limit.

The idea of using equally coloured ears and period 3 came from the scouting note for this problem; the property used here is simpler than the one proposed there.
