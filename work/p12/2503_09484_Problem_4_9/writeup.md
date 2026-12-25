# Problem 4.9 of arXiv:2503.09484 has a negative answer

**Source.** Ethan Y. H. Li, *A quantitative way to e-positivity of trees*, arXiv:2503.09484v2 (10 Feb 2026), Problem 4.9:
"Is it true that [e_(3,2^((n-3)/2))] X_T < 0 for any CPET tree with Δ = 4 and having an odd number n of vertices?"

**Definitions (as in the paper).** X_T is Stanley's chromatic symmetric function; [e_λ] is the coefficient in the elementary
basis. A connected partition of type λ is a partition of the vertex set into blocks inducing connected subgraphs, with block
sizes the parts of λ. CPET (the paper's term, there for trees with Δ = 4): having a connected partition of every type.

**Verdict.** No. There is a tree T on 23 vertices that is CPET, has Δ(T) = 4, and satisfies [e_(3,2^10)] X_T = +5.

**Lean.** `solution.lean` proves `¬ Statement`; the checker accepted it (id `own_arXiv_2503_09484_Problem_4_9_83e0fb0b`, axioms
propext, Classical.choice, Quot.sound). X_T is defined there as a power series in x_1, x_2, ... counting proper colourings; the file
also proves that X_G has an e-expansion for every finite graph G (`exists_expansion`), and that in every e-expansion of X_T the
coefficient is 5 (`coeff_eq_five`).

## The tree

Path p1 - p2 - ... - p20, one extra leaf a at p11, two extra leaves b, c at p12. So n = 23, deg p12 = 4, deg p11 = 3, all other
degrees are at most 2.

## The coefficient: a closed formula

**Proposition.** Let T be any tree with n = 2k+3 vertices, k ≥ 0. Let A, B be its bipartition classes, |A| even and |B| odd. Call v
*good* if every component of T - v has an even number of vertices. With f(S) = |S| - Σ_{v in S good} 2^(deg v),

  [e_(3,2^k)] X_T = (-1)^k ( f(B) - f(A) ).

*Proof.* Put x_1 = ε, x_2 = 1, x_3 = -1-ε and all other variables 0, over the dual numbers (ε² = 0). Then e_1 = 0,
e_2 = -1-ε, e_3 = -ε, and e_j = 0 for j ≥ 4. In X_T = Σ c_λ e_λ only partitions of n into parts 2 and 3 survive. As n is odd the
number of 3s is odd, and three or more give e_3³ = 0. So X_T evaluates to c (-1-ε)^k (-ε) = -(-1)^k c ε, where c is the wanted
coefficient.

On the other side, X_T evaluates to the sum over proper colourings with weights ε, 1, -1-ε, and colourings using ε twice vanish.
- No vertex coloured ε: the two 2-colourings give (-1-ε)^|A| + (-1-ε)^|B| = (1 + |A|ε) - (1 + |B|ε) = (|A| - |B|) ε.
- Exactly v coloured ε: the other two weights may be taken as 1 and -1. A component C of T - v contributes
  (-1)^|C∩A| + (-1)^|C∩B|, which is 0 if |C| is odd and 2(-1)^|C∩A| if |C| is even. So v contributes 0 unless it is good, and then
  ε 2^(deg v) (-1)^|A∖{v}|, which is +2^(deg v) ε for v in B and -2^(deg v) ε for v in A.

Hence -(-1)^k c = |A| - |B| + Σ_{B good} 2^(deg v) - Σ_{A good} 2^(deg v) = f(A) - f(B). ∎

**For our tree** (k = 10):
- B = {p2, p4, ..., p20, a}, |B| = 11. Good vertices: p14, p16, p18 (degree 2), p20 and a (degree 1).
  f(B) = 11 - (3·4 + 2·2) = -5.
- A = {p1, p3, ..., p19, b, c}, |A| = 12. Good vertices: p3, p5, p7, p9 (degree 2), p1, b, c (degree 1).
  f(A) = 12 - (4·4 + 3·2) = -10.

(p11 and p12 are adjacent to leaves, so not good. For the other path vertices one checks the parity of the two sides.) So the
coefficient is (-5) - (-10) = **5 > 0**.

## T is CPET

List the vertices in the order p1, ..., p11, a, p12, b, c, p13, ..., p20 (positions 0, ..., 22). In this order every vertex except p1
has exactly one earlier neighbour. A block of m consecutive positions starting at s induces a connected subgraph if m = 1 or s is not
one of 11, 13, 14 (the positions of a, b, c): for every later vertex of the block, its earlier neighbour is then in the block too.

So it suffices to arrange the parts of each partition of 23 in an order such that no part larger than 1 starts at 11, 13 or 14. A
finite search does this for all 1255 partitions. In Lean the enumeration of partitions and the search are proved sound and the check
is run by the kernel (`check`, `find_sound`, `allP_sound`).

## Independent checks

- `brute.cpp` goes through all 2^22 edge subsets of T. It finds connected partitions of all 1255 types, and Theorem 4.1 of the paper
  gives the coefficient 5 from the resulting counts.
- `full_expansion.py` computes the full e-expansion of X_T through power sums: again 5.
- `formula.py` compares the closed formula with Theorem 4.1 for all trees with 3, 5, 7, 9, 11 vertices (297 trees).

## Remarks

- **The main conjecture is not contradicted.** X_T is not e-positive: 15 coefficients are negative, for instance
  [e_(4,4,4,3,2,2,2,2)] X_T = -2415 (`full_expansion.py`). What fails is the route through this one coefficient suggested after
  Problem 4.9.
- **Size.** The paper reports that all four non-spider CPET trees with Δ = 4 and n ≤ 21 have a negative coefficient. For spiders with
  legs a, b, c, 1 and odd n ≤ 21, a search made here finds CPET only for S(6,4,1,1), S(8,6,1,1), S(12,4,1,1), with values -13, -21, -25
  (a leg of length 1 is forced by Tom's theorem, quoted as Theorem 4.5). Relying on the paper's search, 23 is the smallest possible n.
- An earlier exhaustive enumeration in this project (n = 20, ..., 27) reported further positive values on 25 vertices. It was not
  repeated here and nothing above depends on it.

## What remains uncertain

The mathematics is checked by Lean. Novelty is less certain. Web searches (extracts only) and the public trackers showed no earlier
answer. GitHub issue search was partly rate-limited: the search by paper number never completed. Zenodo, the Palomar registry and
Semantic Scholar could not be reached and were not searched.

## References

- E. Y. H. Li, A quantitative way to e-positivity of trees, arXiv:2503.09484v2 (read).
- F. Tom, arXiv:2409.12934 (search extracts, and as cited by Li).
- S. Dahlberg, A. She, S. van Willigenburg, Schur and e-positivity of trees and cut vertices, Electron. J. Combin. 27 (2020), P1.2
  (as cited by Li).
