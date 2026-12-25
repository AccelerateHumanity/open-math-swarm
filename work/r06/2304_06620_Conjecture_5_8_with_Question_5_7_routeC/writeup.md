# arXiv:2304.06620, Conjecture 5.8 (with Question 5.7), route C: the whole conjecture (both parities) follows from a single-set Main Lemma; exhaustive check up to e = 65

**Source.** A. Karandikar, A. Dutta, *Improved lower bounds for Queen's Domination via an
exactly-solvable relaxation*, arXiv:2304.06620 (Electron. J. Combin. 31(4), 2024, P4.38),
Section 5: Question 5.7 and Conjecture 5.8, and Question 5.9 and Conjecture 5.10. I read the arXiv v1 text.

**Verdict: partial.** The conjecture is not settled. New here:

1. **Theorem 1 (Lean-checked, group form).** If the *Main Lemma* below holds in Z/e, then
   Conjecture 5.8 holds for this e, **for odd and for even p**. Earlier reductions covered only the
   odd case: route A's (★), route B's equivalence with Conjecture 5.10, and the Main Lemma of the
   p19 notes. The even case was open except for prime e (route A) and the case where one set is
   symmetric (route B).
2. **Exhaustive verification** of Conjecture 5.8 for every e ≤ 65 and every p, by a new
   reduction to a short list. Lemma 2 below shows that C and R must both be solutions of
   Question 5.9 ("closed sets"). There are few closed sets containing 0: 3178 for e = 60. They
   can all be listed, and the hypothesis can then be checked on every pair. This check is
   independent of the earlier SAT runs, which reached e ≤ 60. It also checks the Main Lemma
   for the same e.

## Exact statement (the brief is accurate)
Let e ≥ p ≥ 2 and let 0 = C_0 < … < C_p = e and 0 = R_0 < … < R_p = e be integers.
Write C' = {C_i} and R' = {R_j}. Suppose that for every (i, j), either
(i) C_i + R_j mod e ∈ C' ∩ R', or (ii) C_i − R_j mod e ∈ C' and R_j − C_i mod e ∈ R'.
Conjecture: for odd p, (a) C_i = R_i for all i and (b) C_i + R_{p−i} = e for all i. For even p,
(a) or (b) holds.

**Group form** (route B gives the translation in detail; I re-checked it). Let C, R ⊆ G = Z/e be the
residues. Both have exactly p elements and both contain 0. The hypothesis is

(H) for all c ∈ C and r ∈ R: (c+r ∈ C and c+r ∈ R) or (c−r ∈ C and r−c ∈ R).

Conclusion (a) is C = R, and (b) is R = −C.

## Definitions
A finite S ⊆ G is *closed* if x+y ∈ S or x−y ∈ S for all x, y ∈ S (Question 5.9).
P(S) = {g : S+g ⊆ S} is its stabiliser. For finite S this means S+g = S, and P(S) is a subgroup.
A(S) = S \ (−S) is its asymmetric part.

**Main Lemma (ML), coset form.** If S ⊆ Z/e is closed and 0 ∈ S, then A(S) is empty or a single
coset of P(S).

The trivial-stabiliser form is: P(S) = {0} implies |A(S)| ≤ 1. This is the Main Lemma of the p19
notes (work/p19, branch cloud/p19). It implies the coset form in Z/e, applied in the quotients
Z/e / P(S) (p19, Lemma B): S is a union of P(S)-cosets, its image S̄ is closed with trivial
stabiliser, and A(S) is the full preimage of A(S̄). ML is **not proved** in general. For prime
e it follows from route A's Lemma 1 (Combinatorial Nullstellensatz): U = S ∪ −S ⊆ D(S) gives
|S ∪ −S| ≤ |S| + 1.

## Lemmas (any finite abelian group; proofs checked in Lean, file `cond.lean`)
Let (H) hold, with 0 ∈ C ∩ R.

- **L1.** c ∈ C implies c ∈ R or −c ∈ R; and symmetrically. (Take r = 0 or c = 0.) Hence
  U := C ∪ −C = R ∪ −R.
- **L2.** C, R, C ∩ R and C ∩ (−R) are closed and contain 0.
  - For C: given x, y ∈ C, apply (H) to (x, y) if y ∈ R, and to (x, −y) if −y ∈ R.
  - For C ∩ R: if x+y ∉ C ∩ R, then (H) at (x, y) and at (y, x) gives x−y ∈ C and x−y ∈ R.
  - For C ∩ (−R): the pair (C, −R) satisfies (H) again; at (c, −r) the two alternatives swap.
- **L3 (stabiliser).** If g ∈ P(S), then −g ∈ P(S), because translation by g is an injective
  map S → S and hence a bijection. Also P(S) ⊆ S when 0 ∈ S.
- **L4 (parity).** Let S be closed with 0 ∈ S, and let A(S) = a + P(S). Then |S| is even.
  *Proof.*
  - If S contains some t ≠ 0 with 2t = 0, then x ↦ x+t maps S to S, because x−t = x+t.
    It is a fixed-point-free involution, so |S| is even.
  - Otherwise use φ(x) = −x when −x ∈ S, and φ(x) = 2a − x when −x ∉ S. This φ is an
    involution of S.
    - When x ∈ A(S), 2a − x − a = −(x − a) ∈ P(S) by L3, so 2a − x ∈ A(S).
    - Its fixed points are 0 and a. Any other fixed point would be x ≠ 0 with 2x = 0 and
      x ∈ S, or x ≠ a with 2(x−a) = 0 and x − a ∈ P(S) ⊆ S. Both are excluded.
    - a ≠ 0, because 0 ∉ A(S).

    So |S| − 2 is even. ∎

## Theorem 1. ML in Z/e ⇒ Conjecture 5.8 for this e (all p)
Let C, R satisfy (H), with |C| = |R| = n and 0 ∈ C ∩ R. By L2, ML applies to C, R, C∩R and C∩(−R).

*Odd n.* If A(C) ≠ ∅, ML makes it a coset of P(C), and L4 makes n even. So A(C) = ∅, that is,
C = −C. Then R ⊆ C ∪ −C = C by L1, and |R| = |C| gives R = C = −C. These are (a) and (b).

*Even n.* If A(C) = ∅, then R = C as above. If A(R) = ∅, then C ⊆ R ∪ −R = R and C = R. Now let
A(C) = a + P(C) and A(R) = b + P(R).

- U = C ⊔ −A(C), so |U| = n + |A(C)| = n + |A(R)|. Hence |P(C)| = |P(R)|. In a cyclic group
  this gives P(C) = P(R) =: P.
- For every x, x ∈ C ⇔ x ∈ U and −x ∉ A(C), and likewise for R.
  - If a − b ∈ P, then A(C) = A(R) and R = C.
  - If a + b ∈ P, then A(R) = −A(C), and R = −C.
- Otherwise, A(C) is disjoint from A(R) and from −A(R). A propositional check, using
  U = C ∪ −C = R ∪ −R, then gives
  - A(C ∩ R) = A(C) ⊔ A(R), and
  - A(C ∩ −R) = A(C) ⊔ −A(R).

  Both have 2|P| elements and are nonempty (a lies in both).
- By ML, |P(C∩R)| = |P(C∩−R)| = 2|P|. By cyclicity they are one subgroup Q.
- Q stabilises (C∩R) ∪ (C∩−R), and this union is C by L1. So Q ⊆ P(C) = P. But |Q| = 2|P| > |P|,
  a contradiction. ∎

Cyclicity is used only in the form "two stabilisers of the same size are equal". In Lean this
is `stab_eq_of_card`, proved from Mathlib's `IsAddCyclic.addSubgroup_eq_iff_card_eq`.

**Corollaries.**
- (Prime e) ML holds in Z/q by route A's Lemma 1. This gives a second proof of the even case
  for prime e, without route A's second polynomial computation.
- Together with route B's converse (Conjecture 5.8 for odd p at e implies Conjecture 5.10 at e)
  and p19's reduction, the following hold for each e:
  - ML (in Z/e and in its quotients) ⇒ Conjectures 5.8 and 5.10 at e.
  - Conjecture 5.8 ⇒ Conjecture 5.10.

## Computation
- `ml2.cpp` (C++, run as `ml2 lo hi`; `ml3.cpp` is the same with pairs bucketed by size and C ∪ −C, a speed-up only) does the following for each e:
  1. It lists **all** closed S ⊆ Z/e with 0 ∈ S, by backtracking over 0, 1, −1, 2, −2, ….
     The pruning is sound: a branch is cut only when x, y ∈ S both have x+y and x−y already
     excluded.
  2. It checks ML in the trivial-stabiliser form.
  3. It checks Conjecture 5.8 directly on every pair (C, R) of closed sets of equal size p ≥ 2
     with (H). This search is complete, because L2 shows that every solution consists of two
     closed sets.
- **Result: no violation of ML and no violation of Conjecture 5.8 for 2 ≤ e ≤ 65.**
  See `ml2_out.txt` and `ml2_big.txt`. For example, e = 60 has 3178 closed sets and 5157
  solution pairs (C, R).
- Cross-check: `brute.py` enumerates all subsets for e ≤ 14. It gives the same counts of
  closed sets, and it checks Conjecture 5.8 over **all** pairs of subsets (no use of L2). There are no violations.
- `ml.cpp`: an earlier version of the ML check. `classes.py` lists closed sets with trivial
  stabiliser up to multiplication by units. For prime e these are, up to units, the
  intervals {−k..k} and {−k+1..k} and the "hexagons" {0, ±x, ±y, ±(x+y)}. For composite e
  there are many more. This suggests a classification of closed sets, which would prove ML,
  but I did not find a proof.

## What remains open
The Main Lemma for composite e, in its trivial-stabiliser form. By Theorem 1 it would settle
Conjecture 5.8 completely. Locality tests in route B and p19 show that a proof must use the
wrap-around of Z/e.

## Lean
- `cond.lean` compiles with **no sorry**. It contains:
  - L1–L4 (`mem_or_neg_mem`, `singleCond_left`, `singleCond_inter`, `pairCond_neg`,
    `stab_sub`, `stab_neg`, `even_of_coset`);
  - Theorem 1 for any finite abelian group with the uniqueness hypothesis (`conj58_of_ML`);
  - the cyclic case (`stab_eq_of_card`);
  - the corollary `conj58_ZMod_of_ML`: for `C R : Finset (ZMod e)`, CosetML (ZMod e), PairCond,
    0 ∈ C, R and |C| = |R| give (odd ⇒ R = C ∧ −C = C) and (R = C ∨ R = −C).
- `draft.lean` = `cond.lean` plus the faithful integer `Statement` (taken from route B and re-read
  against the paper), with `solution` left as `sorry`. Missing: the Main Lemma, and the integer
  ↔ ZMod translation, which route B gives on paper.

## Prior art
- `cloud/prior.py --arxiv 2304.06620`: no tracker hit and no GitHub issue or repository naming the paper.
  Some GitHub queries were rate-limited. Zenodo, the Palomar registry and Semantic Scholar
  are blocked and were not searched.
- Web searches found the EJC version and no resolution.
- Dubickas–Smyth, arXiv:2602.00631 (text read), classifies sets in which *exactly one* of
  g+h and g−h lies in S. That is a stricter condition, so it does not settle this problem.

## References
- A. Karandikar, A. Dutta, arXiv:2304.06620.
- A. Dubickas, C. Smyth, arXiv:2602.00631.
- N. Alon, Combinatorial Nullstellensatz, Combin. Probab. Comput. 8 (1999) (used by route A).
- Swarm notes (unreviewed): work/p19 (Conjecture 5.10, Main Lemma); work/r06 route A (prime e);
  work/r06 route B (odd case ⇔ Conjecture 5.10).
