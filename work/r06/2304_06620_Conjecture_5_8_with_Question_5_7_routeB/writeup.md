# arXiv:2304.06620, Conjecture 5.8 (with Question 5.7), route B: the odd case is equivalent to Conjecture 5.10 (ii)

**Source.** A. Karandikar and A. Dutta, *Improved lower bounds for Queen's Domination via an
exactly-solvable relaxation*, arXiv:2304.06620 (Electron. J. Combin. 31(4), 2024, P4.38).
Section 5 contains Question 5.7, Conjecture 5.8, Question 5.9 and Conjecture 5.10. I read the
arXiv v1 text.

**Verdict: partial.** The conjecture is not settled. What is proved:

1. Every solution (C, R) of Question 5.7 has both C and R solutions of Question 5.9.
2. **The odd-p part of Conjecture 5.8 is equivalent, for each fixed e, to Conjecture 5.10 (ii)**
   for odd-size solutions S ⊆ Z/e that contain 0. Conjecture 5.10 (i) says every odd-size
   solution contains 0. That part is already proved (work/p19, branch cloud/p19, checked in
   Lean there). So the odd part of 5.8 is exactly Conjecture 5.10.
3. Even p: if C or R is symmetric (C = -C or R = -R in Z/e), then C = R, so (a) holds. The open
   even case is the one where both sets are asymmetric.

The group-level parts of 1 to 3 are checked in Lean (draft.lean compiles; only `solution`
has a sorry). The translation between the paper's integers and Z/e is done on paper only.

## Exact statement
Let e ≥ p ≥ 2 and let 0 = C_0 < ... < C_p = e and 0 = R_0 < ... < R_p = e be integers.
Write C' = {C_i} and R' = {R_j}. Suppose that for all 0 ≤ i, j ≤ p one of these holds:
(i) C_i + R_j mod e ∈ C' ∩ R';
(ii) C_i - R_j mod e ∈ C' and R_j - C_i mod e ∈ R'.

Conjecture 5.8: if p is odd, then (a) C_i = R_i for all i and (b) C_i + R_{p-i} = e for all i.
If p is even, then (a) or (b) holds.

**Group form (the brief is correct).** Reduce mod e, and write C, R ⊆ G = Z/e for the images.
Both have exactly p elements, because C_0 = 0 and C_p = e collide and the others are distinct
residues. Both contain 0. The hypothesis becomes

(H) for all c ∈ C and r ∈ R: (c+r ∈ C and c+r ∈ R) or (c-r ∈ C and r-c ∈ R).

Conclusion (a) is C = R. Conclusion (b) is R = -C, because x ↦ e - x reverses the order of
[0, e]. Rows i = 0 and i = p give the same conditions.

Question 5.9 / Conjecture 5.10: S ⊆ Z/e such that for all x, y ∈ S, x+y ∈ S or x-y ∈ S. Since
(x, y) and (y, x) both count, this is the same as: x+y ∈ S, or both x-y ∈ S and y-x ∈ S.
Conjecture 5.10: if |S| is odd, then (i) 0 ∈ S and (ii) S = -S.

## Proofs (any abelian group G; C, R finite, 0 ∈ C ∩ R, (H) holds)

**Lemma 0 (symmetries).** (H) for (C, R) is equivalent to (H) for (R, C), and also to (H) for
(C, -R).
*Proof.* For (R, C) at the pair (r, c), the condition reads (r+c ∈ R ∩ C) or (r-c ∈ R and
c-r ∈ C). This is (H) at (c, r). For (C, -R) at the pair (c, -r), it reads (c-r ∈ C and
c-r ∈ -R) or (c+r ∈ C and -r-c ∈ -R). That is (c-r ∈ C and r-c ∈ R) or (c+r ∈ C ∩ R),
which is (H) at (c, r) again. ∎

**Lemma 1.** C ⊆ R ∪ (-R), and R ⊆ C ∪ (-C).
*Proof.* Put r = 0 in (H): c ∈ R or -c ∈ R. The second inclusion follows by Lemma 0. ∎

**Lemma 2.** C is a solution of Question 5.9, and so is R.
*Proof.* Let x, y ∈ C. By Lemma 1, y ∈ R or -y ∈ R.
- If y ∈ R, then (H) at (x, y) gives x+y ∈ C or x-y ∈ C.
- If -y ∈ R, then (H) at (x, -y) gives x-y ∈ C or x+y ∈ C.

For R, use Lemma 0. ∎
(Lean: `singleCond_left`.)

**Lemma 3.** If |C| = |R| and C = -C, then R = C. If |C| = |R| and R = -R, then C = R.
*Proof.* By Lemma 1, R ⊆ C ∪ (-C) = C. Equal finite cardinalities then give R = C. The second
claim follows by Lemma 0. ∎
(Lean: `eq_of_symm`, `even_case_of_symm`.)

**Theorem A (5.10 (ii) ⇒ odd part of 5.8, for each e).** Fix e. Suppose every odd-size
solution S ⊆ Z/e of Question 5.9 with 0 ∈ S satisfies S = -S. Then every instance of
Question 5.7 with this e and odd p satisfies (a) and (b).
*Proof.* In group form |C| = |R| = p is odd and 0 ∈ C ∩ R. By Lemma 2 and the hypothesis,
C = -C. By Lemma 3, R = C. So (a) holds, and R = C = -C gives (b). Back in integers:
- C' = R' as subsets of [0, e). Both integer sequences also contain e, so they have the same
  range, and strictly increasing sequences with the same range are equal.
- C' = -C' means that C ∩ (0, e) is invariant under x ↦ e - x, and {0, e} is invariant too.
  So i ↦ e - C_{p-i} is strictly increasing with the same range as C. Hence
  e - C_{p-i} = C_i, and with R = C this is (b). ∎
(Lean: `odd_reduction`, in group form.)

**Theorem B (odd part of 5.8 ⇒ 5.10 (ii), for each e).** Let S ⊆ Z/e be a Question 5.9
solution with 0 ∈ S and |S| = p odd.
- If p = 1, then S = {0} is symmetric.
- If p ≥ 3, let 0 = C_0 < ... < C_{p-1} < e list S and put C_p = e. Take R = C. Then e ≥ p ≥ 2,
  and (H) holds for (S, S): if x+y ∉ S, then Question 5.9 applied to (x, y) and to (y, x) gives
  x-y ∈ S and y-x ∈ S. Conclusion (b) with R = C gives C_i + C_{p-i} = e, that is S = -S. ∎

**Corollary.** Together with part (i) of 5.10 (proved in work/p19 and checked in Lean there):
for each e, the odd-p part of Conjecture 5.8 holds if and only if Conjecture 5.10 holds.
The p19 notes report a SAT verification of 5.10 for e ≤ 64. Their reduction is to a "Main
Lemma", and is unreviewed. Through Theorem A this would give the odd part of 5.8 for e ≤ 64,
consistent with the direct SAT check e ≤ 60 of the brief. I did not re-run those SAT checks.

**Theorem C (even p, partial).** If C = -C or R = -R, then C = R, so (a) holds. This is Lemma 3.

**What is open.**
- The odd part, which is exactly Conjecture 5.10 (ii).
- The even case with both C ≠ -C and R ≠ -R. Here one must show C = ±R.

## Computations (scripts in this folder)
- `enumpairs.py G`: exhaustive enumeration of all pairs (C, R) with 0 ∈ C ∩ R satisfying (H),
  of all sizes, in Z/e for e ≤ 12 and in Z2×Z4 and Z3×Z3. No equal-size counterexample.
- `mixed.py e`: tests the stronger claim H1, "C = R, or C = -R, or C = -C, or R = -R", for all
  solutions of all sizes. It holds for every e ≤ 18. By Lemma 3, H1 for equal sizes is exactly
  the even part of 5.8.
- `derived.py e` (e = 7..13): in every solution, C, C∩R, C∪R, C∩(-R) and C∪(-C) are all
  Question 5.9 solutions. Lemma 2 proves this for C. For the others, a SAT check in a box in Z²
  with generic points is UNSAT (`box2.py`), so a local proof exists, but I did not write it out.
- Locality tests (`box.py`, `box2.py`): the statements actually needed (H1, and |S \ -S| ≤ 1 for
  aperiodic S) are satisfiable in boxes of Z² and Z. So they cannot be proved from finitely many
  instances of (H) at "generic" points. A proof must use the finiteness of the group
  (wrap-around), as the p19 notes also found for the single-set Main Lemma.

## Relation to the other routes
- Route A (work/r06/..._routeA, unreviewed by its authors) proves the full conjecture for prime e
  by the Combinatorial Nullstellensatz. I checked its Lemma 1 and the odd-n step line by line;
  they are correct. Combined with Theorem B above, its result gives Conjecture 5.10 for prime e.
  (Route A's Lemma 1 also gives this directly, with S ∪ -S ⊆ D(S).)
- Route A's Theorem 3 reduces the odd case to an inequality (★). Theorem A here reduces it to
  Conjecture 5.10 itself, as an exact equivalence.

## Prior art
- `cloud/prior.py --arxiv 2304.06620`: no tracker hit and no GitHub issue or repository naming
  the paper. Zenodo, the Palomar registry and Semantic Scholar are blocked here and were not
  searched.
- Web search found the published EJC version and no resolution. The closest related work is
  Dubickas–Smyth, arXiv:2602.00631 (I read its text). It classifies "one-subsets", where exactly
  one of g+h, g-h lies in S. That is a stricter hypothesis, and it does not settle this problem.
  Y. Kong, arXiv:2609.01513, cites the paper only for queen domination; I checked its text by grep.

## Lean
`draft.lean` (it compiles; `solution` is the only sorry):
- `Statement`: a faithful version of Conjecture 5.8 in the paper's integer form, with
  `Fin (p+1) → ℕ`, `StrictMono`, residues via `%` on ℕ and ℤ, and `Fin.rev` for p - i.
- Fully proved, in any abelian group: `pairCond_swap`, `mem_or_neg_mem`, `singleCond_left`
  (Lemma 2), `eq_of_symm` (Lemma 3), `odd_reduction` (Theorem A in group form) and
  `even_case_of_symm` (Theorem C).
- Not formalised: the integer ↔ Z/e translation, and Theorem B.

## References
- A. Karandikar, A. Dutta, arXiv:2304.06620.
- A. Dubickas, C. Smyth, arXiv:2602.00631.
- Swarm notes work/p19 (Conjecture 5.10 part (i), Lean; Main Lemma SAT checks), unreviewed.
