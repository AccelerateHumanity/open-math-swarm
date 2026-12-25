# CRIM: Conway pair (0,1) characterizes the even-by-even hooks

**Source.** I. Bašić, E. Gottlieb, M. Krnc, *CRIM: A Natural Game on Integer Partitions*, arXiv:2606.16828v1, Conjecture 6 (conj:hookswap).
**Verdict.** Proved. The Lean 4 proof (`solution.lean`) was accepted by the project's checker (id `own_arXiv_2606_16828_Conjecture_6_conj_hoo_dc294119`; axioms propext, Classical.choice, Quot.sound).

## Statement

Positions are partitions. A move deletes one part, or picks a column 1 <= j <= λ_1 and lowers every part >= j by one (zeros are dropped). G is the Sprague-Grundy value. G⁻ is defined by the same mex recursion, except that the empty partition has G⁻ = 1. The hook Γ_{r,c} is [c,1^{r-1}], and it is even-by-even if r and c are both even.

> **Theorem.** For every nonempty partition λ: (G(λ), G⁻(λ)) = (0,1) iff λ is an even-by-even hook.

The paper says "a partition λ". By its own definition the empty partition has pair (0,1) and is not an even-by-even hook, so the conjecture can only be meant for nonempty λ. This is the one point of reading.

The proof gives more (Theorem T): **if λ_1 + ℓ(λ) is even and λ is nonempty, then G⁻(λ) = 1 iff λ is an even-by-even hook.**

## Notation

If λ has distinct parts v_1 > ... > v_k > 0 with multiplicities a_i, put b_i = v_i − v_{i+1} (v_{k+1} = 0). Then λ corresponds to the list p = (a_1,b_1)...(a_k,b_k) of pairs of positive integers. Let |p| = Σ(a_i+b_i) = λ_1 + ℓ(λ); "even/odd list" refers to |p|. The moves are:

* lower an entry >= 2 by one;
* delete a first pair (1,b), or a last pair (a,1);
* replace (a,b)(1,b') by (a,b+b'), or (a,1)(a',b) by (a+a',b).

Conjugation reverses the list and swaps the entries of each pair; it preserves the game.

A pair is **A** if it is (1,odd), and **B** if it is (odd,1). L is the length of the longest prefix of A pairs, R that of the longest suffix of B pairs, and D = min(k, L+R). The list is *covered* if L+R >= k. Otherwise p = P K S with |P| = L, |S| = R, and the *core* K is nonempty, does not begin with an A pair and does not end with a B pair. Conversely, any such decomposition has |P| = L and |S| = R. A and B pairs have even total, so a covered list is even.

**(M)** A move between lists of equal parity removes a first A pair or a last B pair. All other moves change |p| by one, except the deletion of an end pair of odd total. Removing such an end pair lowers D by one and does not change coveredness.

## Step 1: outcomes (known; reproved)

* G(p) = 0 iff p is even and D is even.
* G⁻(p) = 0 iff p is even and either p is uncovered with D even, or p is covered with k odd.

The first statement is due to Z. Zeng and to Denyven. The second is in umaia1234/agentic-conjectures (PR 76) and in Destopirow/crim-hook-conjectures. The proof below follows the same known case analysis.

By (M), a move between even lists changes the parity of D and keeps coveredness. If D > 0 there is such a move. So everything follows by induction once **every odd list has a move to each of the two classes**. An odd list is uncovered; write it as P K S.

1. *p = Q (a,1) S with a even and S all B.* Deleting the entry 1 gives Q S_1, where S_1 is all B of length |S|. Lowering a gives Q (a−1,1) S. Both results are even. The second has D larger by one and the same coveredness, so for each class one of the two moves works. The mirror case is the conjugate.
2. *Otherwise, D even.* Take a pair (a,b) of odd total in K. If a,b >= 2, lower the odd entry; both entries stay >= 2, so the core stays a core and D is unchanged. If b = 1, then a is even and the pair is not last in K (that is case 1); merge it with the next pair (c,d) into (a+c,d). This is not A, and it is B only if (c,d) is, so again D is unchanged. The case a = 1 is conjugate.
3. *Otherwise, D odd.* By conjugation P is nonempty; let (1,b) be its last pair. If b >= 3, lower b: the new core is (1,b−1)K. If b = 1, merge (1,1) with the first pair (a,d) of K into (a+1,d). If K has at least two pairs, the result is still a core. If K = (a,d), its total is odd and case 1 is excluded, so a,d >= 2 and (a+1,d) is a core. In every case D drops by one and is now even, and the list is uncovered.

In particular G⁻(q) ≠ 0 for q odd, and q has an option of value 0. Hence:

**(O)** for q odd, G⁻(q) = 1 iff no option of q has G⁻ = 1.

## Step 2: the induction

Call an uncovered list **generic** if its core is not a single pair with an entry equal to 1. We prove the following four statements simultaneously by induction on |p|. "V" means G⁻ = 1.

* **(T)** An even list is V iff it is empty or a *hook list* (1,odd)(odd,1). These are exactly the even-by-even hooks.
* **(G)** An odd generic list is V iff L+R is even.
* **(F1)** (1,e)(1,1)S, with e even and S all B, is V iff |S| is even and |S| >= 2.
* **(F2)** (2,1)S, with S all B, is V iff |S| is even and |S| >= 2.

**Predecessors of hook lists.** If p has a move to a hook list, then p is one of
(2,o)(o',1), (1,e)(o,1), (1,o)(e,1), (1,o)(o',2), (1,x)(1,y)(o,1), (1,o)(x,1)(y,1),
with o, o' odd and e even. So p has at most three pairs, it begins with an A pair or ends with a B pair, and if it has three pairs then the first has first entry 1 and every pair has an entry 1.

**(G).** If L+R is odd, remove an outer pair. The result is generic and odd with L+R even, hence V, so p is not V by (O). If L+R is even, suppose p has a V option q.
* If q is odd, then by (M) an outer pair was removed, so q is generic with L+R odd and is not V.
* If q is even, then q is empty or a hook list by (T). If q is empty, p is a single pair with an entry 1, which is not generic. If q is a hook list, p has at least one outer pair, hence at least two, plus a nonempty core. So p has three pairs, and the core is one pair with an entry 1, which is not generic.

**(F1).** Let n = |S|. For n = 0, lowering e gives a hook list. For n = 1, deleting (1,e) gives the hook list (1,1)(o,1). For odd n >= 3, dropping the last pair gives a V list. In all these cases p is not V. For even n >= 2, an even option has at least n+1 >= 3 pairs, so it is neither empty nor a hook list. An odd option comes from removing the last pair (the first is not A), and it is not V by induction. So p is V by (O).

**(F2).** For n = 0, deleting the pair gives the empty list. For n = 1, lowering 2 to 1 gives the hook list (1,1)(o,1). For odd n >= 3, drop the last pair. For even n >= 2, an even V option would be a hook list; then p has three pairs and first entry 1, but its first entry is 2. Odd options are not V as before.

**(T), hooks are V.** Let p = (1,b)(a,1) with a,b odd. Its option (a,1) has G⁻ = 0 by Step 1. No option is V:
* The even options (a,1) and (1,b) are neither empty nor hook lists.
* (1,b−1)(a,1) and (1,b)(a−1,1) each have a smaller hook list as an option, so they are not V by (O).
* (1,b+1) (if a = 1) and (a+1,1) (if b = 1) have the empty list as an option, so they are not V.

**(T), nothing else is V.** Let p be even, nonempty, not a hook list, with G⁻(p) ≠ 0. It suffices to find an option that is V.

*p uncovered.* Then D = L+R is odd. The core is not a single pair with an entry 1, because such a pair has even total and would be A or B. The moves in case 3 of Step 1 (or their conjugates) give an odd list with L+R even. It is generic: for b >= 3 the core has at least two pairs; for b = 1 and K = (a,d), we have a,d >= 2, so (a+1,d) has no entry 1. It is V by (G).

*p covered.* Then k is even. Write p = P S with P all A, S all B, and P not ending in (1,1).

* (U) If p contains (a,1)(c,1) with a >= 3, preceded only by A pairs and followed only by B pairs, then: for c = 1 merge to (a,2); for c >= 3 lower c, giving the core (a,1)(c−1,1). The result is generic with L+R = k−2, so it is V.
* If |P| >= 2, let (1,c)(1,b) be its last two pairs; here b >= 3. For c = 1 merge to (2,b); for c >= 3 lower c, giving the core (1,c−1)(1,b). Again L+R = k−2, so it is V.
* If P is empty and p begins with (a,1), a >= 3, use (U).
* Otherwise p = (1,b)S with b odd, S all B, and |S| = k−1 odd. If |S| = 1, p is a hook list. If |S| >= 3 and S begins with (a,1), a >= 3, use (U). If S = (1,1)S', then |S'| = k−2 is even and >= 2. For b >= 3 lower b, giving (1,b−1)(1,1)S', which is V by (F1). For b = 1 merge the first two pairs, giving (2,1)S', which is V by (F2).

This proves (T).

## Conclusion

If λ is nonempty with pair (0,1), then G(λ) = 0 makes its list even (Step 1), and G⁻(λ) = 1 makes it an even-by-even hook by (T). Conversely, a hook list is covered with k = D = 2, so G = 0, and G⁻ = 1 by (T). ∎

## Verification

* `solution.lean`: the full formal proof, from the definition of the game on multisets of parts. Names: `Statement`, `solution`; Step 1 is `Z_iff`, `Q_iff`, `both_odd`; Step 2 is `main`, `cov_move`, `c2`; the translation from partitions to lists is `option_iff`. In Lean, both entries of a pair are stored minus one.
* `check.py` (output in `check.log`): `python3 check.py 34 16` computes Conway pairs directly for all 66272 nonempty partitions of n <= 34, with no exception to the theorem. It also tests the outcome criteria and T, G, F1, F2 on all 32767 nonempty lists with |p| <= 16. The authors and PR 76 report checks to size 50, so this is a test of the lemmas, not an extension of the range.

## Prior art and what remains uncertain

* The "if" direction was known: it follows from the paper's hook values, and it is formalized in PR 76, which marks the converse as not proved. The Step 1 criteria are known, as credited above.
* The notes in Destopirow/crim-hook-conjectures (14 December 2026) state that Conjecture 6 is not resolved there.
* No proof of the converse was found in web searches or in the repositories read by git. GitHub issue and pull-request search was rate-limited, and Zenodo, Semantic Scholar and the Palomar registry could not be opened, so an independent earlier proof cannot be excluded.

## References

1. I. Bašić, E. Gottlieb, M. Krnc, arXiv:2606.16828v1.
2. github.com/umaia1234/agentic-conjectures, pull requests 73 and 76 (Lean formalization of Zeng's classification; misère classification). Zeng's preprint itself was not seen.
3. github.com/Destopirow/crim-hook-conjectures, `misere.md` and `frontiers/NIMBERS.md`.
4. github.com/lefttosolve2/open-math-agents, pull request 17107 (Denyven; normal-play criterion), known only through the citation in 3.
