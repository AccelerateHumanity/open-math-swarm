# SelfAvoidingWalk.self_avoiding_walk_closed_form: degenerate "answer" statement, settled in Lean by brute force

## Formal statement
    def self_avoiding_walk_closed_form.answer : ℕ → ℕ → ℕ := sorry
    theorem self_avoiding_walk_closed_form : cN = self_avoiding_walk_closed_form.answer
with cN d n = ncard {p : Σ u, (integerLattice d).Walk 0 u | p.2.IsPath ∧ p.2.length = n}.

## Claim (verdict: misformalized)
The formal statement only asks for some function equal to cN. It cannot tell a "closed form"
from a brute-force enumeration algorithm. The informal problem in the docstring ("a closed-form
formula or a general computable algorithm") is also answered at once by exhaustive enumeration.
We prove the statement in Lean with an explicit, computable, brute-force answer. So the open
problem (whether a genuine closed form or an efficient formula exists) is not captured by this
statement. The first agent's diagnosis was correct. The only difference is that it guessed
150+ lines for the Lean proof; the proof turned out to take about 100 lines.

## Answer used
    sawLists nbrs v 0       = {[v]}
    sawLists nbrs v (n+1)   = ⋃_{l ∈ sawLists nbrs v n} { w :: l | w ∈ nbrs (head l), w ∉ l }
    latticeNbrs d u         = { u ± e_i : i < d }  (image of Fin d × Bool)
    answer d n              = card (sawLists (latticeNbrs d) 0 n)
This is a decidable Finset computation. `answer 2 2 = 12` is checked by `decide` in the file.

## Proof outline (all steps are in the Lean file)
1. `mem_latticeNbrs`: w ∈ latticeNbrs d u ↔ Adj u w. This uses the file's `integerLattice_adj`
   and the fact that the units of ℤ are ±1.
2. Reversal is a bijection between paths of length n starting at v and paths of length n ending
   at v. So numSAWFrom G v n = ncard of the set T_n of paths of length n ending at v.
3. The map p ↦ p.support is injective on Σ u, Walk u v. The start vertex is the head of the
   support, and `Walk.ext_support` then applies.
4. By induction on n, the image of T_n under support is exactly sawLists nbrs v n. A walk that
   ends at v is extended by `cons` at its start, and `cons_isPath_iff` gives the
   self-avoidance condition w ∉ support.
5. Combining 2 to 4 gives ncard T_n = card (sawLists ...).

## Lean status
The checker accepted it: PASS, id FormalConjectures_Wikipedia_SelfAvoidingWalk_77fef92e
(mode answer, answer const SelfAvoidingWalk.self_avoiding_walk_closed_form.answer). The only
axioms are propext, Classical.choice and Quot.sound. The file is
lean/Wikipedia_SelfAvoidingWalk__self_avoiding_walk_closed_form/solution.lean.

## Remaining uncertainty
The Lean result itself carries none. The judgement call is whether to report this as
"misformalized" or as a solution. The answer is an exponential-time enumeration, not a closed
form, so it does not resolve the intended open problem. That intended problem (closed forms,
or the complexity of computing c_n; the best known methods, such as Jensen's finite-lattice
method, are still exponential) remains open as far as I know. I did no literature search for
this item because the result does not depend on one.
A better formalization would need a criterion for what an answer may be, for example a
polynomial-time computability requirement, or a fixed class of formulas.
