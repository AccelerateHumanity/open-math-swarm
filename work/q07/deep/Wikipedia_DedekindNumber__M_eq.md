# DedekindNumber.M_eq (Wikipedia/DedekindNumber.lean)

## Formal statement

```lean
def M_eq.answer : ℕ → ℕ := sorry
theorem M_eq : M = M_eq.answer
```
where `M n = Fintype.card {f : (Fin n → Bool) → Bool // Monotone f}`. The docstring says the open question is
"No closed-form expression that allows efficient computation of Dedekind numbers is currently known."

## Claim

The formal statement is settled, in answer mode, by Kisielewicz's arithmetic formula (A. Kisielewicz, "A solution of
Dedekind's problem on the number of isotone Boolean functions", J. reine angew. Math. 386 (1988)). The file already
contains this formula as `kisielewiczFormula`. The open question (efficiency) is not part of the formal statement, so
the verdict is **misformalized**: the result rests on the statement asking only for some function `ℕ → ℕ`.

We give our own self-contained Lean proof of `M = kisielewiczFormula`. It is also a proof of the file's sorried
theorem `M_eq_kisielewiczFormula`. We did not use the external proof (Palomar / joelcanary repository), which we
could not open.

## Argument

Write b_m(x) for `x.testBit m`.
1. Inner product Q(i,j) = ∏_{m ≤ log2 i} ((1 - b_m(i)) + b_m(i) b_m(j)). Each factor is 1 if b_m(i) → b_m(j) and 0
   otherwise. For m > log2 i we have b_m(i) = 0, because i < 2^(log2 i + 1). So Q(i,j) = [i ⊆ j bitwise].
2. Each factor 1 - b_i(k) b_j(k) Q(i,j) (truncated subtraction, all terms in {0,1}) is 0 exactly when i and j are both
   in k and i ⊆ j bitwise. Otherwise it is 1.
3. The summand for k < 2^(2^n) is therefore 1 iff no i < j ≤ 2^n has both bits set in k with i ⊆ j bitwise. The case
   j = 2^n is vacuous because b_{2^n}(k) = 0. Call this AntiN(n,k).
4. Encode k ∈ Fin(2^(2^n)) as a family of subsets of Fin n, using `finFunctionFinEquiv` twice: digits base 2 equal
   testBit. For codes a, b < 2^n, bitwise inclusion is subset inclusion. Bitwise inclusion with a ≠ b forces a < b
   (`Nat.le_of_testBit`). So AntiN(n,k) is equivalent to the family being Sperner.
5. So kisielewiczFormula n = #Sperner families = M' n = M n, using `M_eq_M'` from the file.

## Lean status

ACCEPTED. Checker id `Wikipedia_DedekindNumber_b292f62e`. Mode answer, answer const `DedekindNumber.M_eq.answer`.
The answer is the explicit Kisielewicz formula, written out inline. Axioms are propext, Classical.choice and
Quot.sound only. File: /home/user/open-math-swarm/work/q07/lean/Wikipedia_DedekindNumber__M_eq/solution.lean

## Uncertainty

The Lean proof is machine-checked. The only judgment call is the verdict. Kisielewicz's formula needs a sum of
2^(2^n) terms, so it is not "efficient", and the docstring's informal question is untouched. The formal `M_eq` is
trivially satisfiable by any provably equal expression; even `M'` with `M_eq_M'` works. We recommend that maintainers
recategorize `M_eq` or remove it, and use the proof above to close `M_eq_kisielewiczFormula`.

Sources not opened: the Palomar registry, the joelcanary/kisielewicz-dedekind-lean repository, and the Kisielewicz
paper itself. The formula is the one stated in the file.
