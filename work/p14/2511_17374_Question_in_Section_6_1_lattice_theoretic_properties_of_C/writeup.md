# The lattice of closed sets of combinable theories is not distributive

**Source.** B. Przybocki, G. V. Toledo, Y. Zohar, *Characterizing Sets of Theories That Can Be Disjointly Combined*, arXiv:2511.17374 (Proc. ACM Program. Lang. 10, POPL, 2026), Section 6.1: "we do not know if C is distributive."

**Verdict.** C is not distributive. The proof is complete and is formalized in `solution.lean`, which the Lean checker accepted (`¬ Statement`).

## Statement

- A theory is a set of first-order sentences over a countable signature whose symbols come from a fixed set.
- It is *decidable* if an algorithm takes a quantifier-free formula over the signature and returns whether some model of the theory satisfies it.
- 𝔗 is the set of decidable theories. T₁ ⊔ T₂ is the union of the axioms after renaming the signatures apart. T₁ and T₂ are *combinable* if T₁ ⊔ T₂ is decidable.
- For X ⊆ 𝔗, G(X) = {T ∈ 𝔗 : T ⊔ T' ∈ 𝔗 for all T' ∈ X}.
- C is the set of X ⊆ 𝔗 with G(G(X)) = X, ordered by inclusion. The meet is X ∩ Y and the join is G(G(X ∪ Y)).

**Theorem.** There are X, Y, Z ∈ C with X ∧ (Y ∨ Z) ≠ (X ∧ Y) ∨ (X ∧ Z).

## The theories

All theories below use the signature with nullary predicates P_0, P_1, ... and the axioms P_i → ¬P_j (i ≠ j). Fix a set A ⊆ ℕ that is **not computable**, with complement Aᶜ. For B ⊆ ℕ define theories by the cardinalities allowed when P_i holds. If no P_i holds, every cardinality is allowed.

| theory | cardinality of a model of P_i |
|---|---|
| T_B | 2i+2, or 2i+1 if i ∈ B |
| T = T_ℕ | 2i+1 or 2i+2 |
| E | 2i+1 |
| R_B | infinite, or 2i+1 if i ∈ B |
| R_∅ | infinite |

These are axiomatizable: add P_i → |M| ≠ n for each forbidden finite n. For T_B and E also add P_i → |M| ≤ 2i+2.

Put cl(S) = G(G({S})). The counterexample is X = cl(T), Y = cl(T_A), Z = cl(T_{Aᶜ}).

## Decidability facts

**(0)** T_B, E and R_B are decidable for every B, computable or not. The pairs (T, E), (T, R_∅), (T_A, R_{Aᶜ}) and (T_{Aᶜ}, R_A) are combinable.

*Proof.* The signatures contain only nullary predicates, so the atoms are equalities of variables and the predicates. Whether φ holds in some structure with a given set of true predicates depends only on min(|M|, c), where c is the number of variables of φ, and a larger |M| can only help. A predicate not occurring in φ can be switched off, which only relaxes the axioms. So finitely many choices of true predicates have to be checked, each with the largest allowed cardinality. That cardinality is computable:

- For P_i true in T_B it is 2i+2, because this value is always allowed. For P_i true in R_B it is infinite, for the same reason. For E it is 2i+1. If no predicate holds, it is infinite.
- In a combination write Q_j for the second copy of the predicates. If only one of P_i, Q_j holds, use the previous item.
- T ⊔ E with P_i and Q_j true: the cardinality is 2i+1 if i = j, and there is no model if i ≠ j.
- T ⊔ R_∅ with P_i and Q_j true: one side is finite and the other infinite, so there is no model.
- T_A ⊔ R_{Aᶜ} with P_i and Q_j true: a common cardinality is finite and odd, hence 2i+1 = 2j+1 with i ∈ A and i ∈ Aᶜ. There is no model. The pair (T_{Aᶜ}, R_A) is the same. ∎

**(1)** T and R_A are not combinable. In T ⊔ R_A the formula P_i ∧ Q_i is satisfiable exactly when i ∈ A: the common cardinality can only be 2i+1. A decision procedure would compute A.

**(2)** If S is combinable with T_A and with T_{Aᶜ}, then S is combinable with T.

*Proof.* The models of T are exactly the models of T_A together with the models of T_{Aᶜ}. If P_i holds with cardinality 2i+1, then i ∈ A or i ∈ Aᶜ. All other models of T are models of both. So φ is satisfiable in S ⊔ T iff it is satisfiable in S ⊔ T_A or in S ⊔ T_{Aᶜ}. ∎

**(3)** If S is combinable with E, R_∅ and R_{Aᶜ}, then S is combinable with R_A.

*Proof.* Let φ be a quantifier-free formula over the signature of S ⊔ R_A. The claim is that φ is satisfiable in S ⊔ R_A iff

- (a) φ is satisfiable in S ⊔ R_∅, or
- (b) for some Q_j occurring in φ, φ ∧ Q_j is satisfiable in S ⊔ E and not satisfiable in S ⊔ R_{Aᶜ}.

This is decidable by hypothesis, since only finitely many j occur in φ.

*If φ is satisfiable in S ⊔ R_A, then (a) or (b).* Suppose (a) fails and let M be a model.

- If no Q_j occurring in φ holds in M, switch off all Q's. The result is a model of S ⊔ R_∅ satisfying φ, which contradicts the failure of (a).
- So some occurring Q_j holds. M is finite, since otherwise it is a model of S ⊔ R_∅. Hence |M| = 2j+1 and j ∈ A, and M shows that φ ∧ Q_j is satisfiable in S ⊔ E.
- A model of φ ∧ Q_j in S ⊔ R_{Aᶜ} would be infinite, which is excluded because (a) fails, or would need j ∈ Aᶜ, which is false. So (b) holds.

*If (a) or (b), then φ is satisfiable in S ⊔ R_A.* Models of R_∅ are models of R_A. For (b), take a model of S ⊔ E satisfying φ ∧ Q_j. It has 2j+1 elements. If j were in Aᶜ, it would be a model of S ⊔ R_{Aᶜ}, contradicting (b). So j ∈ A and it is a model of S ⊔ R_A. ∎

## The counterexample

**T ∈ X ∧ (Y ∨ Z).** Clearly T ∈ cl(T). If S ∈ G(Y ∪ Z), then S is combinable with T_A ∈ Y and T_{Aᶜ} ∈ Z, hence with T by (2). So T ∈ G(G(Y ∪ Z)) = Y ∨ Z.

**T ∉ (X ∧ Y) ∨ (X ∧ Z).** By (1) it is enough to show that R_A ∈ G((X ∩ Y) ∪ (X ∩ Z)).

- Let S ∈ X ∩ Y. By (0), E and R_∅ lie in G({T}), and S ∈ G(G({T})), so S is combinable with E and R_∅. By (0), R_{Aᶜ} ∈ G({T_A}), and S ∈ G(G({T_A})), so S is combinable with R_{Aᶜ}. By (3), S is combinable with R_A.
- Let S ∈ X ∩ Z. By (0), R_A ∈ G({T_{Aᶜ}}), and S ∈ G(G({T_{Aᶜ}})), so S is combinable with R_A.

Hence the two sides differ. ∎

**Remark.** The set A only has to be non-computable. No enumeration of the signature of S is used, so the argument also covers signatures whose set of symbols is not computable.

## The formalization

`solution.lean` proves `theorem solution : ¬ Statement`, using only the axioms `propext`, `Classical.choice` and `Quot.sound`. Modelling choices:

- Symbols are natural numbers. A signature gives, for each arity, a set of function symbols and a set of predicate symbols.
- The disjoint union renames k to 2k in the first signature and to 2k+1 in the second. Combinability is proved to be symmetric.
- Formulas are Mathlib's first-order formulas with variables indexed by ℕ. They are passed to the algorithm through an explicit Gödel numbering, which is proved injective (`formCode_injective`).
- An algorithm is a partial recursive function that must give the right answer on every quantifier-free formula of the signature.
- Models are nonempty and live in `Type`. By Löwenheim–Skolem this does not change satisfiability, because signatures are countable.
- C is defined with its lattice structure as in Proposition 3.3 of the paper, and `Statement` is the distributive law.

The Lean proof of (3) searches all j below the Gödel number of φ instead of only the occurring ones, which gives the same answer.

## What was not settled or searched

- Whether C is modular, and whether it contains the five-element lattice M3, was not studied.
- Prior art: trackers, GitHub issue and pull request search by arXiv number, the local recent-arXiv copy and several web searches found no answer to the question. The follow-up papers arXiv:2605.30762 and arXiv:2610.04228 were fetched and searched by keyword. They discuss the same lattice, and neither text contains the word "distributive".
- Zenodo, the Palomar registry and Semantic Scholar could not be opened, and some GitHub phrase searches were refused by a rate limit.

## References

1. B. Przybocki, G. V. Toledo, Y. Zohar, *Characterizing Sets of Theories That Can Be Disjointly Combined*, arXiv:2511.17374.
2. *Bringing closure to theory combination properties*, arXiv:2605.30762.
3. *Two generalizations of shininess*, arXiv:2610.04228.
