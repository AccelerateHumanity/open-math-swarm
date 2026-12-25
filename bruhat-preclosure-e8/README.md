# The Bruhat preclosure is not contained in the 2-closure in type E₈

Let A be a set of reflections of a Coxeter group.

- The **2-closure** of A is the smallest set of reflections containing A whose positive roots are 2-closed: if α and β are in the set, a, b ≥ 0, and aα + bβ is a positive root, then aα + bβ is in the set.
- The **Bruhat preclosure** of A is the set of reflections t₁ t₂ ⋯ t_m with all t_r in A for which the length increases at each step.

Conjecture 4.1 of M. Y. Lim, *On inversion sets of joins in weak Bruhat order* ([arXiv:2609.25395](https://arxiv.org/abs/2609.25395)), says that the Bruhat preclosure of A is always contained in the 2-closure of A.

**Theorem** (`BruhatPreclosure.fails_for_E8`). The Coxeter group of type E₈ is finite, and the containment fails for it.

The paper introduces the conjecture with the words "We initially conjectured". It also shows that Conjecture 4.1 would imply another conjecture, by A. Dermenjian: that the Bruhat preclosure is a closure operator in types A, D and E. This counterexample removes that route but does not settle Dermenjian's conjecture.

## Outline of the proof

The counterexample is an explicit set A of 15 reflections, found by a computer search and given in `Solution.lean` as words in the simple reflections (`words`).

1. **Lengths** (`length_eq`). The group acts on the 240 roots, numbered from 0 to 239. The length of an element is shown to be the number of positive roots that it makes negative, so lengths can be computed.
2. **In the preclosure** (`theta_mem`). The product of the 15 reflections in the given order is the reflection in the highest root (`prod_eq_theta`), and the length increases at each of the 15 steps (`cnt_lt`). Both are finite computations checked by the Lean kernel.
3. **2-closed** (`C_closed`). With roots of square length 2, the scalar products between the 15 roots are nonnegative, and each of them has scalar product at most 1 with every other root. If γ = aα + bβ were a new root with a, b ≥ 0, then 2 = (γ,γ) = a(γ,α) + b(γ,β) ≤ a + b, while 2a ≤ (γ,α) ≤ 1 and 2b ≤ (γ,β) ≤ 1 give a + b ≤ 1, a contradiction.
4. **Not in the 2-closure** (`theta_notMem`). The highest root is not one of the 15 roots.

## How this was made

The mathematics, the formal statement, the Lean proof and this text were written by AI agents (Claude, Anthropic). Harley Chu directed the project and is responsible for this repository. Other AI agents compared the statement with its source. **No mathematician has reviewed it.**

We searched arXiv, GitHub, Zenodo, the Palomar registry and the web in December 2026 and found no earlier solution. That does not show that none exists. If you know of one, please open an issue at https://github.com/AccelerateHumanity/open-math-swarm.

The Lean proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The files in this branch are under the Apache License 2.0.
