# SelfAvoidingWalk.self_avoiding_walk_closed_form: the question is degenerate

Formal statement (FormalConjectures/Wikipedia/SelfAvoidingWalk.lean):

    def self_avoiding_walk_closed_form.answer : ℕ → ℕ → ℕ := sorry
    theorem self_avoiding_walk_closed_form : cN = self_avoiding_walk_closed_form.answer

where cN d n = ncard {p : Σ u, (integerLattice d).Walk 0 u | p.2.IsPath ∧ p.2.length = n}.

## Claim
The statement gives no criterion for what counts as an acceptable "closed form", so it has no
mathematical content beyond the definition of cN. The informal question quoted in the module
docstring ("a closed-form formula or a general computable algorithm") is also answered at once
by brute force:

    cN d n = #{ s : Fin n → Fin d × {+1,-1} : the partial sums 0, e(s_0), e(s_0)+e(s_1), ... ,
              where e(i, ε) = ε·(unit vector i), are pairwise distinct }.

This is a finite count, so it is computable (2^n d^n step sequences, with an injectivity check on
the n+1 partial sums for each). The bijection is the standard one: a walk in integerLattice d from 0
is determined by its sequence of steps (integerLattice_adj and single_units_injective in the file
show that every step is a unique ±e_i), and IsPath means that its support list, which is the
list of partial sums, is Nodup.

So either (a) the target is trivial, answered by this explicit finite sum (or simply by cN itself),
or (b) it asks for an undefined notion of "closed form" that cannot be checked in Lean.
The real open questions are of the form "is there a polynomial-time algorithm" or "is the
generating function D-finite/algebraic" (it is believed, from numerical work, not to be
D-finite; I did not check the literature on this here). None of these is what the formal
statement says.

## Status
Not checked in Lean. A Lean proof with answer := the brute-force count above is possible but needs
a Walk <-> step-sequence bijection (estimated 150+ lines). Whether the community accepts
such a value as an "answer" is a convention question. Hence moderate confidence.
