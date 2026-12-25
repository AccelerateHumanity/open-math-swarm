# Seymour's second neighbourhood conjecture: settled (positively) in the literature

Target: `SeymourSecondNeighborhoodConjecture.seymour_second_neighborhood_conjecture`

    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj],
      IsOriented D → ∃ v, (outNeighbors D v).card ≤ (secondOutNeighbors D v).card

This is the informal conjecture. No formalization flaw found (Nonempty is assumed, loops and digons are excluded).

## Who settled it
1. OpenAI, "A proof of Seymour's second-neighborhood conjecture", preprint dated 23 September 2026,
   github.com/openai/math, with Lean theorem `OAI.SeymourSecondNeighborhood.exists_goodVertex`
   (`lean/OAI/Combinatorics/SecondNeighborhood/Main.lean`). Not refereed.
2. R. Bourneuf, P. Charbit, S. Coulomb, S. Thomassé, "A short proof of Seymour's Second Neighborhood
   Conjecture", arXiv:2611.32872v1 (24 Nov 2026). Uses Lemma 2.2 of 1, then a different argument.

Formal-conjectures pull request 10409 (markprizmic1-source) links 1 but keeps the `open` tag.

## Match with the formal statement
OpenAI's `IsOriented`, `firstNeighbors`, `secondNeighbors` and `GoodVertex` for r := D.Adj have the same
defining conditions as the target's definitions (w ≠ v, not an out-neighbour, reached in two steps).
The theorem assumes the same Fintype, DecidableEq and Nonempty instances. Only the packaging of the
relation and the decidability instances differ.

## What was checked
- Read by hand, step by step: Lemma 2.2 of 1 (subset deficit) and all of 2. Together they form a complete
  proof. No gap found. Points that needed care:
  - Lemma 2.2 gives |F²(S)\F(S)| < |F(S)\S| for nonempty proper S. With X⁺ = X ∪ F(X) and
    b(X) = |F(X)\X|, F(X⁺)\X⁺ ⊆ F²(X)\F(X), so b(X⁺) < b(X), as 2 needs.
  - R⁺ is oriented: if y ∈ R_v⁺ and v ∈ R_y⁺ with v ≠ y, via a ∈ R_v, y ∈ N⁺[a], b ∈ R_y, v ∈ N⁺[b], then
    a ∈ H_b and b ∈ H_a, so a = b; then a ∈ H_v and v ∈ H_a give a = v, and likewise a = y. Contradiction.
  - H' in the induction is saturated: given an extension H'' ⊇ H', replace H''_v by H_v outside U. The result
    is admissible, so its Φ is ≥ Φ(H'), and saturation of H shows Φ(H'') is at least that.
- The rest of 1 (pruning lemma, extremal argument) was read, but not checked line by line.
- The Lean sources of 1 in the SecondNeighborhood folder were read in part (Main, Model, Reduction,
  ReductionCore, Pruning, ExtremalContradiction, the start of Basic). A text search of the whole folder at
  commit 25d68c071b4859f800ddbe07a3d51f37830104d2 found no sorry, axiom or native_decide.

## What remains uncertain
- The OpenAI Lean code was not compiled here (third-party code is not run), so its acceptance by Lean is
  the authors' claim. No Lean proof was submitted to our checker.
- No refereed publication was found. The lookup script had not finished; Palomar and Zenodo were not
  confirmed searched.
- arXiv:2501.00614 (C. N. Glover, v14) claims another proof; only its abstract was read and it is not relied on.
