# Open Problems in Topology II, Chapter 20: the formal `problem_419` cannot be settled in ZFC

Target: `OpenProblemsInTopologyII.Chapter20.problem_419`. Verdict: misformalized (the case ω = cf κ < κ is not excluded).

## Formal statement

    ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ →
      ((∃ (X : Type) (_ : TopologicalSpace X), Splendid X ∧ #X = κ) ↔
        ∃ (Y : Type) (F : Set (Set Y)), #Y = κ ∧ (∀ s ∈ F, s.Countable) ∧
          ∀ a : Set Y, a.Countable →
            (∃ s ∈ F, a ⊆ s) ∧ ((fun s ↦ a ∩ s) '' F).Countable)

Write S(κ) for the left side and K(κ) for the right side. κ ranges over all infinite cardinals, including ℵ_ω.

## Claim

Given the published ZFC theorem that S(ℵ_n) holds for every n < ω, the formal statement is equivalent to
"there is no cofinal Kurepa family on a set of size ℵ_ω", that is, to ¬K(ℵ_ω).

- It is false if there is a splendid space of size at least ℵ_ω, for example under V = L.
- It is true under Chang's conjecture (ℵ_{ω+1}, ℵ_ω) ↠ (ℵ_1, ℵ_0), which is consistent relative to large cardinals.

So, if those large cardinals are consistent, ZFC neither proves nor refutes it. The case that decides it is
κ = ℵ_ω, where S(κ) fails for an elementary reason.

## Argument

1. S(κ) implies K(κ), for every κ (known; stated in Clontz-Dow). Let X be splendid. Closures of countable sets
   are countable and countably compact, hence compact. Each point has a base of countable compact open sets:
   take f : X → [0,1] with f(x) = 1 and f = 0 off a countable open set. Its range is countable, so some r in
   (0,1) is missed, and {f > r} = {f ≥ r} is clopen and lies in a countable set. Let F be the family of
   countable compact open sets. A countable a has compact closure, so it lies in some K in F. A countable compact
   K has only countably many relatively open compact subsets, so F has countably many traces on K, hence on a.

2. K(κ) and μ ≤ κ imply K(μ): pull the family back along an injection.

3. S(ℵ_ω) fails; even no good space has size ℵ_ω (known: "unless ω = cf κ < κ" in Juhász-Shelah-Soukup).
   Write X as the union of sets X_n with |X_n| ≤ ℵ_n, increasing in n. Let U_n be the union of countable open
   neighbourhoods of the points of X_n, so |U_n| ≤ ℵ_n. Pick x_n outside U_n. Any p lies in some U_n, an open
   set that contains x_m only for m < n. So the sequence has no cluster point, against countable compactness.

4. The formal statement therefore gives ¬K(ℵ_ω). Conversely suppose ¬K(ℵ_ω). By 2, K(κ) fails for all
   κ ≥ ℵ_ω, and by 1 so does S(κ). For κ = ℵ_n both sides hold, by S(ℵ_n) and 1.

5. Under V = L, S(ℵ_{ω+1}) holds, so K(ℵ_{ω+1}) and hence K(ℵ_ω) hold, and the statement is false.

6. Under (ℵ_{ω+1}, ℵ_ω) ↠ (ℵ_1, ℵ_0), K(ℵ_ω) fails. Suppose F witnesses it on Y = ω_ω. No ℵ_ω countable sets
   are cofinal in [ω_ω]^ω (diagonalize), so F has ℵ_{ω+1} distinct members s_α. For α ≠ β let d(α,β) be a point
   of ω_ω in exactly one of s_α, s_β. The transfer gives A ⊆ ω_{ω+1} of size ℵ_1, closed under d into a
   countable a ⊆ ω_ω. Then the s_α ∩ a for α in A are ℵ_1 distinct traces on a countable set, a contradiction.

## Lean

`work/q01/lean/Books_OpenProblemsInTopologyII_Chapter20/problem_419_conditional.lean` compiles without `sorry`,
with axioms propext, Classical.choice and Quot.sound only. It was run with the probe command. It is not an
accepted submission, because it does not prove or refute the target. It contains:

- `not_good_aleph_omega` (step 3), `Splendid.kurepa` and `problem_419_forward` (step 1), `CofinalKurepa.mono` (step 2);
- `not_419_of_large_splendid`: a splendid space of size at least ℵ_ω refutes `problem_419`;
- `problem_419_iff`: assuming splendid spaces of every size ℵ_n, `problem_419` ↔ ¬ (cofinal Kurepa family on ℵ_ω).

Steps 5 and 6 and the theorem S(ℵ_n) are not formalized.

## Sources (all seen only as search extracts; the hosts could not be opened)

- Juhász, Nagy, Weiss, On countably compact, locally countable spaces (1979): S(ℵ_n) in ZFC; under V = L a
  space of size κ exists iff κ = ω or κ^ω = κ. The splendid form under V = L (cf κ uncountable) is reported in
  a survey, arXiv:1705.06195.
- Juhász, Shelah, Soukup, More on countably compact, locally countable spaces, Israel J. Math. 62 (1988) 302-310:
  the abstract says that the Chang conjecture above implies ¬S(κ) for all κ ≥ ℵ_ω, and that
  "S(κ) holds unless ω = cf κ < κ" is consistent.
- arXiv:2210.11962: consistently, relative to a huge cardinal, there is no cofinal Kurepa family in [ω_ω]^ω.
- Clontz, Dow, Almost compatible functions and infinite length games: compact open sets form a cofinal Kurepa
  family; the converse is given as an open question of Nyikos.

## What remains uncertain

- The chapter itself was not read, so it is not known whether the book excludes ω = cf κ < κ.
- The consistency statements rest on the cited papers. Step 6 was checked by hand.
- A natural repair is to add the hypothesis "κ = ℵ₀ or cf κ > ω". The repaired statement still holds under the Chang
  conjecture (step 4), so it is not refutable in ZFC if that is consistent. We did not settle whether ZFC proves it.

## The other targets

No progress on 415-418 and 420-423, and no flaw found in their statements. Immediate implications: 421 → 420,
423 → 420, 421_succ → 422.
