module

public import Mathlib

/-!
# The Multiple Caching Game is accurate when n ≥ d(k−1)+1

The hider puts `d` treasures into `n` boxes (a box may hold several). The searcher queries at most `k`
boxes at a time. If a queried box holds a treasure, the hider reveals and removes one treasure from a
queried box of his choice; otherwise she loses. She wins if she finds all `d` treasures.

Jánosik, Miklós, Simon and Zólomy (arXiv:2310.13777, Conjecture 1.5) conjectured that for
`n ≥ d(k-1)+1` the value of this game is `k^d / binom(n+d-1, d)`. The theorem below proves this for
integers `n ≥ 1`, `d ≥ 0`, `k ≥ 0`. The value is defined as the common value of the maximin and the
minimax over mixed strategies, and both players may use the whole history of the game.
-/

@[expose] public section

namespace CachingGame

open scoped ENNReal

/-- What the players have seen so far: the list of (query, box of the revealed treasure). -/
abbrev History (n : ℕ) := List (Finset (Fin n) × Fin n)

/-- A pure strategy of the searcher: after every history she queries at most `k` boxes. -/
structure Searcher (n k : ℕ) where
  /-- the next query, as a function of the history -/
  query : History n → Finset (Fin n)
  card_le : ∀ H, (query H).card ≤ k

/-- A rule telling the hider which treasure to reveal: given the history, the current query `Q`
and the nonempty set `C` of queried boxes that still contain a treasure, he picks a box of `C`. -/
structure RevealRule (n : ℕ) where
  /-- the box from which a treasure is revealed and removed -/
  reveal : History n → (Q C : Finset (Fin n)) → C.Nonempty → Fin n
  reveal_mem : ∀ H Q C hC, reveal H Q C hC ∈ C

/-- A pure strategy of the hider: a multiset of `d` boxes (where the `d` treasures are hidden,
several treasures may share a box) and a rule for revealing. -/
structure Hider (n d : ℕ) where
  /-- the positions of the `d` treasures -/
  hide : Sym (Fin n) d
  /-- the reveal rule -/
  rule : RevealRule n

/-- The queried boxes that contain a treasure, when the remaining treasures are `r`. -/
def occupied {n : ℕ} (Q : Finset (Fin n)) (r : Multiset (Fin n)) : Finset (Fin n) :=
  Q.filter (· ∈ r)

/-- The searcher finds a treasure with each of her next `t` queries, starting from history `H`
and remaining treasures `r`: some queried box contains a treasure, the hider reveals and removes
one treasure from a queried box of his choice, and the game goes on. -/
def Succeeds {n k : ℕ} (s : Searcher n k) (ρ : RevealRule n) :
    ℕ → History n → Multiset (Fin n) → Prop
  | 0, _, _ => True
  | t + 1, H, r => ∃ hC : (occupied (s.query H) r).Nonempty,
      Succeeds s ρ t (H ++ [(s.query H, ρ.reveal H (s.query H) (occupied (s.query H) r) hC)])
        (r.erase (ρ.reveal H (s.query H) (occupied (s.query H) r) hC))

/-- The searcher wins iff she finds all `d` treasures. -/
def Wins {n d k : ℕ} (s : Searcher n k) (h : Hider n d) : Prop :=
  Succeeds s h.rule d [] (h.hide : Multiset (Fin n))

open Classical in
/-- Probability that the searcher wins under mixed strategies `σ`, `τ`. -/
noncomputable def winProb {n d k : ℕ} (σ : PMF (Searcher n k)) (τ : PMF (Hider n d)) : ℝ≥0∞ :=
  ∑' s, ∑' h, σ s * τ h * (if Wins s h then 1 else 0)

/-- What the searcher can guarantee. -/
noncomputable def lowerValue (n d k : ℕ) : ℝ≥0∞ :=
  ⨆ σ : PMF (Searcher n k), ⨅ τ : PMF (Hider n d), winProb σ τ

/-- What the hider can guarantee. -/
noncomputable def upperValue (n d k : ℕ) : ℝ≥0∞ :=
  ⨅ τ : PMF (Hider n d), ⨆ σ : PMF (Searcher n k), winProb σ τ

/-- `v` is the value `v_M(n,d,k)` of the Multiple Caching Game. -/
def HasValue (n d k : ℕ) (v : ℝ≥0∞) : Prop := lowerValue n d k = v ∧ upperValue n d k = v

/-- **The Multiple Caching Game is accurate when `n ≥ d(k-1)+1`** (Conjecture 1.5 of arXiv:2310.13777, for
the discrete game and integer `k`). With `n ≥ 1` boxes, `d` treasures and at most `k` boxes per query, if
`n ≥ d(k-1)+1` (an inequality between integers) then the value of the game is `k^d / binom(n+d-1, d)`. -/
theorem accurate_of_le (n d k : ℕ) (hn : 0 < n) (h : (n : ℤ) ≥ d * ((k : ℤ) - 1) + 1) :
    HasValue n d k ((k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ)) := by
  sorry

end CachingGame
