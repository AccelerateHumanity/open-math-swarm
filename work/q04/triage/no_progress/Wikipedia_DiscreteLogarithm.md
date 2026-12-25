# Wikipedia/DiscreteLogarithm.lean — `PolyTime.isPolyTime_discreteLogDecision`

## The exact formal statement

```lean
noncomputable def discreteLogDecision (input : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (g, h, p, k) := input
  if Nat.Prime p ∧ 0 < g ∧ g < p ∧ 0 < h ∧ h < p ∧ ∃ x ≤ k, (g ^ x) % p = h then
    true
  else
    false

@[category research open, question, AMS 68]
theorem isPolyTime_discreteLogDecision : IsPolyTime discreteLogDecision
```

`IsPolyTime` (FormalConjecturesForMathlib/Computability/Complexity.lean) unfolds to
`Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)` for the canonical
`BitstringEncoding` instances. Crucially the `BitstringEncoding ℕ` instance is
`Computability.encodeNat`, i.e. **little-endian binary**, and the `Prod` instance is
`delimit (bitEncode p.1) ++ bitEncode p.2`. So the input length of `(g,h,p,k)` is
Θ(log g + log h + log p + log k) — the standard succinct encoding, **not** unary.
There is therefore no encoding loophole that would make the statement trivially true.

## Faithfulness check (no formalization flaw found)

* `p` prime forces `p ≥ 2`, so the `x = 0` case gives `g^0 % p = 1 % p = 1`: the
  instance `(g, 1, p, k)` is always `true`. That matches the mathematics (the
  identity always has logarithm 0) and is not a defect.
* The guard `0 < g ∧ g < p ∧ 0 < h ∧ h < p` restricts to genuine units; outside the
  promise domain the answer is `false`, as the docstring states. This makes the
  problem a total decision problem rather than a promise problem, which is the
  right move for a `P`-membership question.
* `g` is not required to be a generator and `h` need not lie in `⟨g⟩`; in that case
  the answer is `false` for every `k`. Again faithful.
* `∃ x ≤ k` with `k` given in binary: the bounded-threshold decision version. It is
  standard that this decision version is polynomial-time equivalent to computing the
  discrete logarithm itself (binary search on `k` over `[0, p-2]` costs O(log p)
  oracle queries), so the formal statement is equivalent to "DLP mod a prime is in
  deterministic polynomial time" — exactly the intended open problem.
* `discreteLogDecision` is marked `noncomputable` only because the file opens
  `Classical`; the predicate is in fact decidable, so this is cosmetic and does not
  affect the truth value of the statement.

Conclusion: the formalization is a faithful rendering of the Wikipedia open problem.

## Status in the literature (sources actually consulted)

* `cloud/prior.py` on `PolyTime.isPolyTime_discreteLogDecision` and on the phrases
  "discrete logarithm polynomial time" / "discreteLogDecision IsPolyTime Lean":
  no trackers hit; the GitHub-search legs returned a rate-limit error and Zenodo and
  the Palomar registry are blocked on this machine, so those three were **not**
  searched. Stated as a limitation, not as evidence of novelty.
* WebSearch (search extracts only, pages not opened): no verified classical
  polynomial-time DLP algorithm. The nearest 2026 items are subexponential
  (an IACR ePrint claiming expected time 2^{O(b/(log b)^{1/4})} for ECDLP, and a
  disputed L[1/2] ECDLP preprint). None of these would prove `IsPolyTime`.
* `git log` in the clone of formal-conjectures main: the file is untouched since the
  commit that introduced it (#4416); the tag is still `research open`.

### Pull request 5423 does **not** settle this statement

PR google-deepmind/formal-conjectures#5423 (henrykmichalewski) was fetched and
diffed (`git diff main...refs/pull/5423/head`). It adds an *independent, also open*
formalization in `FormalConjectures/.../NumberTheoryProblems.lean`:

```lean
@[category research open, AMS 11 68 94]
theorem discreteLogarithm_polytime :
    answer(sorry) ↔ HasPolyTimeSolver DiscreteLogarithmPromise DiscreteLogarithmOutput
```

together with `DiscreteLogarithmInput := ℕ × ℕ × ℕ`, a `DiscreteLogarithmPromise`
and `DiscreteLogarithmOutput`, uniqueness lemmas, and `decide`-checked examples.
It is the *search* (promise-problem) version of the same question, left `sorry`;
it contains no proof of either direction, so `isPolyTime_discreteLogDecision`
remains open. The two statements are polynomial-time equivalent by binary search,
so whoever settles one settles the other.

## Tractability

0. Proving `IsPolyTime discreteLogDecision` requires a classical polynomial-time
discrete-logarithm algorithm (which would break Diffie–Hellman, DSA and much of
deployed cryptography). Disproving it requires a superpolynomial deterministic
lower bound for a problem in NP ∩ coNP, which is far beyond current technique
(it would in particular separate P from NP ∩ coNP). Neither is within reach of a
day's work, and no partial Lean progress is meaningful here: `IsPolyTime` is an
all-or-nothing `Nonempty` of a Turing-machine construction.

## What remains uncertain

Only the prior-art coverage: the GitHub issue/PR search leg of `prior.py` was rate
limited and Zenodo and the Palomar registry are unreachable from this machine, so a
Lean "proof" posted only in an issue could in principle have been missed. Given the
nature of the problem (a genuine polynomial-time DLP algorithm would be worldwide
news) this risk is negligible.
