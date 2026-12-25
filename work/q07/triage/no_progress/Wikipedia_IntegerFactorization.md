# Wikipedia/IntegerFactorization.lean — `PolyTime.isPolyTime_primeFactorsList`

## Exact formal statement

```lean
@[category research open, question, AMS 68]
theorem isPolyTime_primeFactorsList : IsPolyTime Nat.primeFactorsList
```

Unfolding the definitions in the repository and Mathlib:

- `IsPolyTime f = IsPolyTimeWithEncoding (BitstringEncoding.toEncoding) (BitstringEncoding.toEncoding) f`
  (`FormalConjecturesForMathlib/Computability/Complexity.lean:68`)
- `IsPolyTimeWithEncoding ea eb f = Nonempty (Turing.TM2ComputableInPolyTime ea.encode eb.encode f)`
- `TM2ComputableInPolyTime` (Mathlib, `Computability/TuringMachine/Computable.lean:174`) bundles a
  `FinTM2` machine `tm`, alphabet equivalences `tm.Γ tm.k₀ ≃ Bool`, `tm.Γ tm.k₁ ≃ Bool`, a
  `time : Polynomial ℕ`, and a proof that on every input `a` the machine halts with output
  `eb (f a)` within `time.eval (ea a).length` steps.

Encodings (`BitstringEncoding.lean`): `ℕ` is encoded by `Computability.encodeNat`, i.e. its
little-endian binary expansion, so the input length is `Θ(log n)`. `List ℕ` is encoded as the
concatenation of self-delimiting blocks `delimit (bitEncode kᵢ)`, each of length
`2·|bitEncode kᵢ| + 1`, so the output length is `O(log n · log log n)`-ish and in any case
polynomial in the input length — no blow-up that could make the statement vacuously false.

So the formal statement is exactly: **there is a deterministic machine that, given `n` in binary,
outputs the multiset (as a sorted-by-construction list) of prime factors of `n` in time bounded by
a fixed polynomial in `log n`** — i.e. integer factorization is solvable in polynomial time on a
deterministic classical machine.

## Faithfulness check

I looked for the usual formalization flaws and found none:

- Edge cases: `Nat.primeFactorsList 0 = []` and `Nat.primeFactorsList 1 = []`; these are single
  inputs and cannot make the statement trivially true or false (the machine must still be correct
  on all other inputs).
- The time bound is a genuine `Polynomial ℕ` evaluated at the *input* length (binary length), not
  at `n`. There is no unary-encoding loophole, which would otherwise trivialize the problem
  (trial division is polynomial in `n`, so a unary input encoding would make this provable).
- The model is Mathlib's `FinTM2` (finitely many stacks over a finite alphabet, unit-cost
  push/pop/branch). Multi-stack machines of this kind simulate and are simulated by multitape
  Turing machines with polynomial overhead, so the class of functions satisfying
  `IsPolyTime` is the standard FP, and the statement captures the intended problem. (This
  equivalence is standard but is itself not formalized in Mathlib; it only affects how one would
  *interpret* the statement, not its truth as stated.)
- The alphabet equivalences are to `Bool` exactly (not to some larger type), so no cheating via a
  huge alphabet; and in any case a larger finite alphabet changes running time only by a constant
  factor.

Conclusion: a faithful formalization of the integer-factorization problem. No misformalization
finding.

## Prior art searched

- `cloud/prior.py --name PolyTime.isPolyTime_primeFactorsList`: the only pull requests touching
  this file in google-deepmind/formal-conjectures are mechanical refactors (PR 7494 "chore: import
  FormalConjecturesForMathlib modules per problem file", PR 5170 "flat dir structure"). The
  GitHub issue/PR search was over its rate limit at the time and did **not** run; Zenodo and the
  Palomar registry are blocked on this machine and were **not** searched.
- WebSearch for a 2026 deterministic polynomial-time factoring algorithm: the Wikipedia article on
  integer factorization and recent papers still describe the problem as open; the best known
  deterministic bounds are sub-exponential (Strassen `O(N^{1/4+ε})`, Harvey `O(N^{1/5} log^{16/5} N)`).
  Two self-published claims ("A deterministic polynomial factorization algorithm" on
  Academia.edu/Zenodo; "Integer Factorization is in P", Optimization Online 2012) appear in search
  extracts with no sign of peer review; I could not open either (Zenodo blocked). One 2026 arXiv
  preprint on "rational base descent" appears, per the extract, to handle only structured
  semiprimes with parameters given in advance, which would not settle the general problem.
  **These were seen only as search extracts, not read.**

## Status

No progress. This is one of the headline open problems of computational complexity: a proof would
be a polynomial-time factoring algorithm (breaking RSA), and a disproof would be an unconditional
super-polynomial lower bound for an NP∩coNP problem, which would imply P ≠ NP. Tractability 0.

Nothing in the formal statement offers a shortcut, and there is no finite search or edge case to
exploit. Recommended next step: none — this file should be left alone by the swarm.
