# External-claim referee: Hall.weak_hall_conjecture (FormalConjectures/Wikipedia/Hall.lean)

## Target
`theorem weak_hall_conjecture (ε : ℝ) (hε : ε > 0) : HallConjectureExp (2⁻¹ - ε)`, where
`HallIneq C e := ∀ x y : ℤ, y^2 ≠ x^3 → |y^2 - x^3| > C * (|x| : ℝ)^e` and
`HallConjectureExp e := ∃ C > 0, HallIneq C e`. For ε ≥ 1/2 the statement is trivial. For 0 < ε < 1/2 it is the weak Hall conjecture over all signs and with no coprimality condition.

## The claim
- FC PR 11141 (commit 5be092623, Baris Ari, 2026-12-22, not merged) only changes the tag to `research solved` and links PALOMAR-2026-12-19-000152. It contains no proof.
- FC PR 10607 (commit 26145ec5d, synsis) adds `weak_hall_conjecture.variants.of_abc`. That variant takes abc as an explicit hypothesis `habc`, so it is conditional and does not settle the target.
- A public data mirror (dsj1984/whatssettled-data, palomar ndjson, which I downloaded and read) has the Palomar record for PALOMAR-2026-12-19-000152:
  - title: "The weak Hall conjecture for integer squares and cubes"
  - author: Sigurd Høystad
  - repository: saasom/weak-hall-conjecture, commit a79b8ec24f73dcbcb67d9abf15d80d30d1514bd4
  - theorem_names: [Hall.weak_hall_conjecture]
  - status: registered, trust: high
- I could not open the Palomar registry itself, because it is blocked here.

## What I read (cloned to /root/lab/repos/weak-hall-conjecture at a79b8ec)
- **WeakHall/Challenge.lean.** `HallIneq`, `HallConjectureExp` and `weak_hall_conjecture` are character-identical to the FC file, apart from docstrings. The FC library is not imported, so the definitions are copied. There is no extra hypothesis and no weakened definition. The only `sorry` is the intended Challenge placeholder.
- **comparator.json.** The Comparator target is Hall.weak_hall_conjecture. Permitted axioms are propext, Classical.choice and Quot.sound.
- **WeakHall/Solution.lean (535 lines).** It has no sorry, no axiom, no native_decide and no implemented_by. The proof runs as follows:
  1. It specializes the dependency `EffectiveGranville.effective_granville_additive` to the binary form XY(X−Y). This gives an explicit abc bound `c ≤ K(δ) rad(abc)^(1+δ)`.
  2. It reduces signed, non-coprime (x, y) by d = gcd(|x|^3, y^2). Then it uses rad(|abc|) ≤ |x||y||c| ≤ M^{5/6} D/d to get D ≥ B·M^{1/6−δ}.
  3. With δ = ε/3 and C = B/2 it reaches the strict inequality. The case x = 0 and the case ε ≥ 1/2 are handled separately, and correctly with respect to Real.rpow (0^0 = 1, 0^e = 0 for e ≠ 0).
  This is the classical abc ⇒ weak Hall reduction (Elkies; Laniewski–Müller arXiv:2609.35252, Remark 4.2, which I read in full). It is mathematically sound.
- **Dependency saasom/effective-granville-ridout-roth @ c9639a7.** I cloned it to /root/lab/repos and grepped the 621 .lean files. The only `sorry`s are the five Challenge placeholders. It has no `axiom` declarations, no native_decide and no implemented_by. Two `opaque` definitions have witnesses; they are not axioms. It carries a Lean 4.35.0 port of OpenAI's `lean/OAI` development (rev 0a7d702b) and is itself registered as PALOMAR-2026-12-15-000053.
- **OpenAI openai/math @ 0a7d702: lean/OAI/NumberTheory/ABC/Main.lean (read).** It proves `abc.variants.lt_constant_mul` with no hypothesis, via `Rational.reduction finite_obstruction`.
- **Independent routes, partly read.** Steven Kearney's standalone WeakHall.lean (47 lines) imports `OAI.NumberTheory.ABC.Main` and proves `weak_hall_conjecture` from it. Its `HallReduction` module was not read. A further route by M. V. Prizmic is cited but was not read.

## What rests only on search extracts (not read)
News reports (letsdatascience, pbxscience, xenospectrum) say:
- OpenAI posted a claimed abc proof on 11–12 Dec 2026, with Lean.
- Andrew Sutherland's independent checks passed the abc challenges that state the classical conjecture.
- One four-term variant failed Comparator.
- There has been no human peer review yet.

## Assessment
- **Statement.** It is exactly the FC target. There are no extra hypotheses (abc is not assumed), no new axioms, no sorry in the proof modules, and no changed definitions.
- **Proof idea.** The top-level reduction is the standard one and I checked it by reading. Everything deep rests on OpenAI's machine-checked but not yet human-refereed abc / Vojta development. Høystad's Granville layer is a further new result built on that development.
- **Not done.** I did not compile anything, so I did not run `#print axioms` or Comparator myself. The kernel-level trust comes from Palomar's registered/high-trust status (seen through a mirror) and from the reported independent Lean checks of the upstream abc proof.

## Verdict
solved_in_literature, with moderate confidence (about 0.7). There is a public, checkable Lean proof of exactly this statement with only standard axioms: Sigurd Høystad, saasom/weak-hall-conjecture @ a79b8ec, PALOMAR-2026-12-19-000152.

Caveat: the result is unconditional only because it rests on OpenAI's December 2026 Lean proof of abc. That proof is formally checked but has not been refereed by mathematicians. It should be re-checked with `lake build` plus `#print axioms` before PR 11141 is merged.
