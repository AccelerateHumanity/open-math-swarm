# Counterexample to Conjecture 6.5 of arXiv:2404.10870 (speed under nonamenable quotients)

**Source.** M. Kassabov, I. Pak, *Monotone parameters on Cayley graphs of finitely generated groups*,
arXiv:2404.10870v2, Section 6.2, Conjecture 6.5.

**Definitions.** `S` is a finite ordered symmetric generating tuple of `G`, `x_n` is simple random walk on
`Cay(G,S)` from `e`, `|z|` is the word length for `S`, and `sigma(G,S) = lim E|x_n| / n`.

**Statement as printed.** "Let G = <S> and let N be a finitely generated normal subgroup of G. Suppose N is
nonamenable, and let S' be the projection of S onto G/N. Then sigma(G,S) < sigma(G/N,S')."

**Misprint.** Proposition 6.4 of the paper says that speed is increasing, i.e. `sigma(G/N,S') <= sigma(G,S)`, and
the conjecture is introduced as the analogue of Lemma 1.8, `h(G,S) > h(G/N,S')`. The intended conclusion is
therefore `sigma(G/N,S') < sigma(G,S)`.

**Verdict.** False. In the example below the two speeds are equal, so both versions fail.

## The example

Let `F` be free on `x, y`, let `A = {x, x^-1, y, y^-1}`, and write `|u|` for reduced length in `F`. Put

- `S = A x A` in `F x F`: 16 distinct elements, symmetric, not containing the identity;
- `G = {(u,v) : |u| = |v| mod 2}`, a subgroup because `|u| mod 2` is a homomorphism;
- `N = {(u,1) : |u| even}`, the kernel of the projection `(u,v) -> v` from `G` to `F`.

**N satisfies the hypotheses.** It is normal. It is isomorphic to the index 2 subgroup of even words of `F`, so it
is finitely generated (free of rank 3) and nonamenable.

**Word length: `|(u,v)|_S = max(|u|,|v|)`; in particular S generates G.** A path of length `m` in `S` gives words
of length `m` for `u` and for `v`, so `m >= max(|u|,|v|)`. Conversely let `m = max(|u|,|v|)`. The shorter reduced
word differs from `m` by an even number, so letters `t t^-1` can be added to reach length exactly `m`. Reading
the two words of length `m` in parallel is a path of `m` steps from the identity to `(u,v)`.

**The quotient.** `G/N = F` (the projection is onto, since any `v` is paired with some `u` of the same parity).
`S'` is `A` with every letter repeated 4 times, so the word length is `|v|` and the walk is simple random walk on
the 4-regular tree. If `S'` is read as a set instead of a tuple, nothing changes.

**Second moment bound.** Let `D_n` be the distance from the root of simple random walk on the 4-regular tree.
Then `E (D_n - n/2)^2 <= 3n/4`. Put `M_n = D_n - n/2`. If `D_n > 0`, the increment of `M` is `+1/2` with
probability 3/4 and `-3/2` with probability 1/4: mean 0, second moment 3/4. If `D_n = 0`, the increment is `1/2`
and `M_n = -n/2`, so the cross term `2 M_n (M_{n+1} - M_n)` equals `-n/2 <= 0` and the second moment is 1/4. Hence
`E M_{n+1}^2 <= E M_n^2 + 3/4`. By Cauchy-Schwarz `E|D_n - n/2| <= sqrt(n)`.

**Both speeds are 1/2.** Let `x_n = (u_n, v_n)` be the walk on `G`. The letters of a uniform element of `A x A` are
uniform, so each of `|u_n|`, `|v_n|` is distributed as `D_n`. For the quotient, `E|v_n|/n -> 1/2`. For `G`,

`| max(|u_n|,|v_n|) - n/2 | <= | |u_n| - n/2 | + | |v_n| - n/2 |`,

so `| E|x_n|_S / n - 1/2 | <= 2/sqrt(n) -> 0`. Therefore `sigma(G,S) = sigma(G/N,S') = 1/2`. QED

## What this does and does not say

- The conjecture fails as stated. Proposition 6.6 of the paper derives continuum many values of the speed *from*
  the conjecture; that derivation no longer applies. Whether the conclusion of Proposition 6.6 holds is
  not settled here.
- The mechanism is that the word metric of `A x A` is a maximum, so a second coordinate escaping at the same linear
  rate adds only `O(sqrt n)` to the distance. We make no claim about which extra hypotheses would save the conjecture.

## Verification

- `solution.lean`: `theorem solution : ¬ Statement` (intended inequality), accepted by the project's checker,
  id `own_arXiv_2404_10870_Conjecture_6_5_31afc51c`, axioms `propext`, `Classical.choice`, `Quot.sound`. The same file proves
  `printed_version_false` (the printed inequality), `speed_spec` (the limit defining the speed exists for every tuple with at least one
  entry) and `counterexample` (all properties of the example, generators pairwise distinct, both speeds 1/2).
  Mathlib has no definition of an amenable group; the file uses a finitely additive left-invariant probability
  measure on all subsets.
- `check.py`: breadth-first search confirms `|g| = max(|u|,|v|)` on the ball of radius 4 (16241 elements), and exact
  rational arithmetic confirms the bound `3n/4` for `n <= 400`. Values of `E|x_n|/n` at `n = 400`: 0.5019 in `G/N`,
  0.5262 in `G`.

## Prior art

Searched: the project's lookup (GitHub and local copies of public trackers) and several web searches on the content,
the title and the authors. Nothing found that settles the conjecture. Only search extracts of the later drafts
on I. Pak's page were seen; they were not opened. Not reachable: Zenodo, the Palomar registry, Semantic Scholar (so papers citing the source
were not checked).

## References

- M. Kassabov, I. Pak, arXiv:2404.10870v2 (read: introduction, Section 2, Sections 6.2-6.4, Section 7.8).
- V. Kaimanovich [Kai02, Thm 2], as quoted in Lemma 1.8 of that paper (not read directly).
