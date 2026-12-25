# Conjecture 1 of arXiv:2610.24758 (Degni-Drisko, prime case), route B

**Verdict: already_solved.** A public, unrefereed, AI-assisted manuscript with a Lean 4 development proves it. No new theorem here.

## Statement
For prime n, let D_n be the nonconstant binary necklaces of length n, ordered by the binary reflected Gray code rank of their
least-rank rotations. Consecutive members of D_n have representatives at Hamming distance one. (The brief agrees with the paper.)

## Settlement
github.com/emzeay/degni-drisko-conjecture, commit 552531811e549974f0018d9048b37df5209f8b1c (5 Dec 2026), "The Degni-Drisko conjecture":
Conjecture 3.12 of Degni and Drisko at every length, with no external hypothesis.
`GrayNecklaces.SingleTrack.ddProperty (p) [NeZero p] : p.Prime -> Odd p -> DDProperty p` is the least-rank form above.
For n = 2 there is one nonconstant necklace, so nothing to prove.

An earlier repository of the same author (degni-drisko-odd-primes) assumed two results of Tiozzo; the later one says it does not.

## What was checked here
- The definitions behind `DDProperty` (rotation, prefix-parity rank, first occurrence, adjacency, consecutive) were read and
  compared with the paper: they agree. The theorem's only hypotheses are that p is prime and odd.
- A text search of the Lean sources found no sorry, axiom, native_decide, opaque, macro, elab or implemented_by.
- The key reduction was tested with an independent program, `check_leaders.py`. Put M = 2^p - 1; s is a leader if no signed
  double |2^i s| mod M is smaller than s.
  (A) The first occurrences have ranks 2s-1 and 2s, s a leader: confirmed for the primes 3 to 17.
  (B) For consecutive leaders s < t, s xor (t-1) = 2^e - 1 with e >= 1: no failure for the primes 3 to 23.
  (A) and (B) give the conjecture: ranks 2s-1, 2s are consecutive in the Gray code, and ranks 2s, 2t-1 have
  xor 2(2^e - 1) + 1 = 2^(e+1) - 1, so their Gray words differ in one bit.
  For composite n (A) fails, so (B) alone is not the adjacency statement there.

## What was not checked
- The Lean project was NOT compiled here, since third-party code is not run in this work. That it builds, with only the axioms
  propext, Classical.choice and Quot.sound, is the author's report.
- The manuscript's proof of (B) for all primes was not refereed; only its opening sections were read.
- The Degni-Drisko paper itself was not opened. Zenodo, Palomar, Semantic Scholar and part of the GitHub search were unavailable.
- Route A's folder reached the same verdict first; the repository was read again independently for this note.

## References
- C. Dzoba, Optimal single-track Gray codes from Gray-ordered necklaces, arXiv:2610.24758.
- C. Degni, A. A. Drisko, Gray-ordered binary necklaces, Electron. J. Combin. 14 (2007), R7.
- https://github.com/emzeay/degni-drisko-conjecture and https://github.com/emzeay/degni-drisko-odd-primes
