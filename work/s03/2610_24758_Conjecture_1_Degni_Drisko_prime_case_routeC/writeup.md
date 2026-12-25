# Degni-Drisko conjecture, prime case (arXiv:2610.24758, Conjecture 1): already solved

**Verdict: already_solved**, by a public, unrefereed, AI-assisted manuscript with a Lean 4 development. No new theorem here.
Route A found this repository first; this note checks the match at the source and adds an independent numerical test.

## Statement
For every prime n, let D_n be the nonconstant binary necklaces of length n, ordered by the binary reflected Gray
code rank of their least-rank rotation. Consecutive necklaces of D_n have representatives at Hamming distance one.
(The scout's wording agrees with the paper.)

## Who settled it
github.com/emzeay/degni-drisko-conjecture, commit 552531811e549974f0018d9048b37df5209f8b1c (5 Dec 2026), `proof.pdf`
and Lean 4.36.0 sources, claims Degni-Drisko Conjecture 3.12 at every length with no hypothesis. It supersedes
the same author's degni-drisko-odd-primes, whose README is said there to assume two results of Tiozzo.

`GrayNecklaces.SingleTrack.ddProperty (p) [NeZero p] : p.Prime -> Odd p -> DDProperty p` has the wording of
Conjecture 1 for odd primes. I read its definitions (`rank`, `IsFirstOcc`, `NecklaceAdj`, `DDProperty`):
rank is built from prefix parities, most significant first; a first occurrence is nonconstant and of least rank among
its rotations; first occurrences with none strictly between them are adjacent. For n = 2 there is one nonconstant
necklace and nothing to prove.

## The structure of the argument
Put M = 2^p - 1. A leader is an odd s >= 1 with s <= min(x, M-x) for every x = 2^i s mod M.
1. First occurrences have ranks 2s-1 and 2s, s a leader. Ranks 2s-1, 2s are consecutive in the Gray code.
2. For consecutive leaders s < t, the Gray words g(2s), g(2t-1) differ by g(2s xor (2t-1)) = g(2(s xor (t-1)) + 1).
   This is a single bit if s xor (t-1) is a block of low ones.
3. Reflection theorem (their Theorem 6.1, the hard step): s + t = 2m, m the integer in (s,t) divisible by the
   largest power of 2. Then s and t-1 agree above the lowest set bit of m and are complementary at and below it, which gives 2.

## What was checked, and what was not
- Read: the source paper, the Lean definitions and final theorem statements, and part of `proof.pdf` (Sections 6-9 and much
  of Section 10). This was reading, not refereeing; I certify no step of the proof.
- A text search of the Lean sources for sorry, admit, axiom, native_decide and metaprogramming keywords found nothing relevant.
- **The Lean project was NOT compiled here** (third-party code is not run). The axiom report
  (propext, Classical.choice, Quot.sound) is the author's.
- `reflect.cpp`, written from the definitions, output in `reflect.log`:
  - primes 3 to 31: the number of leaders is (2^p-2)/(2p), and steps 2 and 3 have no failure (34,636,833 leaders at p = 31);
  - primes 3 to 23: brute force confirms step 1 and the adjacency itself.
  This stays inside the range n <= 47 where the conjecture was already verified; it tests the proof's key lemma, not new cases.
- Not opened: the 2007 paper of Degni and Drisko; Zenodo, Semantic Scholar and the Palomar registry are blocked here.
  One GitHub issue search hit a rate limit. One web search showed no other proof and no counterexample.

## References
- C. Dzoba, Optimal single-track Gray codes from Gray-ordered necklaces, arXiv:2610.24758.
- C. Degni, A. A. Drisko, Gray-ordered binary necklaces, Electron. J. Combin. 14 (2007), R7 (not opened).
- https://github.com/emzeay/degni-drisko-conjecture
- https://github.com/emzeay/degni-drisko-odd-primes
