# Degni-Drisko conjecture, prime case (arXiv:2610.24758, Conjecture 1): already solved

**Verdict: already_solved** (a public, unrefereed, AI-assisted manuscript with a Lean 4 proof; no new mathematics here).

## Statement
For prime n, let D_n be the nonconstant necklaces of length n ordered by the binary reflected Gray code
rank of their least-rank rotations. Consecutive necklaces of D_n have representatives at Hamming distance one.

## Who settled it
1. github.com/emzeay/degni-drisko-odd-primes, commit 14e31e7 (25 Nov 2026): the odd-prime case, conditional
   on two statements from work of Tiozzo.
2. github.com/emzeay/degni-drisko-conjecture, commit 552531811e549974f0018d9048b37df5209f8b1c (5 Dec 2026):
   Degni-Drisko Conjecture 3.12 at every length, stated to need no external hypothesis. `proof.pdf` plus Lean 4.36.0.
   Relevant declarations: `GrayNecklaces.conjecture312`, `GrayNecklaces.oddPrimeDegniDrisko`, and
   `GrayNecklaces.SingleTrack.ddProperty (p) [NeZero p] : p.Prime -> Odd p -> DDProperty p`.
3. github.com/sparklesviii23/solved-conjectures, results/combinatorics/degni-drisko (manuscript dated 28 Nov 2026,
   issue 15): a written all-length argument using item 1 and Tiozzo's theorem; only parts are in Lean.

## Does it prove this statement?
Yes, by comparison of definitions. Degni and Drisko use the reverse Gray order (greatest-rank representatives), while
Conjecture 1 uses least-rank ones; these are not literally the same list. `ddProperty` covers the least-rank form:
- `rank`: the integer whose digits are the prefix parities, most significant first (rk);
- `IsFirstOcc`: nonconstant and of least rank among all rotations;
- `NecklaceAdj u v`: some rotation of v is at Hamming distance 1 from u;
- `DDProperty n`: first occurrences with no first occurrence strictly between them in rank are adjacent.

This is Conjecture 1 word for word, for odd primes. For n = 2 there is one nonconstant necklace and nothing to prove.

## What was and was not checked
- Read: the source paper, both Lean statement files, the final theorems, and the opening of proof.pdf. The rest
  of the proof was not refereed line by line.
- A text search of the Lean sources of item 2 found no sorry, axiom, native_decide, or metaprogramming.
- The Lean project was NOT compiled here (we do not run third-party code). The authors report axioms propext,
  Classical.choice, Quot.sound only. Compiling it is the remaining check.
- The text of GitHub issue 15 could not be opened; the repository's files were read instead.
- `check_small.py` tests the statement from the definitions: no failure for n = 2, 3, 5, 7, 11, 13, 17; and it finds
  the known failures at n = 9 (1) and n = 15 (4). No search beyond the paper's range was run, since the question is settled.

## References
- C. Degni, A. A. Drisko, Gray-ordered binary necklaces, Electron. J. Combin. 14 (2007), R7 (not opened; quoted via the above).
- C. Dzoba, Optimal single-track Gray codes from Gray-ordered necklaces, arXiv:2610.24758.
- The three repositories above.
