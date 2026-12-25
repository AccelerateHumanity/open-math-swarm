# Referee report: Conjecture 7.3 of arXiv:2610.17267 (claimed disproof, a = 1939938, b = 5)

## Verdict
The mathematics holds: the counterexample is correct. It is **not new**, though. The conjecture had
already been disproved in public before this claim (see Prior art).

## Statement check
I compared the claim with the paper's text (`cloud/paper.py 2610.17267`). Section 3 defines g(a,b) as
the largest integer not of the form ax+by with x, y non-negative and relatively prime. Conjecture 7.3
reads "for all a, b >= 3 relatively prime ...". Neither has an a < b restriction (the set K with a < b
appears only in a later remark about Figure 6). The claim's statement matches the paper.

## Re-derivation
* c(1939938, 5) = 23 and gcd(a,5) = 1: recomputed.
* 148826202 is not representable for (a,5), and 895859370 is not representable for (a,23):
  recomputed by brute force (`referee/ref.cpp`, mode `s`). The same program also reproduces g(5,7) = 156.
* Lemma 1 (one bad residue class of t per prime p | n): checked, including the case p | b and the
  boundary cases x = 0 or y = 0. Then T >= j(n) is enough for n to be representable.
* T > n/(ab) - 1: checked. The write-up's intermediate floor expression is loose, but the inequality
  it needs is true, because T >= (floor(n/a) - x0 + 1)/b > n/(ab) - 1 + 1/b.
* The tail argument from Kanold's bound j(n) <= 2^omega(n) is correct: 1024ab < p11#, and
  p9...pr >= 2^r for r >= 11. Kanold's bound is the standard published result; I saw it only through
  citations, not the original paper.
* Finite range: my own C++ program, written independently of verify.cpp, checked every n in
  [148826203, 9932482561) for (a,5). Result: `bad=0`, and the largest index t needed was 19.
  So g(a,5) = 148826202 and g(a,23)/g(a,5) >= 6.0195 > 5.

## Prior art (the disproof is already known)
* the-omega-institute/trureturing issue #20244, "NEW: Jaffe primitive Frobenius successor ratio is at
  most five (arXiv:2610.17267v1, Conjecture 7.3)", dated 2026-10-22 and closed. I could not open the
  issue through the API (access refused). I read the repository files themselves:
  `Problems/jaffe-primitive-frobenius-successor-ratio.md` and
  `D5/S3/ArithUnits/JaffeSuccessorRatioRefutation.lean`. The Lean file contains no `sorry` and ends
  in `theorem result : ¬ fullClaim`; I did not compile it myself.
  Their counterexample is a = 87841397512641630, b = 7, with c(a,7) = 49. Their argument is a scaling
  lemma: if n is missing for (a,7), then 7n is missing for (a,49). That gives a ratio >= 7. I checked
  the lemma by hand, and checked the coprimality facts for their a in Python.
* A web search extract shows a PDF on isitsolved.com (iis-2611-00447), "Jaffe's Conjectures 7.2 and
  7.3 ...: 7.2 is true, 7.3 is false". Its counterexample is (770, 3): g(770,3) = 13090 and
  g(770,9) = 82110, a ratio of 6.27. I saw only the extract, not the PDF. As a quick check, a brute
  force up to a cutoff (not a proof; `referee/small.py`) gives the same two values.
* Sources I could not open: Zenodo, Palomar, Semantic Scholar (blocked), and the GitHub API for
  issue #20244. GitHub search was partly rate-limited.

## Minor points
* The tail proof uses Kanold's theorem, which I took from citations. The Lean draft has 2 `sorry`.
  The trureturing proof needs neither, and its counterexample is shorter.
