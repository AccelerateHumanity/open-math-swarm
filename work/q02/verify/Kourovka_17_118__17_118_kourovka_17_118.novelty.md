# Kourovka 17.118, literature check of the partial claim

**Verdict: not refuted, but largely anticipated.** I found no false step and no conflict with a known theorem.
Parts (1), (3) and (4) overlap public work of 18-21 December 2026, and for p = 3 that work states a sharper result.
The write-up must cite it before being used.

## Earlier public work the write-up misses

lean4human/L4H-20261218-052553-C4E3-CharacteristicPrimeExponentIndexBound, issue #2, "Lean verifies the sharp index
bounds for p = 2 and the odd-prime class-two case" (opened 18 Dec 2026, comments to 21 Dec 2026).
https://github.com/lean4human/L4H-20261218-052553-C4E3-CharacteristicPrimeExponentIndexBound/issues/2
Read only through WebFetch, which returned paraphrases, not the verbatim text; I did not check its proofs or Lean files.

- Opening post: sharp bound 4 for p = 2 (said to be Lean-checked). Same as f(2) = 4 in (4).
- Comment by wanghuan-520: the optimal bound for p = 3 is 27; lower bound p^p for every p. Same as (3), and sharper than "27 or 81" in (4).
- Comments by AlyciaBHZ: exact obstruction criterion (surjections P -> F_p^r such that g^p = 1 whenever a coordinate
  vanishes), equivalent in substance to (1); if the optimal bound is finite it is p^D with D >= p and D = 1 mod (p-1);
  a bound in terms of p and the derived length of the intersection of the images of H.
- The thread also leaves the general case p >= 5 open. The paraphrases show no link to the Hughes index problem, so for
  (2) I found no earlier source in what I could reach. This is not a claim that (2) is new.

## f(3) = 27: own argument, consistent with the claim

The write-up gives d(3) in {3,4}. Suppose d(3) = 4. Use the 4-generator group P of the write-up and pass to a quotient minimal
subject to not having exponent 3. All cubes then lie in a central subgroup Z of order 3, P/Z has exponent 3, hence class <= 3, and
P has class <= 4. Write g^3 = z^f(g).
- For k in P', f(gk) - f(g) comes from [k,g,g], which is quadratic in the coordinates of g and vanishes when any
  coordinate is 0, so it is 0. Hence f depends only on g mod Phi(P).
- For g = x_1^t1...x_4^t4, collection leaves only weight-4 commutators involving all x_i, so f = c t1 t2 t3 t4, which is even.
- But f(g^-1) = -f(g), so f is odd, and c = 0: a contradiction.
So d(3) = 3 and the least f(3) is 27. "27 or 81" is true but not optimal.

## Cited sources

- Kourovka Notebook, arXiv 1401.0300v51: opened. 17.118 has no solution or comment. v52, cited in the Lean file, not seen.
- 21.1(b) in the same file: it takes a bound on |G:H_n(G)| as a *hypothesis* and asks about c_n. The write-up's sentence that
  "the same boundedness question appears in 21.1(b)" is imprecise. No proof depends on it.
- Problem 8.85 (Khukhro) asks for a finite p-group with nontrivial Hughes subgroup of index p^3; it is listed in the same file.
- arXiv 2012.13886, Remark 1.5: opened; it says the bound is "widely open for all p >= 5", as claimed.
- Straus-Szekeres, Proc. AMS 9 (1958) 157-158: not opened (ams.org unreachable). arXiv 1809.07564 (opened) says they answered
  Hughes's conjecture affirmatively for p = 3; a search extract of another paper quotes "|H : H_3(H)| = 3". The use made of it is right.
- Khukhro-Makarenko type theorems: arXiv 1309.0571 and 0805.2747 searched for "exponent" only; no hit on this problem.
  Search extracts state the theorem for multilinear commutator identities, which x^p = 1 is not.
- Havas and Vaughan-Lee, On counterexamples to the Hughes conjecture (search extracts only): examples of index p^2. No conflict with (2).

## Proofs

Read by hand: the proofs of (1), (2), (3) and p = 2 in (4) hold, given the cited p = 3 theorem. Not Lean-checked, no computation run.

## Not reachable

Zenodo, Palomar, ams.org. The GitHub issue search API was rate limited, so other issues may exist. The formal-conjectures
PR #10760 (via WebFetch) mentions no solution or partial result.
