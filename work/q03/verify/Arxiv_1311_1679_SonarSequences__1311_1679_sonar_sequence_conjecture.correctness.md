# Referee report (correctness): `Arxiv.«1311.1679».sonar_sequence_conjecture`, partial claim

Verdict: **not refuted**. The partial results hold. The target itself stays open, as the claim says.

## Formal statement
Read in the Lean file. `IsSonarSequence` says that at each positive lag the integer differences are pairwise distinct, for `f : Fin m → Fin m`. With the prefix lemma this is G(m) >= m. It matches equation (1) and Problem 1 of the paper (text read via paper.py).

## (A) Families, re-derived by hand
- Family 2 (length and alphabet p+3). For p not dividing h, equal differences give x' = x+p, since x'-x <= p+2-h < 2p (true for p >= 3), so h <= 2.
  - The only cases are (h,x) = (1,-1), (1,0), (2,-1). The lift discrepancies are -1, 2, 1, all nonzero.
  - If p | h then h = p (p+2 < 2p), and the differences are 0, -p, p. Values fit in [0, p+2]. Correct.
- Family 1 (p+2). The only cases are (h,x) = (1,0), with discrepancy 1, and lag p, with differences 0, p. Correct.
- p×p and (p+1)×(p+1) from i^2 mod p: correct.
- Upper limit for 0/1 lifts: lag-p differences lie in {-p,0,p}, so there are at most 3 lag-p pairs and the length is at most p+3. Correct. Also exhaustively confirmed that no lift of length p+4 exists for p = 3, 5, 7.
- Own code: all three families pass the definition for every odd prime p <= 419.

## (B) Data
- Own checker (`scratch/verify/sonar_chk.py`): all 890 lines of `cert890.txt` have length m and values in [0, m-1], satisfy the definition, and cover exactly m = 1..890. The tag counts 2/542/345/1 match.
- Window criterion (p > m, p-m consecutive missed residues): correct, since the differences are distinct mod p and the cyclic shift preserves this.
- m = 891, own search (`sonar_win.c`) over all a, t and all primes 907..997: no hit. The best run at p = 907 is 14 and 16 is needed, as claimed.
- No column can be appended to the 890 sequence or to its reversal: confirmed.
- Window failures with a <= 20 at m = 892, 1073, 1133, 1263-1264, 1331-1349: confirmed for primes up to about m+120.

## Caveats (not refutations)
- "First uncovered m is 891" is relative to the methods tried. It is not evidence that G(891) < 891. Trimmed Bose, Ruzsa, Welch, Golomb or shift arrays were not searched systematically for m = 891, by them or by me.
- (B) is a finite check and (A) covers only m within 3 above an odd prime. Neither proves the Lean target.
- The page range given for the 2022 IEEE Access paper (1132-1137) looks wrong: one search summary gives 3343-3350 (DOI 10.1109/ACCESS.2021.3139564). I could not open the record to settle it. It affects no result.
- The 1992 bounds quoted in the write-up match the abstract as shown in a search extract.

## Sources
Read: Lean file, write-up, the certificate and part of the claimant's scripts, arXiv:1311.1679 (relevant parts). Search extracts only: the 1992, 1993 and 2022 papers. Not opened: their full texts. I did no systematic novelty search (outside this lens).
