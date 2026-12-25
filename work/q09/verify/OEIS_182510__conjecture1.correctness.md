# OEIS A182510 conjecture1, correctness check: NOT REFUTED (partial result; conjecture still open)

**Statement.** Read in `/root/lab/fc/FormalConjectures/OEIS/182510.lean`. The recurrence and `ncard = 8` match the write-up;
ncard of an infinite set is 0, so finiteness is indeed implied.

**Computation, own code** (`scratch/verify/OEIS_182510/z.c`, overflow-trapped subtraction). For n <= 10^11 the zeros are exactly
0, 6, 11, 23, 36, 42, 48, 54; no overflow; max |a(n)| = 528506592734367359 at n = 85900951688, equal to the claimed value.
Python big integers (`p.py`) give the same zeros for n <= 3*2^20+9.

**Period theorem, checked by hand.**
- k=1: the word mod 2 is 011100, and the state repeats at index 6; no period 1, 2 or 3. Correct.
- Step: n -> n+3*2^k flips bit k of n and no lower bit; a(n-1) changes by 2^k v(n-1) mod 2^(k+1), which flips bit k iff v(n-1)=1.
  So v(n)=v(n-1)+v(n-2)+1 mod 2. Correct.
- v has period 3 and 3 | T, so v(n+T)=v(n) and 2T is a period; v is not identically 0, so T is not. The least period p satisfies T | p | 2T. Correct.
- Lifting and obstruction corollaries follow.
Numerically: least period 3*2^k confirmed for k <= 17, the v recurrence for k <= 14 (n < 12*2^k), and
2^k | a(n+T_k)-a(n), n=0,1,2, for k <= 34. Their k = 18 state check was not repeated.

**Remarks, not flaws.** The obstruction concerns one congruence mod 2^k; it says nothing on other methods. The n^1.5 growth and N^(-1/2)
are labelled heuristics; the maxima by decade are consistent with n^1.5 up to a varying factor.
The theorem does not advance finiteness of the zeros.
Issue 6568 was closed by commit 2c600810 (#6601), whose diff to this file changes conjecture2 only.

**Sources.** oeis.org/A182510 seen only as a search extract (states the conjecture, no resolution). arXiv 2608.11941 and 2607.24832:
text searched for "182510", no hit; not read in full. GitHub issue search was rate-limited, so issue 6568 was not read. Zenodo and Palomar unreachable.
The sources I could reach show no earlier resolution.
