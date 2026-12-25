# Referee report (correctness lens): Erdos614.erdos_614

**Verdict.** Not refuted. The partial result (a), (b), (c) and all SAT data hold. One side figure about prior work is wrong (see Corrections).
The Lean target itself (all n, k) stays open; the claim says so.

## Checked by hand
- Lean statement: k <= induced degree of some v in s, |s| = k+2, i.e. at most one non-neighbour in s. Complement reformulation right.
  k=1 is Mantel, k=2 is ex(n,C_4). C(n,2)-F(n,k) = dk+C(d,2) right.
- (a), (b): correct; (b) needs k>=3 for the cycle.
- (c) Step 1: core loss <= (K-1)(n-|D|); hypergeometric mean > K/2 = 50 ln k; tail k^-16 against 2k vertices; z(2k+1-z)/2 >= zk/2 gives z<4K. OK.
- Step 2: missing pairs <= 2kK + 4K*k. OK.
- Step 3: |B|<24K, <k/10 non-great, >=k/3 great neighbours; |P| <= 336K+21; great vertices outside Z see >=3 of Z, those in Z >=2. Every size from |P| to q occurs. OK.
- Step 4: both cases right (j<=q gives size k+2; j>q contradicts maximality of A). OK.
- Step 5: Q simple because l=1 is excluded; cyclomatic number >=2 gives a cycle <= 2(N+1)/3 with N<=k+4K. The final counts for q<=k (slack k-2) and q=k+1
  (A a clique, l<=k-1, j between 3 and k+1) are right. n<=2k is used only for l<=k-1 and size bounds. OK.
- The reconstructed short argument for the PR condition is also valid.

## Recomputed (own code: scratch/verify/ref614.py)
Different encoding (totalizer, all-pairs lex order, minimum-degree reduction by induction on n); constructions brute-force checked separately.
- M(n,k)=F(n,k) for all 2<=k<=7, k+2<=n<=2k.
- M(2k+1,k)=F+1 for 2<=k<=6. (k=7, n=15 did not finish in the time limit; not claimed.)
UNSAT answers are trusted to CaDiCaL (same solver as the author); no certificates.

## Corrections required
1. "n up to about 1.28k" does not follow from the condition quoted in the write-up, dk+C(d,2)+C(c+1,2) <= (c+1)k with c=floor((k+2)/3).
   Asymptotically d/k -> sqrt(14/9)-1 = 0.2472, so the range is about 1.247k. (5/18 = 0.278 is what results if C(d,2) is dropped; 1.28 is right only near k=50.)
   This does not affect (a)-(c).
2. The novelty report in this folder says stronger public results exist (every k>=2). Not checked here; if so, (c) is an independent re-derivation.

## Could not open
PR 285936 and 273871 (GitHub search API rate limited, three attempts), so the quoted condition itself was not compared with the PR text. erdosproblems.com, [FRS97],
Goldbach entry, Zenodo and Palomar not consulted.
