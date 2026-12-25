# Arxiv/1311.1679/SonarSequences.lean — `Arxiv.«1311.1679».sonar_sequence_conjecture`

## Formal statement

```lean
def displacement {m n : ℕ} (f : Fin n → Fin m) (i j : Fin n) : ℤ × ℤ :=
  ((j.val : ℤ) - i.val, ((f j).val : ℤ) - (f i).val)
def IsSonarSequence {m n : ℕ} (f : Fin n → Fin m) : Prop :=
  ∀ i j k l : Fin n, i < j → k < l → displacement f i j = displacement f k l → i = k ∧ j = l
theorem sonar_sequence_conjecture (m : ℕ) (hm : 0 < m) : ∃ f : Fin m → Fin m, IsSonarSequence f
```

This is exactly "G(m) ≥ m for every m ≥ 1" (Ruiz–Trujillo–Caicedo, arXiv:1311.1679, Section 4, Problem 1). The formalization is faithful. Integer differences are used, there is no modular reduction, and symbols may repeat. I found no flaw.

## Prior art (what I could reach)
- The source paper (arXiv:1311.1679v1), read in full through paper.py. It states the problem as open.
- Search extracts only (full texts not opened):
  - Erdős–Graham–Ruzsa–Taylor, Combinatorica 12 (1992): n − C n^{11/20} < G(n) < n + 4 n^{2/3}, and G(n) > n + c log n loglog n infinitely often.
  - Moreno–Games–Taylor, IEEE Trans. IT 39 (1993): a catalogue of the best sonar sequences with up to 100 symbols.
  - Delgado Ordoñez–Martos Ojeda–Trujillo, IEEE Access 10 (2022): best sonar sequences for m ≤ 100.
- The FC issue #10301 (closed) and PR #10302 only formalized the problem.
- prior.py: GitHub search was rate-limited. Zenodo, Palomar and Semantic Scholar are blocked on this machine and were not searched.
- No resolution found.

## Results (partial, not a proof of the target)

### (A) Two explicit families, with complete proofs
Let p be an odd prime.

1. **(p+2)×(p+2).** g(i) = i² mod p for 0 ≤ i ≤ p, and g(p+1) = p+1. The values lie in [0, p+1].
2. **(p+3)×(p+3).** For 0 ≤ i ≤ p+2 put x = i−1 and g(i) = (x²+1) mod p. Then overwrite g(1) = p+1 (the residue there is 1) and g(p+2) = p+2 (the residue there is 2). The values lie in [0, p+2].

Together with the classical cases (i² mod p, giving p×p and (p+1)×(p+1)), this shows G(m) ≥ m whenever m − p ∈ {0,1,2,3} for some odd prime p.

**Proof of family 2** (family 1 is the same argument and simpler). Write the value at x as r(x) + p·ℓ(x), where:
- r(x) = (x²+1) mod p;
- ℓ(x) = 1 exactly for x ∈ {0, p+1}, and ℓ(x) = 0 otherwise.

Fix a lag h, with 1 ≤ h ≤ p+2. The difference at start x, for x ∈ [−1, p+1−h], is e(x) ≡ 2hx + h² (mod p). Suppose e(x) = e(x') with x < x'.

- **Case p ∤ h.** Since p is odd, 2h is invertible mod p, so x' ≡ x (mod p). Because 0 < x'−x ≤ p+2−h < 2p, we get x' = x+p and h ≤ 2. Then r(x+p) = r(x) and r(x+p+h) = r(x+h), so
  e(x') − e(x) = p·[(ℓ(x+p+h) − ℓ(x+p)) − (ℓ(x+h) − ℓ(x))].
  The bracket is:
  - (h=1, x=−1): 0 − 1;
  - (h=1, x=0): 1 − (−1);
  - (h=2, x=−1): 1 − 0.

  None of these is 0, so there is no collision.
- **Case p | h.** Then h = p. The three pairs x = −1, 0, 1 have e(x) = p(ℓ(x+p) − ℓ(x)) = 0, −p, p respectively. These are distinct.

Hence g is a sonar sequence. ∎

The same lag-p argument shows that a 0/1 lift of a quadratic mod p cannot go past length p+3. Covering longer prime gaps needs other ideas.

I also checked the families by computer: family 1 for every odd prime p < 700, and both families inside the certificate below.

### (B) Computer check: G(m) ≥ m for every 1 ≤ m ≤ 890
For each m ≤ 890 I produced an explicit m×m sequence. File: `/home/user/open-math-swarm/work/q03/scratch/Arxiv_1311_1679_SonarSequences/cert890.txt`, one line per m in the format "m tag: values". The sequences come from:
- m ≤ 2: trivial (2 sequences);
- the families above, m = p..p+3 (542 sequences);
- 345 "window" sequences. For a prime p > m, take a·x² mod p for x = t..t+m−1 and shift cyclically so that the values fit in [0, m−1]. This works whenever the value set misses p−m cyclically consecutive residues: the result is then modular sonar mod p, because p > m and 2ah is invertible. Examples: m = 33 uses 37 (17..20 are 4 consecutive non-residues mod 37); m = 117 uses p = 127, a = 31; m = 527 uses p = 541, a = 176;
- m = 528 from the Bose-based (q−1)×q construction (Thm 10 of the source paper) with q = 529 = 23², built in GF(23⁴).

Every sequence was checked against the definition by two independent checkers: `ver.c` (C) and `pyver.py` (Python, all pairs i<j). Result: all 890 pass, and every m in 1..890 is present.

**First m not covered by these methods: m = 891.**
- The primes are 887 and 907, a gap of 20.
- The lifts stop at 890, and greedily appending one more column to the 890 sequence is impossible.
- A search over all a and t for every prime p ∈ (891, 1000] fails: the longest avoidable run is 14 at p = 907, and 16 is needed.
- There is no prime power near 891, and Welch/Golomb Costas orders do not apply.
- With a ≤ 20 the window search also fails at m = 892, 1073, 1133, 1263–1264, 1331–1349 and others; this is only a partial search.

## Assessment
The general statement stays open: it needs constructions that bridge arbitrary prime gaps, and results (A) and (B) do not do that. The m ≤ 890 verification is evidence only. I do not know whether it, or the p+2/p+3 lifts, already appear in the literature (the 1993 and 2022 tables cover m ≤ 100). No Lean proof was attempted for the target. A Lean proof of the families in (A) is possible but would be long-ish.

Scripts are in `/home/user/open-math-swarm/work/q03/scratch/Arxiv_1311_1679_SonarSequences/`: gen2.c, win2.c, bose.py, ver.c, pyver.py, ext.c, ext2.py.
