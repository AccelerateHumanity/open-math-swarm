# Arxiv/2312.06629/IteratedPrimeMaps.lean: loops_unbounded, every_period_occurs

Verdict for both statements: **no_progress**. Neither is resolved. Below are verified computations that go beyond the paper's data, and a structural explanation of why both statements are hard.

## Formal statements
`phi k x = if x.Prime then x + k else x.primeFactors.sup id`. Note that phi k 0 = phi k 1 = 0.

`loops k` is the set of orbit sets `Set.range (fun n => (phi k)^[n] x)` over periodic points `x ≥ 2`.

- `loops_unbounded : ∀ m, ∃ k, 0 < k ∧ (m : ℕ∞) < (loops k).encard`
- `every_period_occurs : ∀ l ≥ 2, ∃ p prime, ∃ k > 0, ∃ n, minimalPeriod (phi k) ((phi k)^[n] p) = l`

**Faithfulness.** An orbit from any x ≥ 2 stays ≥ 2: a prime maps to p + k ≥ 3, and a composite maps to a prime. A non-periodic point has minimalPeriod 0, so l ≥ 2 forces an actual cycle. Both statements match the paper's open issues (1) and (2) in Section 3. I found no formalization flaw.

## Prior art
- I read the paper (arXiv 2312.06629v1, local text). Both statements are posed there as open issues. Web search shows the paper appeared in Experimental Mathematics (DOI 10.1080/10586458.2023.2294184).
- Issue 10044 and PR 10045 of formal-conjectures only add the file.
- Two web searches found no resolution.
- prior.py: the GitHub searches hit rate limits. Zenodo, Palomar and Semantic Scholar are blocked here, so those sources were **not searched**.

## Structural facts (checked by hand)
1. **2-cycles.** {q, q+k} is a loop iff q | k and k + q is q-smooth.
   - If q | k and r | k with r ≠ q, then r ∤ k + q. So k + q = q^e · (primes < q that do not divide k).
2. **Rigidity.** Let a cycle contain primes q_1, ..., q_s. Each step is either x → x + k or x → x / c with c smooth. So the cycle equations are linear and homogeneous in (q_1, ..., q_s, k), and every q_i is a fixed rational multiple of k.
   - If two of the q_i are distinct primes with a fixed ratio a/b in lowest terms, they must equal a and b. So any cycle with two distinct primes is unique given its pattern of steps and multipliers, k included.
   - In particular, Dickson/Schinzel-type conjectures, which need a free parameter, do not directly give either statement.
3. **Example, one prime run plus one composite.** Take the cycle q, q+k, ..., q+(j-1)k (all prime), then q + jk = cq.
   - For j ≥ 2 this forces q = j and, by Das's Lemma 2.1, k = q^e − 1.
   - It also needs the AP q, q + k, ..., q + (q−1)k to consist of primes. That family is exponential in e, out of reach.

## Computation
Code: `scratch/Arxiv_2312_06629_IteratedPrimeMaps/loops.c` (C), `analyze.py`, `verify.py`.

For each k the program walks from every prime p ≤ B(k) and records each new cycle with its length and smallest prime.
- For k ≤ 3000 I used B = k²/2 + 3. By Das's Theorem 2.7 (and the separate handling of p = 2), this finds every loop.
- For 3000 < k ≤ 20000 I used B = 2k^{1.5}, which is larger than the bound k√(k/2) in Remark 2.8. Since I did not check that remark, the counts in this range are only proven **lower bounds**.

Sanity checks against the paper: the first k with a loop of period 49 is 1428, and the maximum of 14 loops for k ≤ 5000 is attained at k = 4479. Both agree with the paper.

**New data, verified independently with sympy by iterating phi from the stated prime.** Each entry is l:k:p, meaning the orbit of the prime p under phi_k is a cycle of exact length l:

2:2:2 3:1:2 4:2:3 5:5:2 6:4:3 7:9:2 8:12:7 9:10:3 10:6:5 11:28:5 12:34:3 13:48:13 14:18:5 15:27:2 16:97:3 17:76:7 18:42:11 19:74:3 20:102:5 21:62:3 22:75:7 23:57:2 24:109:2 25:58:3 26:70:19 27:81:2 28:30:7 29:390:11 30:66:7 31:99:2 32:148:5 33:638:7 34:288:11 35:534:13 36:290:7 37:366:11 38:525:13 39:951:2 40:555:11 41:568:5 42:420:29 43:1132:11 44:110:7 45:804:11 46:855:7 47:520:11 48:696:17 49:1428:23 50:1166:13 51:642:17 52:805:11 53:1122:19 54:1106:5 55:588:5 56:892:7 57:1736:23 58:1482:7 59:1292:7 60:798:11 61:2966:13 62:1986:13 63:3400:13 64:1377:7 65:1356:11 66:3168:19 67:726:17 68:1442:5 69:3810:53 70:3105:7 71:3884:11 72:894:11 73:5090:7 74:4459:3 75:2616:11 76:2541:5 77:4026:47 78:2275:11 79:4242:19 80:3140:11 81:2240:19 82:2925:7 83:6420:19 84:3016:7 85:1116:7 86:3355:3 87:6942:41 88:6055:19 89:4410:17 90:7190:17 91:6960:37 92:9231:7 93:17214:29 94:6069:13 95:10254:17 96:11592:17 97:8338:7 98:13065:19 99:14684:31 100:7196:17 101:9100:19 102:16065:29 103:9110:7 104:14126:13 105:8968:7 106:8160:41 107:11004:19 108:12579:23 109:9872:11 110:14919:7 111:12150:29 112:6498:17 113:13390:31 114:11628:41

So every l in 2..114 occurs. For l ≤ 62 the listed k is the smallest such k (exhaustive search). For larger l it is the smallest k ≤ 20000 under the B = 2k^{1.5} search.

The first periods missing for k ≤ 20000 are 115, 116, 120, 121, .... The largest period seen is 170 (k = 16881).

**Loop-count records** (k at which a new maximum is first reached): 1@1, 2@2, 3@6, 4@15, 5@51, 6@105, 7@159, 8@715, 13@1365, 14@4479, 15@6335, 16@7370, 17@12095, 20@14399, 23@17919.

The 14, 20 and 23 loops at k = 4479, 14399 and 17919 were confirmed as distinct cycles with sympy. The 23 loops at k = 17919 = 3·7·853 have lengths 6, 8, 6, 6, 28, 6, 6, 4, 4, 6, 4, 6, 6, 10, 10, 8, 2, 6, 10, 10, 10, 8, 8.

## What remains
Both statements need infinitely many independent rigid arithmetic coincidences (fact 2). No current method seems to give them. A finite list of witnesses proves neither ∀-statement, so I wrote no Lean proof. Each table entry could be proved in Lean by `decide` or `norm_num` if wanted.
