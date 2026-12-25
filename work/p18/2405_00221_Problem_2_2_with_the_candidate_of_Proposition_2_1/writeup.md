# Problem 2.2 of arXiv:2405.00221: the candidate of Proposition 2.1 is the minimum

**Source.** Mark Meyer, *Measuring the convexity of compact sumsets with the Schneider non-convexity index*,
arXiv:2405.00221, J. Inequal. Appl. 2025, Paper No. 103. Problem 2.2 and Proposition 2.1.

**Verdict.** Proved, for every k >= 1. The proof is also checked in Lean 4 (`solution.lean`, checker id
`own_arXiv_2405_00221_Problem_2_2_003dcf1f`, axioms propext, Classical.choice, Quot.sound).

## Statement

For compact A in R, c(A) = inf{t >= 0 : A + t conv(A) is convex}. Put r(c) = (1-c)/(1+c).

**Theorem.** Let k >= 1 and c_1, ..., c_k in [0,1]. Over all non-empty compact A_1, ..., A_k in R with c(A_j) = c_j,

  min c(A_1 + ... + A_k) = max(0, min_s (1 - S_s) / (2^k - 1 + S_s)),  S_s = sum_{j=1}^k 2^{j-1} r(c_{s(j)}),

s running over the permutations of {1,...,k}.

The paper poses the problem ("find the function F_1") and proves "<=", calling the right side "a possible candidate";
it proves equality for k = 2 (Theorem 2.1). It does not state equality for k >= 3 as a conjecture.

## Proof

**Notation.** d_j = diam A_j, g_j = c_j d_j (the largest gap of A_j), B = A_1 + ... + A_k, D = sum d_j = diam B,
G = c(B) D (the largest gap of B), E = D + G, u_j = (d_j + g_j)/2 = (1 + c_j) d_j / 2, r_j = r(c_j).
Since 1 + r_j = 2/(1 + c_j), we have d_j = (1 + r_j) u_j.

**Step 1 (covering).** For every T in [k] with |T| = t:   sum_{j in T} u_j <= (1 - 2^{-t}) E.   (1)

Translate so that min A_j = 0. Then A_j lies in [0, p_j] u [q_j, d_j] with q_j - p_j = g_j (delete one largest gap;
if g_j = 0 take p_j = q_j). For j not in T use only A_j in [0, d_j]. Hence B is covered by 2^t intervals, one for each
choice of a left or a right piece for every j in T. The set B + [0, G] is the interval [0, E], so the 2^t intervals,
each lengthened by G, cover [0, E]. Each piece of A_j occurs in half of the choices, so the total length is

  2^{t-1} sum_{T} (d_j - g_j) + 2^t (sum_{not T} d_j + G) = 2^t (E - sum_{T} u_j),

because d_j - (d_j - g_j)/2 = u_j. This is at least E, which is (1).

(The Lean proof avoids choosing a largest gap: it takes a gap of length at least (c_j - eps) d_j and
t < c(B) + eps with B + t conv B convex, and lets eps -> 0.)

**Step 2 (Abel summation).** Number the sets so that r_1 <= ... <= r_k, and put a_j = 1 + r_j >= 0 and
v_j = 2^{j-1-k} E - u_j. For each i, inequality (1) with T = {i, ..., k} gives

  sum_{j >= i} v_j = (1 - 2^{-(k-i+1)}) E - sum_{j >= i} u_j >= 0.

As a_1 >= 0 and a is non-decreasing, sum_j a_j v_j = a_1 sum_{j>=1} v_j + sum_{i>=2} (a_i - a_{i-1}) sum_{j>=i} v_j >= 0.
Therefore, with S = sum_j 2^{j-1} r_j,

  D = sum_j a_j u_j <= 2^{-k} E sum_j 2^{j-1} (1 + r_j) = 2^{-k} (2^k - 1 + S) (1 + c(B)) D.

**Step 3 (conclusion).** If D > 0, divide by D: 1 + c(B) >= 2^k / (2^k - 1 + S), i.e. c(B) >= (1 - S)/(2^k - 1 + S).
S is one of the S_s, so c(B) is at least the minimum over s; also c(B) >= 0. If D = 0, all A_j are points, all r_j = 1,
S = 2^k - 1 >= 1, and the right side of the theorem is 0. This proves the lower bound.

**Step 4 (attainment; Proposition 2.1 of the paper).** Let s attain the minimum and let
A_{s(j)} = 2^{j-1} ([0, r_{s(j)}] u [1, 1 + r_{s(j)}]). Then c(A_{s(j)}) = (1 - r)/(1 + r) = c_{s(j)}, and by induction on k
the sum is the union of [i, i + S_s], i = 0, ..., 2^k - 1. Its index is max(0, (1 - S_s)/(2^k - 1 + S_s)). QED

Only the k nested sets T = {i, ..., k} are used.

## Consequence

Proposition 2.2 of the paper assumed this equality, so its conclusion is now unconditional: for non-empty compact A in R
with c(A) < 1, the induced measure of non-convexity is c*(A) = ceil(log2(1/(1 - c(A)))). (This corollary follows by
the paper's own argument; it is not part of the Lean file.)

## Checks

- `solution.lean`: complete formal proof of the theorem above (`IsLeast`, so the minimum is attained), with c defined
  as the infimum over t of convexity of A + t conv(A), and 2^{j-1} written 2^j for j = 0, ..., k-1. The range k >= 1
  contains the paper's k >= 2.
- `check.py`: random two-interval sets, k = 2, ..., 5, testing the lower bound and (1) for all T. In 120000 instances
  c(sum) was never below the candidate, and (1) held up to rounding (smallest slack -1.1e-16).

## Prior art and what was not searched

The k = 2 case and the upper bound are Meyer's. Web searches with several phrasings found no solution for k >= 3.
Meyer's later papers 2604.20387, 2608.13738 and 2610.26744 were fetched: abstract and introduction of 2610.26744 were read,
and all three texts searched for Schneider's index; none treats this problem. 
GitHub issue, pull request and repository searches gave nothing for the phrases tried; the search of issues and pull
requests by the arXiv number was refused each time (rate limit) and remains open.
Zenodo, the Palomar registry and Semantic Scholar could not be opened from the machine used, so they were not searched.

## References

1. M. Meyer, arXiv:2405.00221; J. Inequal. Appl. 2025, Paper No. 103.
2. R. Schneider, A measure of convexity for compact sets, Pacific J. Math. 58 (1975), 617-625 (cited through 1).
