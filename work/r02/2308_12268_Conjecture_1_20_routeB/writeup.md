# Conjecture 1.20 of arXiv:2308.12268: proof for all patterns without three equal consecutive blocks

**Source.** M. Anastos, Z. Jin, M. Kwan, B. Sudakov, *Extremal, enumerative and probabilistic results on ordered
hypergraph matchings*, arXiv:2308.12268, Conjecture 1.20 (Forum Math. Sigma 2025).

**Conjecture.** Let r, n, m >= 1 and let P be an r-partite r-pattern. Then
ex_<(n, P^(m)) = C(n,r) - C((n-r(m-1))^+, r).

**Verdict: partial.** The conjecture is open in general. Proved in the paper: the lower bound for all P; equality for m=2,
for the alternating pattern |AB|BA|AB|..., and for r=2.

Write P as a sign vector eps in {+,-}^r: eps_i=+ if block i is AB, - if it is BA (eps and -eps give the same P).
A copy of P^(m) is a list e_1,...,e_m of r-sets such that, writing x_i(e) for the i-th smallest element of e,
x_i(e_1),...,x_i(e_m) is strictly increasing if eps_i=+ and strictly decreasing if eps_i=-, and
max_k x_i(e_k) < min_k x_{i+1}(e_k) for 1 <= i < r.

> **Theorem 1.** If eps has no three consecutive equal signs, then ex_<(n,P^(m)) = C(n,r) - C((n-r(m-1))^+, r)
> for all n, m >= 1.

So for r=3 the only pattern left is |AB|AB|AB|; for r=4 the ones left are ++++, +++-, -+++ (up to a global sign).

> **Theorem 2 (the question in Remark 9.7 of the paper).** Let a=(a_1,...,a_k) be positive integers with sum r, and let G
> range over r-graphs on V_1<...<V_k, |V_j|=n, whose edges have a_j vertices in V_j. If no three consecutive equal
> signs of eps lie inside one and the same part, then
> ex^a_<(n,P^(m)) = prod_j C(n,a_j) - prod_j C((n-(m-1)a_j)^+, a_j).
> In particular this holds for **every** r-partite P whenever all a_j <= 2.

Theorem 1 is the case k=1. The case m=1 is trivial; let m >= 2.

## 1. A lemma on stack regions

A *stack region* is R = {(s,t) : 1 <= s <= T, t in J_s}, with nonempty integer intervals J_1 ⊇ J_2 ⊇ ... ⊇ J_T.
A *good m-chain* is (s_1,t_1),...,(s_m,t_m) in R with s_1<...<s_m, t_1<...<t_m and all t_k in J_{s_m};
equivalently, the box [s_1,s_m] x [t_1,t_m] lies in R. Call F ⊂ R *free* if it contains no good m-chain. Let
ex(R) = max |F| over free F, and let b(R) be the number of (s,t) with [s,s+m-1] x [t,t+m-1] ⊂ R, so
b(R) = sum_{s=m..T} (|J_s|-m+1)^+.

**Lemma.** ex(R) <= |R| - b(R).

(The size of diagonal-free subsets of stack polyominoes goes back to J. Jonsson; the behaviour of fillings under moving
columns to Jonsson-Welker and M. Rubey. A proof is given here because those papers could not be opened. It uses only
standard facts on RSK.)

*Step A: left-justified case.* Suppose J_s=[1,h_s] for all s. Then every chain s_1<...<s_m, t_1<...<t_m in R is good, since
t_k <= t_m <= h_{s_m}. Split R into the diagonals t-s=const. Each is a run of L consecutive points
(R is closed under decreasing s or t), and F has at most m-1 points on it. So
|F| <= |R| - sum (L-m+1)^+, and the sum counts the (s,t) in R with (s+m-1,t+m-1) in R, i.e. it is b(R).

*Step B: fillings.* Let N_d(R) be the number of maps R -> {0,1,2,...} of total sum d with free support. For d >= 1,
N_d(R) = sum over nonempty free F of C(d-1,|F|-1), a polynomial in d of degree ex(R)-1 with positive leading coefficient.
So if N_d(R)=N_d(R*) for all d, then ex(R)=ex(R*).

*Step C: moving a column.* Suppose the J_s do not all have the same left end. Let c=min J_1 and let h be the number of s with
c in J_s; so h<T, and J_s contains c exactly for s <= h, as its minimum. Let J_h=[c,d]. Define R* by J*_s=J_s+1 for
s <= h and J*_s=J_s for s>h. For s>h, J_s ⊂ [c+1,d] ⊂ [c+1,d+1] = J*_h, so R* is a stack region. It has the same row lengths,
so |R*|=|R| and b(R*)=b(R). (Column c was removed, a new column d+1 of the same height was inserted, and the columns to the
right of d were shifted by one.) The number of columns to the left of J_T drops by one, so after finitely many such moves all
left ends agree and, after a translation, Step A applies. It remains to show N_d(R)=N_d(R*).

Let B=[1,h] x [c,d] ⊂ R and B*=[1,h] x [c+1,d+1] ⊂ R*. The cells outside B correspond to those outside B*:
(s,t) with s<=h, t>d goes to (s,t+1), and (s,t) with s>h stays. Entries there are copied. For the rest we need a
sum-preserving bijection M -> M* from fillings of B to fillings of B* with, writing len for the maximal length of a chain
strictly increasing in both s and t in the support,

- (i) len(M restricted to rows <= a) = len(M* restricted to rows <= a) for all a <= h;
- (ii) len(M restricted to columns K) = len(M* restricted to columns K) for every interval K ⊂ [c+1,d].

This suffices. Consider good chains with s_m=j.
If j <= h, they are the m-chains in rows <= j and columns J_j. J_j ⊇ [c,d], so such a chain is a chain in B in rows <= a followed by
a (possibly empty) chain in rows a+1..j and columns >d, for some a <= j; the same holds in R*. By (i) such chains exist in the one
filling iff they do in the other.
If j>h, they are the m-chains in rows <= j and columns J_j ⊂ [c+1,d]: a chain in B with columns in an initial interval K of J_j,
followed by a chain in rows h+1..j to the right of K. Use (ii).

*Construction.* Order the columns in reverse: t' = -t. Read M as a word w: rows s=1,...,h in turn, each row as the weakly increasing
word in the letters t' with the given multiplicities. A strictly decreasing subsequence of w is exactly a chain strictly increasing
in s and t. RSK gives a bijection M <-> (P,Q), semistandard of the same shape λ, |λ| = sum of M, and the number of rows of the shape
is the length of the longest strictly decreasing subsequence (Schensted-Greene).
In t'-order c is the largest letter. Let P° be P without the letters c, of shape μ; λ/μ is a horizontal strip, of size k say.

Let z=d+1, the smallest letter in the order t' on B*. Claim: there is exactly one semistandard P* of shape λ with k letters z
whose remaining letters form a skew tableau with rectification P°. Indeed the z's must fill the first k cells of row 1, and the number
of skew tableaux of shape λ/(k) with a given rectification of shape μ is the Littlewood-Richardson coefficient
c^λ_{(k),μ}, which is 1 by Pieri's rule as λ/μ is a horizontal strip.
Conversely, from P* of shape λ one gets P° (the rectification of the non-z part), of a shape μ with λ/μ a horizontal strip, again by
Pieri, and P is P° with λ/μ filled with c. So P -> P* is a bijection that preserves the shape.
Let M* be the filling of B* that corresponds to (P*,Q).

(i): the insertion tableau of the rows <= a has the shape of the part of Q with entries <= a, and Q is unchanged.
(ii): for an interval K of letters, the insertion tableau of w|_K is the rectification of the part of the insertion tableau with letters
in K (Knuth equivalence is preserved by restriction to intervals of letters). For M and K ⊂ [c+1,d] this is rect(P°|_K). For M* the
insertion tableau of w*|_{[c+1,d]} is P°, so it is rect(P°|_K) again. The number of rows is len. ∎

## 2. Proof of Theorem 2 (hence of Theorem 1)

Let X be the set of all allowed edges x=(x_1<...<x_r). Coordinates i,i+1 are *linked* if they lie in the same part. The conditions for
x in X are x_i<x_{i+1} for linked pairs, a lower bound for the first and an upper bound for the last coordinate of each part.
A copy of P^(m) needs max_k x_i(e_k) < min_k x_{i+1}(e_k) only for linked i,i+1; for other pairs it is automatic.

**Colouring.** Inside each part split the signs into maximal runs of equal signs; by hypothesis they have length 1 or 2. Give colour 1 to
the second element of each run ++ and to the first element of each run --. Everything else gets colour 0.
For linked i,i+1 this gives the colour pairs

| signs (i,i+1) | colours |
|---|---|
| ++ | (0,1) |
| -- | (1,0) |
| -+ | (0,0) (a - run ends and a + run starts with colour 0) |
| +- | any |

**Slices.** For x in X and integers s,t let x(s,t)_i = x_i + eps_i s if i has colour 0, and x_i + eps_i t if i has colour 1.
"y=x(s,t) for some s,t" is an equivalence relation on X. For a class A choose x in A and let R_A = {(s,t): x(s,t) in X}.

*Colour 1 occurs.* (Colour 0 always occurs.) Then R_A is finite and in bijection with A. The conditions that define R_A are bounds on s alone or
on t alone (from the end conditions, and from linked pairs of equal colour), and from linked pairs of different colours:

- ++ with colours (0,1): x_i+s < x_{i+1}+t, i.e. s-t < const;
- -- with colours (1,0): x_i-t < x_{i+1}-s, i.e. s-t < const;
- +- with colours (0,1) or (1,0): s+t < const.

For fixed s the admissible t form an interval, and it shrinks (weakly, under inclusion) when s grows. So, after a shift of s, R_A is a stack
region with rows J_s.

**A good chain is a copy of P^(m).** Let (s_1,t_1),...,(s_m,t_m) be a good m-chain, so [s_1,s_m] x [t_1,t_m] ⊂ R_A, and
e_k=x(s_k,t_k). Each coordinate i is strictly monotone in k in the direction eps_i. Let i,i+1 be linked. If their colours differ, the maximum of
x_i depends on one value of s (or t) and the minimum of x_{i+1} on one value of t (or s), and both occur at one point of the box; hence
max_k x_i(e_k)<min_k x_{i+1}(e_k). If their colours agree, their signs are opposite (see the table), so the maximum of x_i and the minimum of
x_{i+1} occur at the same k, and the inequality holds because e_k is in X. So e_1,...,e_m is a copy of P^(m).

Therefore, if G ⊂ X is P^(m)-free, the part of G in A corresponds to a free subset of R_A, and by the Lemma |G ∩ A| <= |A| - b(R_A).

*Colour 1 does not occur.* Then linked neighbours have opposite signs, each class is a run of L points x(s), any m of them form P^(m), and
|G ∩ A| <= L-(L-m+1)^+. This is the paper's argument for the alternating pattern. Put b(R_A)=(L-m+1)^+.

**Counting.** Summing, |G| <= |X| - b, where b is the number of x in X with x(s,t) in X for all 0 <= s,t <= m-1. By the extreme values
(as in the previous paragraph) this says, with M=m-1:

- for linked i,i+1: x_i + M[eps_i=+] < x_{i+1} - M[eps_{i+1}=-];
- for the first coordinate of a part: x_i - M[eps_i=-] >= 1; for the last: x_i + M[eps_i=+] <= n.

For the l-th coordinate i of a part put y_i = x_i - M(l-1+[eps_i=-]). Then
y_{i+1}-y_i = x_{i+1}-x_i - M([eps_i=+]+[eps_{i+1}=-]), so the conditions become 1 <= y_1<...<y_a <= n-Ma in a part with a
coordinates. Hence b = prod_j C((n-(m-1)a_j)^+, a_j), the upper bound.

**Lower bound** (as in the paper). Let G be the set of x in X that violate one of the displayed inequalities; |G| = |X|-b.
If e_1,...,e_m is a copy of P^(m), take x=e_1. If eps_i=+, the i-th block contains m-1 further vertices above x_i, all below the block
of x_{i+1} and at most n; if eps_i=-, it contains m-1 further vertices below x_i, all above the block of x_{i-1} and at least 1. So x satisfies
all the inequalities and is not in G. Hence G is P^(m)-free. ∎

## 3. Where the argument stops

For +++ every two-parameter slicing of this kind fails. With colours (0,1,0) the region is a strip 0 < t-s < g, which is not a stack region, and
the inequality of the Lemma is false for it (for g=2m the good chains are m consecutive points of a line, and about 1/m of its points hit them
all, while b counts almost all). With equal colours on two neighbours of equal sign, box-shaped chains need not be P-cliques. There is also no perfect
fractional packing: for n=rm+1 and P=|AB|...|AB| each edge lies in at most m of the rm+1 copies of P^(m), and the uniform weighting has total
(rm+1)/m < r+1, although r+1 edges have to be deleted.

**Experimental observation (not proved, not used above).** Let W be a subspace of K^n of codimension r(m-1). In all tests (`matroid.py`; r=2,3, all patterns,
m=2,3, random maximal free families) every P^(m)-free family was independent modulo Λ^r(W) in Λ^r(K^n), both for generic W and for W spanned
by the moment curve through 1,...,n. The same held for evaluations of polynomials of total degree <= n-rm on x_1<...<x_r. If "every nonzero
polynomial f(x_1,...,x_r) of total degree <= D has a copy of P^(m) in its support on [D+rm]" is true, Conjecture 1.20 follows by a dimension count.

## 4. Checks by computer

`verify.py` tests: the shape of the slices, "good chain => P-clique" and the count b, for all covered patterns with r <= 5 and small n, m;
the Lemma against exact optima (CP-SAT) on 60 random stack regions; the equality N_d(R)=N_d(left-justified R) by brute force on 12 small regions, m=2, d <= 5;
the value of Theorem 1 against proved optima for ++- (m=3, n=12; m=4, n=14), ++--, ++-+ and --+- (m=3, n=14), ++-++ (m=2, n=13).
`verify_parts.py` tests Theorem 2 against proved optima in six cases, among them a=(2,1), P=+++, n=6, m=3 and a=(2,2), P=++++, n=5, m=2.
All checks agree. The proof does not depend on them.

## 5. What remains uncertain

- Patterns with three consecutive equal signs and m >= 3, first case r=3, |AB|AB|AB|, m=3, remain open.
- No Lean formalization was made: the result covers only part of the conjecture, and the proof needs RSK.
- Prior art: searches (cloud/prior.py, web) found no settlement and no earlier version of Theorem 1. Zenodo, the Palomar registry and citation lists
  could not be searched. Only search extracts were seen of the papers of Jonsson, Jonsson-Welker and Rubey.

## References

- M. Anastos, Z. Jin, M. Kwan, B. Sudakov, arXiv:2308.12268 (read).
- J. Jonsson, Generalized triangulations and diagonal-free subsets of stack polyominoes (known from extracts and citations only).
- J. Jonsson, V. Welker, cited as [38] in arXiv:2308.12268 (not opened).
- M. Rubey, Increasing and decreasing sequences in fillings of moon polyominoes, arXiv:math/0604140 (extract only).
- W. Fulton, Young Tableaux (standard facts on RSK, rectification and Pieri's rule; quoted from memory).
