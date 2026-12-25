# arXiv:2503.16403, Conjecture 7.10 (route C): already solved, with an independent second proof

**Statement** (Ferroni, Morales, Panova, arXiv:2503.16403v3, Conj. 7.10 = Conj. 1.5(iii)). For strict partitions mu inside
lambda, let Q be the cell poset of the shifted skew shape lambda/mu. Then |lambda/mu|! Omega(Q;t) has nonnegative integer
coefficients.

**Verdict: already solved (true).** Tomas Correia, *Order Polynomial Positivity for Width-Two Posets, Shifted Skew Shapes,
and Periodic Skew Diagrams*, v1.0, 17 December 2026, doi 10.5281/zenodo.25343714, Theorem 1.3 / Section "Shifted skew
shapes"; source read in github.com/Toolbloxindex/solved-problems, folder
`research/width2-shifted-cylindric-order-positivity` (the Zenodo page itself could not be opened). He proves
c_1 >= 2^(L-1) B(L,L) > 0 for connected shapes that meet the diagonal, L = lambda_1. I read the shifted section in full and
found no gap. `verify.py` checks his formula and bound against direct chain counts on 410 shapes. No formal (Lean) proof is known to me.

The argument below was found before I saw his paper. No priority is claimed. Both proofs reduce to c_1 and use
nonintersecting paths; the evaluation and the positivity step differ.

## Independent proof

Notation: h_n(N) = [y^n](1-y)^(-N) (zero for n<0), X = 1-x, m = number of parts of mu, l = number of parts of lambda, s = m+1.

**Reductions.** By Theorem 3.4 of the paper it is enough that c_1 = [t]Omega >= 0. If Q is disconnected, c_1 = 0. After removing
empty outer rows, take Q connected: lambda_i > mu_i for all i, and lambda_i >= mu_(i-1) for 2 <= i <= m+1. If l-m <= 1 then Q is an ordinary
skew shape (Prop. 4.1 there). So let l-m >= 2.

**Pfaffian.** Add i to the entries of row i, so that columns become strict. Row i is a lattice path that ends at (lambda_i, i+t). For i <= m it
starts at (mu_i, i+1); for i > m it starts at (1,v), v >= m+2 free. The column condition is vertex-disjointness. By Stembridge
(Adv. Math. 83 (1990), Thm 3.2), Omega(t) is up to a fixed sign Pf [[A,H],[-H^T,0]] with H_ik = h_(lambda_i-mu_k)(i-k+t) and, with
N_i = t+i-s, p = lambda_i > q = lambda_j, i < j,

    A_ij = sum_{u=1}^{N_i} h_(p-1)(N_i-u+1) [ h_q(N_j-u) + h_q(N_j-u+1) - h_q(N_j) ].

If l-m is odd, add an index l+1 with lambda_(l+1) = 0, so A_(i,l+1) = h_(lambda_i)(N_i) and H_(l+1,k) = 0. All entries are polynomials in t.

**Vanishing at t=0.** Since lambda_i > mu_i and the parts are strict: H_ik(0) = 0 for i <= k, H_(i,i-1)(0) = 1, and A_ij(0) = 0 for i <= s
(the sum equals -sum_{u=N_i+1}^{0}, and h_(p-1) vanishes at 0,-1,...,-(p-2)). So row 1 vanishes at t=0, and c_1 is the
Pfaffian at t=0 with row 1 replaced by its derivative. A_1j vanishes at N_1=-m for every N_j, so only the N_1-derivative counts.

**The derivative.** From sum_{u=1}^N h_(p-1)(N-u+1) h_r(u) = h_(p+r)(N) and
h_n'(-m) = (-1)^m int_0^1 x^(n-1-m) X^m dx (n > m), expanding the bracket in the h_r(u) gives

    A'_1j(0) = (-1)^m int_0^1 x^(lambda_1-1-m) X^m b_j(x) dx,
    b_j = [y^(lambda_j)] (1-y)^(-(j-s)) E(y),   E(y) = (1-xy)/(1-Xy) = 1 + sum_{n>=1} (X-x) X^(n-1) y^n.

(The bracket has generating function (1-y)^(-N_j) (1-xy)/(1-Xy).) The same formula with b=1 holds for the added index.

**Elimination.** Rows 2..s have zero A-entries and meet the columns k=1..m in a unitriangular block. Eliminating them replaces b by
b~_j = [y^(lambda_j)](1-y)^(-(j-s)) E~(y), j > s, where E~ = E - sum_k c_k y^(mu_k) (1-y)^(-(s-k)) and the c_k are fixed by
[y^(lambda_i)](1-y)^(s-i) E~ = 0 for i = 2..s. The sign (-1)^m cancels the sign of the (m+1)-cycle relating the matching
{1,s+1}, {i, mu_(i-1)} to {i, mu_i}, {s,s+1}. Writing E~ = sum e_n y^n and nu = (lambda_(s+1),...,lambda_l), linearity in the first row gives

    c_1 = int_0^1 x^(lambda_1-1-m) X^m R(x) dx,   R(x) = sum_{n=0}^{nu_1} e_n(x) K_n.

By Stembridge again, K_n (n >= 1) counts the fillings of nu/(n) with rows weakly and columns strictly increasing and row r in {1..r};
K_0 = 1 (the straight shape has only the filling with row r constantly r).

**K_n <= 2^(n-1).** After the values <= r, rows 1..r are full and only row r+1 can be partly filled, with c_r cells, where
c_1 <= n-1 and c_(r+1) <= max(c_r - 1, 0). So the filling is determined by a subset {c_1 > c_2 > ... > 0} of {1..n-1}.

**Bound on e_n.** Claim: e_0 = 1, and for 1 <= n <= nu_1, e_n = (X-x) theta_n with 0 <= theta_n <= X^(n-1). Let g_1 be the coefficient sequence of
(1-y)^m E, S_k(n) = sum_{j<=n} g_k(j), and g_(k+1)(n) = S_k(n) - [n >= mu_k] S_k(lambda_(k+1)) for n <= lambda_(k+1). Then e = g_s.
Let f_k be the coefficients of (1-y)^(s-k) E. For n >= s-k+1, f_k(n) = (X-x)(-x)^(s-k) X^(n-1-(s-k)). For n < mu_(k-1) (all n if k=1), g_k(n) = f_k(n).
By induction on k, for s-k+1 <= n <= lambda_k,

    g_k(n) = (X-x)(-1)^(s-k) psi,  0 <= psi <= x^(s-k) X^(n-1-(s-k)).

Step: for n < mu_k, g_(k+1)(n) = f_(k+1)(n). For n >= mu_k (>= s-k), g_(k+1)(n) = -sum_{n<j<=lambda_(k+1)} g_k(j); the sign is right and
the geometric series sum_{j>n} X^(j-n-1) <= 1/x gives the bound. Finally e_0 = f_s(0) = 1 because mu_m > 0.

**Conclusion.** For x <= 1/2 every term of R is >= 0. For x > 1/2,
R >= 1 - (x-X) sum_{n>=1} (2X)^(n-1) = 1 - (x-X)/(1-2X) = 0. Hence R >= 0 on (0,1) and c_1 >= 0. QED

## Checks and limits

- `verify.py`: the integral formula equals c_1 from direct chain counts (`c1.py`) on 695 shapes (including disconnected ones), and R >= 0 on
  a grid of 41 points; Correia's formula and bound agree on 410 connected shapes. All arithmetic is exact.
- The independent proof has been checked only by its author and these computations. It is not formalised in Lean.
- Not opened: Zenodo, Palomar registry, Semantic Scholar; GitHub text search hit its rate limit.

## References
- L. Ferroni, A. H. Morales, G. Panova, arXiv:2503.16403v3.
- T. Correia, doi 10.5281/zenodo.25343714 (17 December 2026).
- E. Marberg, A. H. Morales, T. Yu, arXiv:2611.19371 (straight shifted shapes; per the brief, Theorem 6.16).
- J. R. Stembridge, Nonintersecting paths, Pfaffians, and plane partitions, Adv. Math. 83 (1990) 96-131.
