# Conjectures 11 and 12 of arXiv:2510.01110 are true

**Source.** J. Briggs, J. McDonald, S. Shan, *Degree sequences realizing labelled perfect matchings*, arXiv:2510.01110, Section 5.

**Statement.** Let n be even and M_n the set of perfect matchings of K_n on [n]. A sequence d_1 >= ... >= d_n >= 1 realizes M if a simple graph G on [n] with deg(i) = d_i contains M. Write N <= M if every such sequence realizing M realizes N. A *switch* replaces, for some w<x<y<z, the edges {wx,yz} by {wy,xz} (type 1), {wy,xz} by {wz,xy} (type 2), or {wx,yz} by {wz,xy} (type 3).
- *Conjecture 11.* If N <= M there are matchings N = M_1 <= ... <= M_k = M with M_j a switch of M_{j+1} for every j.
- *Conjecture 12.* <= is antisymmetric on M_n.

**Verdict.** Both are proved below and in Lean 4 (`solution.lean`, which also reproves Lemma 10(b)).

**Notation.** Identify a matching with its partner function m, a fixed-point-free involution. For 0 <= i <= j <= n put A=[1,i], B=[i+1,j], C=[j+1,n], and
- r_m(i,j) = #{x <= i : m(x) <= j} (for all i,j; symmetric in i,j),
- k_m(i,j) = #{x > j : m(x) <= i}, the number of A-C edges, so r_m(i,j) + k_m(i,j) = i for i <= j.

r_m(j,j) is even, being the number of vertices matched inside [j].

**Theorem.** For N, M in M_n (partner functions nu, m) the following are equivalent: (a) N <= M; (b) r_nu <= r_m everywhere; (c) N is obtained from M by a sequence of switches.

So <= is the (reversed) Bruhat order on fixed-point-free involutions. (c) => (a) is Lemma 10(b) of the paper. Conjecture 11 is (a) => (c). For Conjecture 12: N <= M <= N gives r_nu = r_m by (b), and r_m determines m.

## (a) => (b): separating sequences

Suppose (b) fails. By symmetry k_nu(i,j) < k_m(i,j) for some i <= j. Choose such a pair with j-i minimal. Then i >= 1 and k_m(i,j) >= 1. Let E = #{b in B : m(b) <= j}.

**Claim 1.** If E is odd, then m(i+1) <= j and j >= i+3.
Two identities are used (for i<j): k(i+1,j) = k(i,j) + [m(i+1) > j] and k(i,j-1) = k(i,j) + [m(j) <= i].
B is nonempty as E is odd. If m(i+1) > j, then k_m(i+1,j) = k_m(i,j)+1 > k_nu(i,j)+1 >= k_nu(i+1,j), contradicting minimality. So m(i+1) <= j. In the same way m(j) > i. If j = i+1 these say m(j) <= j and m(j) > i = j-1, so m(j) = j, impossible. If j = i+2, then E odd and m(i+1) <= j give m(j) > j. Minimality at (i+1,j) gives k_nu(i,j)+[nu(i+1)>j] >= k_m(i,j), so nu(i+1) > j and k_nu(i,j) = k_m(i,j)-1. Minimality at (i,j-1) gives nu(j) <= i. So #{b in B : nu(b) <= j} = 1 and E = 1. For every matching, r(j,j) = i - k(i,j) + #{b in B : m(b) <= j} is even, so k_nu(i,j) and k_m(i,j) have the same parity, a contradiction. QED

**The graph.** Let i' = i if E is even, i' = i+1 if E is odd. In both cases B' = [i'+1, j] contains an even number of b with m(b) <= j. Among these, the ones with m(b) in B' are paired by m, so the set W = {b in B' : m(b) <= i'} is even; fix any pairing of W. Let G have the edges
1. all pairs inside [1,j] with an endpoint in [1,i'];
2. all pairs a in A, c in C, except the pairs (i,c) with m(c) > i;
3. the pairs of W;
4. the edges of M.

An excluded pair (i,c) is not in M, so M is in G. The only edges of G between B and C or inside C are edges of M. Degrees:
- a < i: n-1;
- a = i: n-1-#{c in C : m(c) > i} = n-1-(n-j-k_m(i,j)) = j-1+k_m(i,j) >= j;
- i+1, if i' = i+1: j-1 (it is joined to all of [1,j], and m(i+1) <= j);
- b in B': i'+1 (all of [1,i'], and one more: its m-partner in B', its partner in W, or its m-partner in C);
- c in C: i (all of A if m(c) <= i; otherwise A minus i, and its m-partner).

This is weakly decreasing with last term >= 1: if i' = i and B' is nonempty, then j >= i+1; if i' = i+1, then j-1 >= i+2 by Claim 1. Let d be this sequence. It realizes M.

**d does not realize N.** For every graph H with degrees d, the A-C edges cancel in
sum_{A} d - sum_{C} d = 2e_H(A) + e_H(A,B) - e_H(B,C) - 2e_H(C) <= i(i-1) + i(j-i) - (e_H(B,C) + 2e_H(C)).
For H = G there is equality, with e_G(B,C) + 2e_G(C) = #{c in C : m(c) > i}. So every H satisfies e_H(B,C) + 2e_H(C) <= #{c in C : m(c) > i}. If H contains N, the left side is at least #{c in C : nu(c) > i}. Taking complements in C, k_nu(i,j) >= k_m(i,j), a contradiction. QED

## (b) => (c): the switch step

It suffices to show: if r_nu <= r_m and nu != m, some switch m' of m has r_nu <= r_m' . (Then r_m' <= r_m with strict inequality somewhere, so the process ends at nu.)

Let a be the least vertex with nu(a) != m(a). Then a < m(a), and likewise a < nu(a); write p = m(a), q = nu(a). Comparing r at (a,q) gives p < q. The vertex m(q) is > a (if smaller, nu and m would agree at it, and nu(q) = m(q) < a contradicts nu(q) = a; and m(q) != a as p != q) and its partner q lies in (p,q]. Let b be the least vertex > a with p < m(b) <= q, and c = m(b). Let m' replace {ap, bc} by {ac, bp}. Here a < b, a < p < c, b != p. This is a switch: type 2 if b<p, type 3 if p<b<c, type 1 if c<b. A direct count gives
r_m(i,j) = r_m'(i,j) + [a<=i<b, p<=j<c] + [p<=i<c, a<=j<b].
By symmetry two facts are enough.

**L1.** If a<=i<b and p<=j<c, then r_nu(i,j)+1 <= r_m(i,j). Row x means the point (x, m(x)) or (x, nu(x)). By choice of b, rows of m in (a,i] have no value in (p,q], and row a has value p. So r_m(i,q)-r_m(i,j) counts only rows < a, where m = nu; while r_nu(i,q)-r_nu(i,j) counts the same rows and also row a, whose value is q > j. With r_nu(i,q) <= r_m(i,q) this gives L1.

**L2.** If p <= i <= j < min(b,c), then r_nu(i,j)+2 <= r_m(i,j). L1 at (j,j) and the evenness of r(j,j) give r_nu(j,j)+2 <= r_m(j,j). Let x in (i,j] with m(x) <= j. Then m(x) <= p, as x is in (a,b). Also m(x) != p since x != a, and m(x) != a since x != p. If a < m(x) < p, then m(x) is a vertex in (a,b) whose partner x lies in (p,q], contradicting the choice of b. So m(x) < a, hence nu(x) = m(x). Therefore r_m(j,j)-r_m(i,j) <= r_nu(j,j)-r_nu(i,j), and L2 follows. QED

## (c) => (a) (Lemma 10(b) of the paper)

Every switch has the form {ap, bc} -> {ac, bp} with a<b, p<c. Let G contain M with degrees d weakly decreasing. If ac, bp are both in G, nothing is needed; if both are absent, exchange along the 4-cycle. If ac is in G and bp is not: d_p >= d_c and b is adjacent to c but not to p, so some t != c is adjacent to p and not to c; replace bc, pt by bp, ct. The edge pt is not in N, since N pairs p with b. The remaining case is symmetric under (a,b,p,c) -> (p,c,a,b).

## Verification

- `solution.lean`: accepted by the checker, id `own_arXiv_2510_01110_Conjectures_11_and_12_cfe1ef97`; axioms propext, Classical.choice, Quot.sound. `Statement` is Conjecture 11 (with both the relations M_j <= M_{j+1} and the switches) together with Conjecture 12.
- `check.py`: for n = 4, 6, 8, 10 and all pairs, switch-reachability equals the rank criterion, and the graphs G above have weakly decreasing degrees and the stated tight count; for n = 4, 6 the preorder itself is computed from all graphs and agrees.

## What remains uncertain

Only novelty. That a comparison criterion of this type describes the Bruhat order on fixed-point-free involutions is known in the literature (for example Can, Cherniavsky, Twelbeck, arXiv:1211.4147, of which only a search extract was seen); a self-contained proof is given here. No earlier proof of Conjectures 11 or 12 was found. Zenodo, the Palomar registry and Semantic Scholar could not be opened, and some GitHub searches were refused by rate limits.

## References

- J. Briggs, J. McDonald, S. Shan, arXiv:2510.01110 (read).
- *Degree sequences realizing labelled h-factors*, arXiv:2604.11939: proves Conjecture 13 of the source, not 11 or 12.
- open-math-agents pull requests 54705 and 60439: statement and Lean proof of Theorem 3 of the source only (files opened).
- M. B. Can, Y. Cherniavsky, T. Twelbeck, arXiv:1211.4147 (search extract only).
