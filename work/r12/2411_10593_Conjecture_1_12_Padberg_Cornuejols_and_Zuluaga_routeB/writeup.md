# Almost TU matrices and unbalanced holes (route B)

**Source.** arXiv:2411.10593, Conjecture 1.12 (Padberg; Cornuejols and Zuluaga).
**Statement.** If A is almost TU (not TU, every proper submatrix TU), there is a TU matrix L such that LA is an unbalanced hole
(a {0,1,-1}-matrix with exactly two nonzeros in each row and column, no proper submatrix with this property, entries summing to 2 mod 4).

**Verdict: partial.** The conjecture is not proved here. What is proved is Theorem 1: for every almost TU matrix A there is an integral L with
det L = 1 or -1, LA an unbalanced hole, and *all minors of L of order 1 and 2 (and of full order) in {0,1,-1}*. The matrix L is explicit
(a shortest signed tour), and in all our tests a shortest tour with full TU property existed.

## Notation
A has order m. By Camion, |det A| = 2 and A^-1 has entries 1/2, -1/2. Let B = 2A^-1, a sign matrix with rows b_1..b_m.
For m = 2, A is itself an unbalanced hole and L = I works, so let m >= 3.

A *signed tour* is an order of the rows with signs, v_1,...,v_m, v_i = +-b_{pi(i)}, closed by v_{m+1} = -v_1.
Its matrix L has rows L_i = (v_i - v_{i+1})/2. With V = (v_i) and D the matrix of the map v -> (v_i - v_{i+1}), L = DV/2, det D = 2.
Since V A = 2 P (P a signed permutation matrix), LA = DP: a hole with rows +-e_a +- e_b and determinant 2 or -2, hence unbalanced
(the determinant of an m-cycle hole is 0 when the entries sum to 0 mod 4 and +-2 when they sum to 2 mod 4). Also |det L| = |det(LA)/det A| = 1.
Entries of L are 0, 1, -1. Conversely, if LA is an unbalanced hole H then L = HA^-1 is, up to signs and order of its rows, of this form.
So the conjecture says: **some signed tour has L TU.**

**Minors of B.** By Jacobi's identity every t-minor of B is 0 or +-2^(t-1). So B has no 4x4 Hadamard submatrix: such a minor is +-16, but for t = 4 the bound is 8.
Call a sign matrix *H4-free* if it has no 4x4 submatrix with orthogonal rows.

## Theorem 1 (shortest tours are free of bad 2x2 minors)
Let B be an H4-free sign matrix with m >= 2 rows and any number of columns, with positive column weights w_s. Among all signed tours take one that
minimises the weighted number of nonzeros of L. Then every 2x2 minor of L is 0, 1 or -1.

*Proof.* Take two rows (gaps) of L. Cutting the tour there gives two pieces a_1..a_2 and b_1..b_2 (possibly single rows), with gaps (a_2,b_1) and (b_2,-a_1).
Replacing the second piece by b_2..b_1, or by -b_1..-b_2, gives signed tours in which only these two gaps change: to (a_2,b_2),(b_1,-a_1) and to
(a_2,-b_1),(-b_2,-a_1). For a column s let (x,y,z,t) be the entries of a_2, b_1, b_2, -a_1; normalise x = +. The number of nonzeros in the two gaps is

| (x,y,z,t) | current | first change | second change |
|---|---|---|---|
| ++++ | 0 | 0 | 2 |
| ++-- | 0 | 2 | 0 |
| +-+- | 2 | 0 | 2 |
| +--+ | 2 | 2 | 0 |
| product -1 | 1 | 1 | 1 |

Let W1, W2, W3, W4 be the total weights of the columns of the first four types. Minimality against the two changes gives
W3+W4 <= W2+W4 and W3+W4 <= W1+W3, that is W3 <= W2 and W4 <= W1.
In the two rows of L, a column of type +-+- has entries (1,1) and one of type +--+ has (1,-1) (up to a common sign), and no other type is nonzero in both.
So these two rows have a 2x2 minor +-2 iff W3 > 0 and W4 > 0. Then also W1, W2 > 0, and columns of the four types, restricted to the rows
a_2, b_1, b_2, a_1, form a 4x4 Hadamard matrix (the four rows are then distinct, being pairwise orthogonal). Contradiction. QED

**Corollary.** Every almost TU matrix A has an integral L with det +-1, all entries and 2x2 minors in {0,1,-1}, such that LA is an unbalanced hole.

## Further facts proved
**2. Unit criterion.** For each gap g of a tour there is, up to sign, exactly one sign column u_g whose column of L is +-(unit vector g).
With U = (u_g), L = +-U^-1 B (rows signed) and |det U| = 2^(m-1). Hence L is TU **iff** every m-minor of [U | B] is 0 or +-2^(m-1).
(A t-minor of U^-1 B is an m-minor of [U|B] divided by det U.) In particular L is TU when the columns u_g can be adjoined to B so that
all t-minors remain in {0,+-2^(t-1)}; so it is enough to find a tour all of whose u_g lie in such an extension of B.

**3. Which sign matrices occur.** Let BB be the class of (rectangular) sign matrices with all t-minors in {0,+-2^(t-1)}. By the theorem of Choi and Vallee
(arXiv:2608.08334, Corollary 1.2) a sign matrix is in BB iff it contains, up to permutations and signs, neither the 4x4 Hadamard matrix nor their 6x6 matrix H_6:
a minimal square violator, normalised to first row and column +, has a core all of whose proper submatrices are complement TU, and the core has determinant +-2
and is complement minimally non-TU. The natural strengthening of the conjecture, "every matrix in BB has a signed tour with L TU", is what we tested.

**4. Chain lemma.** For rows i, j and signs let D be the set of columns where b_i and +-b_j differ. Suppose D = {p,q} has two elements. Change signs of columns so that b_i = + everywhere and b_j = - exactly on D. Then the rows x that separate p from q, normalised to
x_p = +, x_q = -, have minus sets outside D that form a chain. *Proof.* If two of them, x and y, have incomparable minus sets, take columns s, s' outside D with
(x,y) = (+,-) and (-,+). On rows i,j,x,y the columns p,q,s,s' are (+,-,+,+), (+,-,-,-), (+,+,+,-), (+,+,-,+), a Hadamard matrix. QED

## Computations
Programs are in this folder; `b.h` holds the common code (isomorph rejection by nauty). Logs: `log_*.txt`.
- `verify.py` checks the exchange table and Theorem 1 on random instances, including almost TU matrices of order 4 and 5.
- `rect.cpp`: every matrix in BB with k = 3,...,7 columns and pairwise nonparallel rows (any number) has a signed cyclic order of its rows with L TU:
  no exception (k = 7: 1109 classes). The largest number of nonparallel rows was 2(k-1).
- `tsp.cpp` (transposed roles): for k = 4, 5, 6 rows, all classes, with unit weights and random weights (30, 20 and 3 weightings per class): **some shortest tour always had L TU**.
  For k = 6 with ties a few shortest tours had L not TU, so ties matter.
- `q2.cpp`, `q3.cpp`: tours without bad 2x2 minors can fail to be TU; the smallest bad minor of L had order 3, 4 or (7 rows) 5. So Theorem 1 alone does not give the conjecture.
- `milp.py`: exchanging whole pieces at the three gaps of a bad 3x3 minor does not contradict minimality; an argument must also cut inside the pieces.
- `tp.cpp`: in all H4-free systems with 5 or 6 rows and all of BB with 7 rows, two rows differ up to sign in at most two columns. Not proved in general.
  Inclusion-maximal systems need not have the largest size 2(k-1): the first exception has 5 rows and 6 columns.
- Route A of this project independently reports the conjecture true for all almost TU matrices it generated up to order 9 (its isomorphism test is a hash, so its class counts could in principle miss a class).

## What remains
The stronger conjecture suggested by the data: *for B in BB and generic positive column weights, the shortest signed tour has L TU.*
Theorem 1 is the order-2 part. Minors of order >= 3 remain open here. The alternative route (induction along pairs of rows differing in two columns, in the spirit of
Truemper's generation of almost regular matroids from two matroids by series-parallel and delta-wye steps) needs a proof that such pairs exist and a reordering lemma.

## Prior art
prior.py (GitHub rate limited; Zenodo, Palomar and citation lookups blocked) and three web searches found no full proof or counterexample.
Cornuejols-Zuluaga 2000, Padberg 1988 and Truemper's papers and monograph could not be opened; the last is known to us only through search extracts.

## References
- arXiv:2411.10593 (read: introduction and Section 1.3); arXiv:2608.08334 (read); arXiv:2504.05930 (searched).
- P. Camion, Proc. AMS 16 (1965) 1068-1073 (cited through the above). M. Padberg, ORL 7 (1988) 173-179; G. Cornuejols, L. Zuluaga, ORL 27 (2000) 97-99 (not opened).
