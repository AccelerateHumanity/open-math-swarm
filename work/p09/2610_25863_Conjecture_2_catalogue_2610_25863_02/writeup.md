# Conjecture 2 of "On Multi-label radio Labelings of Graphs": proof

**Source.** arXiv:2610.25863 (v2), Conjecture 2.

**Verdict.** The conjecture is true. Complete proof below; Lean 4 proof in `solution.lean`; numerical check in `verify.py`.

## Statement

For m, k >= 1, an (m,k)-radio labeling of G gives each vertex x a set f(x) of m nonnegative integers with
|a-b| >= k+1-d(x,y) for all a in f(x), b in f(y) with (x,a) != (y,b) (x=y allowed). lambda_k^m(G) is the
minimum of (largest label - smallest label).

**Theorem.** For all k, m >= 1 there is n_0 such that lambda_k^m(C_n) <= ceil((k+1)^2/2) m for all n >= n_0.

(The paper writes l : V -> N^m. Read literally, a tuple with repeated entries would escape the condition
(x,c) != (y,c'); the text and its examples use sets of m distinct labels, and so do we. This is the stronger requirement.)

## Notation

D = k+1 >= 2, r = floor(D/2) >= 1, R = D - r (so r <= R <= r+1), c = (2r+1)R - r.
If D = 2r then c = 2r^2; if D = 2r+1 then c = 2r^2+2r+1. In both cases c = ceil(D^2/2).

## Step 1: a sheared lattice

Let h : Z -> Z be non-decreasing. For integers x, j put

    L(x,j) = (2r+1)(jR - x) - jr + h(jR - x),

and call i = jR - x the row of the point (x, L(x,j)).

**Lemma 1.** If (x,j) != (x',j') then |x-x'| + |L(x,j) - L(x',j')| >= D.

*Proof.* Let i, i' be the rows, with i' >= i by symmetry; D' = i'-i, J = j'-j, H = h(i')-h(i) >= 0, and
X = x'-x = JR - D', Y = L(x',j') - L(x,j) = (2r+1)D' - Jr + H.
- D' = 0: then H = 0 and J != 0 (else the points coincide), and |X|+|Y| = |J|(R+r) >= D.
- D' >= 1, J <= 0: |X|+|Y| >= Y - X = (2r+2)D' - J(r+R) + H >= 2r+2 >= D.
- D' >= 1, J >= 1: |X|+|Y| >= X + Y = 2rD' + J(R-r) + H >= 2r + (R-r) = D. QED

With h = 0 this is a lattice packing in which every column has vertical period c. Each unit increase of h is a
"slip": everything on one side of a line of slope -r/R is raised by 1.

## Step 2: choice of h, and periodicity

Let s = floor((2r+1)n/c), Q = (2r+1)n - cs in [0,c-1], T = sR - n. Then

    cT = R((2r+1)n - Q) - cn = rn - RQ.

Take n_0 = c^2 R (m+1). For n >= n_0,
c(T - QRm) = rn - RQ(1+cm) >= c^2 R(m+1) - R(c-1)(1+cm) = R(c^2 - c + 1 + cm) > 0, so

    T > QRm >= 0.                                             (*)

Let h(y) = floor(yQ/T). It is non-decreasing, h(y+zT) = h(y)+zQ for z in Z, and by (*) h(y+Rm) <= h(y)+1.

**Lemma 2.** L(x+zn, j+zs) = L(x,j) for all integers x, j, z.

*Proof.* The row goes from i to i + z(sR-n) = i + zT, so L changes by
z[(2r+1)T - sr + Q] = z[(2r+1)sR - (2r+1)n - sr + (2r+1)n - cs] = z s[(2r+1)R - r - c] = 0. QED

## Step 3: the labeling

For fixed x, L(x,j) is strictly increasing in j (steps are at least c > 0). Let j_0(x) be the least j with L(x,j) >= 0.
For x = 0,...,n-1 let f(x) = { L(x,j) : j_0(x) <= j < j_0(x)+m }.

*Range.* f(x) has m elements, all >= 0, and the largest is
L(x, j_0-1+m) = L(x, j_0-1) + cm + [h(i+Rm) - h(i)] <= -1 + cm + 1 = cm, where i is the row of (x, j_0-1).
So the span is at most cm = ceil((k+1)^2/2) m.

*Separation.* Let a = L(x,i) in f(x), b = L(y,j) in f(y), (x,a) != (y,b). Choose z in Z with d(x,y) = |x - (y+zn)|.
By Lemma 2, b = L(y+zn, j+zs). The index pairs (x,i) and (y+zn, j+zs) differ: otherwise x = y+zn with
0 <= x,y < n gives z = 0, x = y, i = j, a = b. By Lemma 1, D <= d(x,y) + |a-b|. QED

## Remarks

- The proof gives the explicit n_0 = c^2 R(m+1), with c = ceil((k+1)^2/2), R = ceil((k+1)/2). It is not optimised.
- With h = 0 the same argument (without wrap-around) puts all labels of a column in [0, cm-1]. So
  lambda_k^m(P_n) <= cm-1 for every n, the upper-bound half of the paper's Conjecture 1. This remark is not in the Lean
  file. The lower bound of Conjecture 1 is not addressed here.

## Checks

- `verify.py` builds f and tests the definition directly: 32,657 triples (k,m,n), k <= 7, m <= 4, no failure.
  The construction applied to every tested n >= n_0.
- `solution.lean` proves the statement for Mathlib's `SimpleGraph.cycleGraph` and `SimpleGraph.dist`; lambda is an
  infimum in N ∪ {∞}, so the bound cannot hold vacuously.

## Prior art

Lookup of public trackers and GitHub, and web searches (extracts only), found no solution. GitHub issue
trureturing 20178 on this conjecture is listed as open; its content could not be opened. Zenodo, the Palomar registry
and Semantic Scholar could not be searched.

## References

- On Multi-label radio Labelings of Graphs, arXiv:2610.25863.
- M. Kchikech, R. Khennoufa, O. Togni, Linear and cyclic radio k-labelings of trees, Discuss. Math. Graph Theory 27 (2007) 105-123 (cited in the source for m = 1; not opened).

## Prior art: already proved in writing by others (found 25 December 2026, after this work)

Issue 20178 of the-omega-institute/trureturing (https://github.com/the-omega-institute/trureturing/issues/20178) contains
a complete written proof of the whole conjecture. Its own log dates it 22 October 2026; the issue was last edited on 20
December 2026. It labels vertex x with floor((Q/m)(ax/n + j)) mod Q for Q = Cm+1, a = floor(dn/C), C = ceil((k+1)^2/2), and
gets n_0 = QCk. We checked each step (separation lemma for odd and even k, approximation, rounding, periodicity) and found
no gap. The issue describes the proof as not independently reviewed and not checked by Lean.

**Credit for settling Conjecture 2 therefore belongs to that project.** The proof above was found without knowledge of it and uses
a different construction; what this folder adds is the second proof and a complete Lean proof.
NOT searched: Zenodo, the Palomar registry, Semantic Scholar (blocked on this machine).
