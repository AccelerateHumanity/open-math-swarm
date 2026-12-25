# E[T_MRCA(1, delta_l)] decreases in l for the continuum seed-bank coalescent

**Source.** L. Jiao, *Properties of the continuum seed-bank coalescent*, arXiv:2402.14149v1, Remark 2.11, item 1
(stated there as an open problem; the author "firmly believes" it).

**Verdict.** True, for every finite measure mu on (0,inf). If K = int (1/l) mu(dl) is finite, the decrease is strict.
Lean: `solution.lean` (id in `result.json`).

## Statement

mu is a finite Borel measure on (0,inf), c = mu((0,inf)), K = int (1/l) mu(dl) in [0,inf]. Each of two blocks, while active,
becomes dormant with a label in B at rate mu(B); a dormant block with label l becomes active at rate l; two active blocks
merge at rate 1. T is the first time at which there is a single, active block.

**Theorem.** Let u(l) = E_mu[T_MRCA(1, delta_l)].
(a) If K < inf, then u is finite and strictly decreasing on (0,inf).
(b) If K = inf, then u(l) = inf for all l > 0.
In both cases u is nonincreasing.

**Reading.** The paper says "monotonicity"; its single seed-bank formula and the remark on item 2 show that decreasing is meant.
Case (b) is degenerate, and the paper's question is about case (a). The paper's f(l), the expected time from (1, delta_l) to
(2,0), is u(l) - A with A = E_mu[T_MRCA(2,0)], so the two monotonicity statements agree when A < inf.

## Proof

Write k(l,m) = 1/(l+m) and h(l) = int k(l,m) mu(dm) <= c/l < inf.

**Step 1: equation and finiteness.** First-step analysis (equations (2.14), (2.15) of the paper) gives, whenever u(l) < inf,

(1) u(l) = 1/l + [A + int k(l,m) u(m) mu(dm)] / (1 + h(l)) =: Phi(u)(l).

If K < inf, then A < inf and u(l) <= C + D/l for some constants C, D. This follows from an explicit supersolution
B + a + b/l of the first-step system: take b = 2(1+2c), d > 0 with int_{l<d} (1/l) dmu < 1/2, a = 1 + bc/d^2,
B = 2 + 2c + 2 int (a + b/l) dmu; put W(two active) = B, W(l) = B + a + b/l =: B + phi(l) and
W(l,m) = 1 + 1/(l+m) + B + (l phi(m) + m phi(l))/(l+m). This is a supersolution for the cost "1 per unit of time plus 1
per jump", so the expected number of jumps is finite too. (The details are in the write-up of item 3, in the neighbouring folder, and in
the Lean lemma `exists_super`.)

**Step 2: minimal solutions.** For a constant 0 <= a <= A we have a <= Phi(a) on (0,inf), because
[A + a h(l)]/(1+h(l)) >= a. Phi is monotone, so the iterates Phi^n(a) increase in n. By monotone convergence their limit g_a solves
g = Phi(g), and g_a <= v for every measurable v >= a with Phi(v) <= v.

**Step 3: uniqueness.** Let v be a measurable solution of v = Phi(v) with v(l) <= C' + D'/l. Multiply by 1 + h and integrate against mu:

int v + int v h = K + cA + int h(l)/l mu(dl) + int int k(l,m) v(m) mu(dm) mu(dl).

By symmetry of k and Tonelli the last term equals int v h. It is finite, because h <= K and int v <= C'c + D'K < inf. Hence
int v dmu = K + cA + int h(l)/l mu(dl), the same number for every such v. Now g_0 <= v (Step 2 with a = 0), and g_0 satisfies the same
bound, so g_0 and v have the same finite integral; thus v = g_0 mu-almost everywhere, and then everywhere on (0,inf), since
Phi(v) depends only on the mu-class of v.

**Step 4: u = g_A.** By (1) and Step 1, u is such a solution. So is g_A: from (1),
Phi(u + A) = u + A h/(1+h) <= u + A, hence g_A <= u + A <= C + A + D/l by Step 2. By Step 3, u = g_0 = g_A.

**Step 5: Phi preserves decreasing functions that are >= A.** Let v >= A be decreasing and 0 < l <= l'. We show

(2) [A + int k(l',m) v(m) dmu] / (1 + h(l')) <= [A + int k(l,m) v(m) dmu] / (1 + h(l)).

Cross-multiplying, it is enough to add two inequalities.

- h(l) A + int k(l',m) v(m) dmu <= h(l') A + int k(l,m) v(m) dmu, since (k(l,m) - k(l',m)) (v(m) - A) >= 0.
- h(l) int k(l',m) v(m) dmu <= h(l') int k(l,m) v(m) dmu. As double integrals, symmetrised in (m,n), this follows from
  (k(l,m) k(l',n) - k(l',m) k(l,n)) (v(m) - v(n)) >= 0. For m <= n both factors are >= 0, the first because
  (l+m)(l'+n) <= (l'+m)(l+n), i.e. (l'-l)(n-m) >= 0; the case m >= n is symmetric.

The condition v >= A is needed: in probabilistic terms, Phi averages v and the value A at a cemetery point, and a larger
l puts relatively more weight on the cemetery point and on large m.

**Step 6: conclusion for K < inf.** Start from the constant A. All iterates Phi^n(A) are >= A, and by Step 5 and the decrease
of 1/l they are decreasing. So g_A = u is decreasing and >= A. Apply Step 5 once more to v = u in (1): u(l) is 1/l plus a finite
decreasing function, so u is strictly decreasing.

**Step 7: K = inf.** Then A = inf: (1) gives u(l) >= 1/l (trivially if u(l) = inf), and (2c+1) A = 1 + 2 int u dmu >= 2K. The first jump from
(1, delta_l) leads to two active blocks with probability l/(l+c) > 0, so u(l) >= (l/(l+c)) A = inf. QED

## Lean formalization

`Statement` does not assume the first-step equations. The state space for two individuals is that of Definition 2.1 (marked partitions
of {1,2} with flags in [0,inf), 0 = active); `rates` are the transition rates; the process is built as in (2.5) from the embedded
jump chain (Ionescu-Tulcea) and independent Exp(1) variables divided by the total rates; `TMRCA` is the infimum of the times t > 0
with one active block and nothing else; the expectation is a Lebesgue integral in [0,inf]. `Statement` says that l -> E[T_MRCA(1, delta_l)]
is `AntitoneOn` (0,inf) for every finite mu on (0,inf). The theorem `expectedTMRCA_strictAnti` gives finiteness and strict decrease
for K < inf. The construction of the process and the finiteness lemmas are reused from the formalization of item 3.

## Computation

`check.py` solves the full first-step linear system in exact rational arithmetic for 300 random discrete measures (up to 6
labels, some with zero mass, over several orders of magnitude): u is strictly decreasing and u(l) >= A + 1/l each time.

## Prior art and limits of the search

The project lookup and web searches on content, title and author showed only the paper itself; web results were seen as extracts.
The one GitHub hit, facebookresearch/atlas-lean PR 9626, was not opened here; the notes on item 3 report no solution in
that repository's seed-bank pages. Zenodo, the Palomar registry and citation lists could not be reached, and the GitHub word searches were rate-limited.

Item 2 of Remark 2.11 (monotonicity of E[T_MRCA(0, delta_l + delta_l')] in l) is not treated here.

## Reference

L. Jiao, Properties of the continuum seed-bank coalescent, arXiv:2402.14149 (2024).
