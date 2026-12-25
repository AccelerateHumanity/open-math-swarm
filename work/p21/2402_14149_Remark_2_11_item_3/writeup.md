# E[T_MRCA(2,0)] for the continuum seed-bank coalescent: closed form and comparison

**Source.** L. Jiao, *Properties of the continuum seed-bank coalescent*, arXiv:2402.14149v1, Remark 2.11, item 3 (stated there as an open problem).

**Verdict.** The conjecture is true, for measures of equal total mass (see "Reading"). It follows from an exact formula.
Lean: `solution.lean`, accepted by the project checker as `own_arXiv_2402_14149_Remark_2_11_item_3_1c950039`
(axioms: propext, Classical.choice, Quot.sound).

## Statement

mu is a finite Borel measure on (0,inf), c = mu((0,inf)), K = int (1/l) mu(dl) in [0,inf]. Each of two blocks, while active,
becomes dormant with a label in B at rate mu(B); a dormant block with label l becomes active at rate l; two active blocks merge at
rate 1. T is the first time at which there is a single, active block, starting from two active blocks (T_MRCA(2,0)).

**Theorem.** E_mu[T] = (1+K)^2, including the case K = inf.

**Corollary (the conjecture).** If mu, mu' have the same total mass and mu'((l,inf)) <= mu((l,inf)) for all l > 0,
then E_mu[T] <= E_mu'[T].

*Proof of the corollary.* Equal masses give mu((0,s]) <= mu'((0,s]) for all s > 0. Since
int (1/l) dmu = int_0^inf mu({l : 1/l >= t}) dt = int_0^inf mu((0,1/t]) dt, we get K(mu) <= K(mu'). Apply the theorem.

**Reading.** The paper writes the dominance as mu(l,inf) >= mu'(l,inf) for all l and does not repeat that the masses agree. First-order
dominance compares measures of equal mass, and the paper's own remark that dominance gives K(mu) <= K(mu') needs this. Without
it the inequality is false: mu = 2 delta_1, mu' = delta_1 give 9 and 4.

## Proof of the theorem

Write A, u(l), v(l,m) for the expected times to T from two active blocks, from one active block and one dormant block with label l,
and from two dormant blocks with labels l, m. They are the minimal nonnegative solution of the first-step equations (l, m > 0)

1. (2c+1) A = 1 + 2 int u dmu
2. (l+c) u(l) = 1 + l A + int v(l,m) mu(dm)
3. (l+m) v(l,m) = 1 + l u(m) + m u(l).

(The merged state is entered only as an active block, so T is the time spent with two blocks.)
Put k(l,m) = 1/(l+m) and h(l) = int k(l,m) mu(dm) <= c/l.

**Step 1: the equation for u.** Suppose u(l) < inf. Insert (3) into (2), and write c u(l) = int (l+m) k(l,m) u(l) mu(dm). The term
int m k(l,m) u(l) mu(dm) <= c u(l) < inf occurs on both sides and cancels. Dividing by l,

(4) u(l) + u(l) h(l) = 1/l + A + h(l)/l + int k(l,m) u(m) mu(dm).

**Step 2: K = inf.** By (4), u(l)(1+h(l)) >= (1/l)(1+h(l)), and h(l) < inf, so u(l) >= 1/l (trivially if u(l) = inf).
By (1), (2c+1) A >= 2K = inf, so A = inf.

**Step 3: finiteness when K < inf.** Let phi(l) = a + b/l with b = 2(1+2c). Choose d > 0 with int_{l<d} (1/l) dmu < 1/2, and
put a = 1 + b c/d^2, B = 2 + 2c + 2 int phi dmu < inf. Define
W(two active) = B, W(l) = B + phi(l), W(l,m) = 1 + 1/(l+m) + B + (l phi(m) + m phi(l))/(l+m), W(merged) = 0.
Then W is a supersolution of the first-step equations for the running cost "1 per unit of time plus 1 per jump":

- two dormant blocks: equality;
- two active blocks: (2c+1)B = 1 + (2c+1) + 2 int (B+phi) dmu, equality;
- one of each: we need (l+c)(B+phi(l)) >= 1 + (l+c) + l B + int W(l,m) mu(dm). For l, m > 0,
  1/(l+m) + (l phi(m) + m phi(l))/(l+m) <= phi(l) + b l/(m(l+m)), because the left side equals
  1/(l+m) + a + b m/(l(l+m)) + b l/(m(l+m)), while phi(l) = a + b m/(l(l+m)) + b/(l+m) and b >= 1.
  Also l/(m(l+m)) <= 1_{m<d}/m + l/d^2. Hence
  int W(l,m) mu(dm) <= c(1+B+phi(l)) + b/2 + b l c/d^2,
  and the claim reduces to l phi(l) = l a + b >= 1 + l + 2c + b/2 + b l c/d^2, which holds with equality.

By induction on the number of steps, the expected total cost is at most W. So A <= B and u(l) <= B + phi(l) are finite, int u dmu < inf,
and the expected number of jumps before merging is finite; in particular the blocks merge almost surely.

**Step 4: K < inf.** Integrate (4) against mu. By symmetry of k and Tonelli,
int int k(l,m) u(m) dmu dmu = int u h dmu =: E. It is finite: h <= K (as k(l,m) <= 1/m), so
E <= K int (B + a + b/l) dmu < inf. Cancelling E,

int u dmu = K + c A + H, H = int int 1/(l(l+m)) dmu dmu.

Since 1/(l(l+m)) + 1/(m(l+m)) = 1/(lm), 2H = K^2. Insert this in (1): (2c+1)A = 1 + 2K + 2cA + K^2.
As cA < inf, A = 1 + 2K + K^2 = (1+K)^2. QED

*Consistency.* For mu = c delta_l the paper's explicit solution f(l) = 1/l + c/(2 l^2) gives 1 + 2 c f(l) = (1 + c/l)^2.

## Lean formalization

`Statement` does not assume the first-step equations. The state space for two individuals is that of Definition 2.1 (marked partitions
of {1,2} with flags in [0,inf), 0 = active); `rates` are the rates (2.2); the process is built as in (2.5) from the embedded jump chain
(Ionescu-Tulcea) and independent Exp(1) variables divided by the total rates; `TMRCA` is the infimum of the times t > 0 with one
active block and nothing else; the expectation is a Lebesgue integral in [0,inf]. Only the case of two individuals is
defined, since only T_MRCA(2,0) occurs in the conjecture. `expectedTMRCA_eq` is the closed form.

## Computation

`check.py` solves the full first-step linear system in exact rational arithmetic for 40 random measures with 1 to 4 atoms; the
value is (1+K)^2 each time.

## Prior art and limits of the search

The project lookup, web searches on content, title and author, and the seed-bank pages of the public repository
facebookresearch/atlas-lean (its PRs 9626 and 52129 were the only GitHub hits) showed no solution. Zenodo, the Palomar registry and
citation lists could not be reached, one GitHub search was rate-limited, and web results were seen as extracts only. The argument is short, so the formula may exist
somewhere as a special case of known identities for structured coalescents; none was found. Items 1 and 2 of Remark 2.11
(monotonicity in the initial label) are not treated here.

## Reference

L. Jiao, Properties of the continuum seed-bank coalescent, arXiv:2402.14149 (2024).
