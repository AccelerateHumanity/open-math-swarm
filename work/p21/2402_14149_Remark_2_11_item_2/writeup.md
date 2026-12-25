# E[T_MRCA(0, delta_l + delta_l')] is not monotone in l for the continuum seed-bank coalescent

**Source.** L. Jiao, *Properties of the continuum seed-bank coalescent*, arXiv:2402.14149v1, Remark 2.11, item 2, listed there under
"some open problems": "The monotonicity of E[T_MRCA(0, delta_l + delta_l')] with respect to l in (0,inf) for fixed l' in (0,inf)".
The paper computes the derivative and notes that it is negative if f' <= 0 and l <= l'.

**Verdict.** False. It fails for every nonzero mu with finite expected times, and every l'.
Lean: `solution.lean`, accepted by the project checker as `own_arXiv_2402_14149_Remark_2_11_item_2_c948761f`
(axioms: propext, Classical.choice, Quot.sound).

## Statement

mu is a finite Borel measure on (0,inf), c = mu((0,inf)), K = int (1/l) mu(dl). Each of two blocks, while active, becomes dormant with
a label in B at rate mu(B); a dormant block with label l becomes active at rate l; two active blocks merge at rate 1.
E(l) = E[T_MRCA(0, delta_l + delta_l')] is the expected time until there is a single, active block, starting from two dormant
blocks with labels l, l'.

**Theorem.** Let mu != 0, K < inf, l' > 0. Then E is finite, E(l) -> inf as l -> 0, E(l) tends to a finite limit as l -> inf, and
E(l) is strictly below this limit for all large l. So there are l0 < l1 < l2 with E(l1) < E(l0) and E(l1) < E(l2), and E is
neither decreasing nor increasing on (0,inf).

**Remaining cases.** If mu = 0, then E(l) = 1 + 1/l + 1/l' - 1/(l+l'), which is strictly decreasing. If K = inf, then E(l) = inf for all l
(see the end of the proof). So monotonicity holds only in these two degenerate cases.

**Smallest example.** mu = delta_1, l' = 1: E(1) = 6, E(10) = 219/40 = 5.475, E(100) = 4671/850 = 5.4953, limit 11/2.
By hand: K = 1, A = 4, f(l) = 1/l + (3/2)/(l+2), E(l) = 4 + (1 + 3l/2 + f(l))/(l+1).

## Proof

Write A, u(l), v(l,m) for the expected times from two active blocks, from one active block and one dormant block with label l, and
from two dormant blocks with labels l, m. The first-step equations are

1. (2c+1) A = 1 + 2 int u dmu
2. (l+c) u(l) = 1 + l A + int v(l,m) mu(dm)
3. (l+m) v(l,m) = 1 + l u(m) + m u(l).

(The merged state is entered only as an active block, so T is the time spent with two blocks.) Let k(l,m) = 1/(l+m),
h(l) = int k(l,m) mu(dm). Then h(l) <= c/l and h(l) <= K.

**Step 0: finiteness (K < inf).** Put b = 2(1+2c), choose d > 0 with int_{l<d} (1/l) dmu < 1/2, and put a = 1 + bc/d^2,
phi(l) = a + b/l, B = 2 + 2c + 2 int phi dmu. The function W = B at two active blocks, B + phi(l) at one active and one dormant block,
1 + 1/(l+m) + B + (l phi(m) + m phi(l))/(l+m) at two dormant blocks, 0 after merging, is a supersolution of the first-step equations
for the cost "1 per unit of time plus 1 per jump". For two active and for two dormant blocks there is equality. For one of each,
for l, m > 0, 1/(l+m) + (l phi(m) + m phi(l))/(l+m) <= phi(l) + b l/(m(l+m)) and l/(m(l+m)) <= 1_{m<d}/m + l/d^2, which reduce the claim
to l phi(l) >= 1 + l + 2c + b/2 + b l c/d^2; both sides are equal. By induction on the number of jumps, the expected total cost
is at most W. Hence A, u(l), v(l,m) and int u dmu <= int (B + a + b/l) dmu are finite, and the blocks merge almost surely.

**Step 1: equation for u.** Insert (3) into (2) and write c u(l) = int (l+m) k(l,m) u(l) mu(dm). The finite term int m k(l,m) u(l) mu(dm)
cancels; divide by l:

(4) u(l)(1 + h(l)) = (1/l)(1 + h(l)) + A + int k(l,m) u(m) mu(dm).

With u = A + f this is equation (2.15) of the paper.

**Step 2: u >= A.** Let i = inf_{l>0} u(l) and suppose i < A. By (4), u(l)(1+h(l)) >= A + i h(l) = i(1+h(l)) + (A - i), so
u(l) >= i + (A-i)/(1+h(l)) >= i + (A-i)/(1+K) for every l. This contradicts the definition of i.

**Step 3: u(l) > A + 1/l.** Insert u >= A in (4): u(l)(1+h(l)) >= (1/l + A)(1+h(l)), so u(m) >= A + 1/m for all m. Insert this in (4) again:
u(l)(1+h(l)) >= (1/l + A)(1+h(l)) + int k(l,m)/m mu(dm), and the last integral is positive because mu != 0.

**Step 4: u(l) -> A as l -> inf.** By (4) and k(l,m) <= 1/l, for l >= 1: u(l) <= A + (1 + c + int u dmu)/l.

**Step 5: conclusion.** By (3), E(l) = v(l,l') = (1 + l u(l') + l' u(l))/(l+l'), so

E(l) - u(l') = (1 + l' u(l) - l' u(l'))/(l+l').

As l -> inf the numerator tends to 1 + l'A - l'u(l'), which is negative by Step 3. So E(l) < u(l') for all large l, while
E(l) -> u(l'). Take such an l1; then E(l2) > E(l1) for all large l2. Finally u(l) >= 1/l gives E(l) >= l'/(l(l+l')) -> inf as l -> 0,
so E(l0) > E(l1) for some l0 < l1. QED

**K = inf.** Then u(l) >= 1/l: this is trivial if u(l) = inf, and follows from (4) otherwise. By (1), A = inf; by (2), u(l) = inf for all l;
by (3), v = inf. (This case is not part of the Lean file.)

*Reason.* If the label l is very large, the first block wakes almost at once, and it can fall asleep again with a small label before
the other block wakes. For moderately large l this risk is smaller than in the limit l -> inf.

## Lean formalization

`Statement` says: for every finite mu on (0,inf) and every l' > 0, l -> E[T_MRCA(0, delta_l + delta_l')] is antitone on (0,inf) or monotone on
(0,inf). `solution : not Statement` uses mu = delta_1, l' = 1. The stronger theorems `dips` and `not_monotone` give the result for every
mu != 0 with K < inf and every l' > 0. The first-step equations are not assumed. The process for two individuals is defined
from the rates (2.2) of the paper as in (2.5): embedded jump chain (Ionescu-Tulcea) and independent Exp(1) variables
divided by the total rates; T_MRCA is the infimum of the times t > 0 with one active block and nothing else; the expectation is a
Lebesgue integral in [0,inf]. The definitions of the process, and the lemmas for Steps 0 and 1, are reused from the accepted file for item 3
of the same remark (folder `2402_14149_Remark_2_11_item_3`).

## Computation

`check.py` solves the full first-step linear system in exact rational arithmetic (it does not use (2.15)). It confirms the three values above
and, for 60 random measures with 1 to 3 atoms and random l', that u(l) > A + 1/l at the tested labels and that E(10^8) is below the
limit. On the grid l = 10^-4, ..., 10^8 each of the 60 functions decreased and then increased, with one turning point.

## Not proved

- That E has exactly one turning point (seen on the grid only).
- That E is decreasing on (0,l']. By the paper's formula this would follow from item 1 of the remark (f decreasing), which is not treated here.

## Prior art and limits of the search

Web searches on content, title and author found only the paper and earlier seed-bank papers; results were seen as extracts.
In the public repository facebookresearch/atlas-lean (the only related GitHub hits, pull requests 9626, 52129, 56681) a text search of a checkout from
23 December 2026 finds no mention of this paper or of a continuum of seed-banks; its seed-bank pages follow Blath et al.
Of the two open pull requests I listed the file names and read two pages of 56681. Zenodo, the Palomar registry and citation lists could not
be reached.

## Reference

L. Jiao, Properties of the continuum seed-bank coalescent, arXiv:2402.14149 (2024).
