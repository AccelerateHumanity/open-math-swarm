# Question I of Ghalavand's paper on the Zagreb indices inequality: the answer is 45

**Source.** A. Ghalavand, *On a Conjecture about Comparing the First and Second Zagreb Indices of Graphs*, arXiv:2509.07434v1, Section 3, Question I (journal version: MATCH 96 (2026) 441-452).

**Question.** For a finite simple graph G with n vertices and m edges let M1 = sum_v d(v)^2 and M2 = sum_{uv in E} d(u)d(v). What is the maximum integer N such that M1/n <= M2/m holds for every connected graph with minimum degree 2, maximum degree 5 and order at most N?

**Verdict.** N = 45. Proved below and in Lean (`solution.lean`, checker id `own_arXiv_2509_07434_Question_I_9703a2b3`).

## Notation

n_i is the number of vertices of degree i, and x_ij the number of edges joining degrees i and j (2 <= i <= j <= 5).
Write a = x25, b = x33, and p = x22, q = x23, r = x24, s = x34, t = x35, u = x44, v = x45, w = x55. Counting edge ends:

    2 n2 = 2p + q + r + a,   3 n3 = q + 2b + s + t,   4 n4 = r + s + 2u + v,   5 n5 = a + t + v + 2w.   (1)

## Step 1: a quadratic identity

M1 is the sum of i+j over edges, n the sum of 1/i+1/j, M2 the sum of ij. Expanding with (1),

    60 (n M2 - m M1) = P a + R b - 2ab + S,                                                             (2)
    P = 108p + 32q + 6r + 14s + 50t + 72u + 150v + 270w,
    R = 100p + 30q + 5r + 15s + 48t + 70u + 143v + 256w,

where S is a combination, with nonnegative coefficients, of products of two of p, q, r, s, t, u, v, w (written out in the Lean lemma `core`).
This is the paper's function Psi: its only negative value for degrees 2 to 5 is Psi(2,5,3,3) = -1/30.
So a graph violating the inequality satisfies

    2ab > P a + R b,  hence a > 0 and b > 0.                                                             (3)

The order gives (multiply n = n2+n3+n4+n5 by 60 and use (1))

    42a + 40b + 60p + 50q + 45r + 35s + 32t + 30u + 27v + 24w = 60 n.                                   (4)

## Step 2: connectedness

Let G be a connected violator. As a, b > 0, there are vertices of degree 2 and of degree 3. A path between them leaves the set of vertices of degree 2 or 5, and enters the set of vertices of degree 3, so

    q + r + t + v >= 1   and   q + s + t >= 1.                                                           (5)

**Claim.** One of the following holds:
(A) P >= 38 and R >= 35; (B) q = 1 and all other variables among p,...,w are 0; (C) r = 3, s = 1 and all others are 0.

*Proof.* If one of p, t, u, v, w is positive, then P >= 50 and R >= 48. Otherwise only q, r, s can be nonzero and r + s = 4 n4.
- q >= 2: P >= 64, R >= 60.
- q = 1: either r = s = 0, which is (B), or r + s >= 4 and P >= 32 + 24, R >= 30 + 20.
- q = 0: by (5) r, s >= 1, so r + s >= 4. We have P = 6(r+s) + 8s and R = 5(r+s) + 10s. If r + s >= 8, then P >= 56, R >= 50. If r + s = 4 and s >= 2, then P >= 40, R >= 40. If r + s = 4 and s = 1, this is (C). QED

## Step 3: order at most 45 is impossible

Suppose n <= 45, so the left side of (4) is at most 2700.

**(A)** From (3), 2ab > 38a + 35b, that is (2a - 35)(b - 19) > 665. If both factors are <= 0, their product is at most 35*19 = 665, a contradiction. So both are positive. With X = 21(2a - 35), Y = 40(b - 19) we have XY > 840*665 = 558600, so (X+Y)^2 >= 4XY > 2234400. But 21a + 20b <= 1350 gives X + Y <= 2700 - 735 - 760 = 1205, and 1205^2 = 1452025. Contradiction.

**(C)** Here P = 32, R = 30, so (3) reads (a - 15)(b - 16) > 240. As above both factors are positive (if both are <= 0 the product is at most 240). By (4), 42a + 40b <= 2700 - 135 - 35 = 2530, so 21(a-15) + 20(b-16) <= 1265 - 315 - 320 = 630. By AM-GM 630^2 = 396900 must be at least 4*420*(a-15)(b-16) > 403200. Contradiction.

**(B)** Again P = 32, R = 30 and (a - 15)(b - 16) > 240 with a > 15, b > 16. By (1), a = 5 n5, a + 1 = 2 n2 and 2b + 1 = 3 n3. So a is an odd multiple of 5 and b = 1 mod 3. The order is n = (a+1)/2 + (2b+1)/3 + a/5.
- a = 25: b > 40, so b >= 43 and n >= 13 + 29 + 5 = 47.
- a = 35: b > 28, so b >= 31 and n >= 18 + 21 + 7 = 46.
- a = 45: b > 24, so b >= 25 and n >= 23 + 17 + 9 = 49.
- a >= 55: b >= 17, so n >= 28 + 35/3 + 11 > 50.

So n >= 46 in every case. Contradiction, and the inequality holds up to order 45.

## Step 4: a violating graph of order 46

Case (B) with a = 35, b = 31 is realised by a connected simple graph:
- Take vertices F0,...,F6. Subdivide once each of the 17 edges F_i F_{i+1}, F_i F_{i+2} (indices mod 7), F0F3, F1F4, F2F5. Add a vertex T joined to F6. Now every F_i has degree 5.
- Take a 21-cycle C0,...,C20 with the 10 chords C_i C_{i+10}, 1 <= i <= 10. Join T to C0.

It has 18 vertices of degree 2, 21 of degree 3 and 7 of degree 5, and x25 = 35, x33 = 31, x23 = 1. So
n = 46, m = 67, M1 = 72 + 189 + 175 = 436, M2 = 350 + 279 + 6 = 635, and

    M1/n = 436/46 > 635/67 = M2/m,   because 67*436 - 46*635 = 29212 - 29210 = 2.

Hence no N >= 46 has the property, and the maximum is 45.

## Checks

- `verify.py` (exact arithmetic, no solver) recomputes the coefficients in (2), enumerates every table (x_ij) of order at most 45 that satisfies (3), (5) and the divisibility in (1), and finds no violator. At order 46 it finds exactly one table, the one above; at order 47 also one, (n2, n3, n5) = (13, 29, 5) with x25 = 25, x33 = 43, x23 = 1. It also builds the 46-vertex graph and checks it. The uniqueness of these tables is a computation, not part of the Lean proof.
- `solution.lean` proves `Statement`: 45 is the greatest element of the set of n for which every connected graph with minimum degree 2, maximum degree 5 and order at most n satisfies M1/n(G) <= M2/m(G) in the rationals. Axioms: propext, Classical.choice, Quot.sound.

## Prior art and what remains uncertain

- The counterexample of Hansen and Vukicevic with 46 vertices and 110 edges is a different graph. According to a search extract of their paper it has edge types (3,10), (5,5), (5,10), (3,5), so its maximum degree is 10. The equality of the two orders is a coincidence.
- The bicyclic counterexamples in arXiv:1104.4262, some with fewer vertices, have a vertex of large degree and lie outside the class.
- Searches found no earlier answer. Not opened because the hosts are blocked here: the journal version, the Hansen-Vukicevic paper, and the preprint of A. Ghalavand and S. Klavzar, *On the Classical Zagreb Indices Conjecture of Graphs* (September 2026). Extracts of that preprint speak of graphs whose minimum degree is at least half the order. **It should be read before any claim of priority.** Zenodo, Semantic Scholar and the Palomar registry were not searched.

## References

1. A. Ghalavand, arXiv:2509.07434; MATCH Commun. Math. Comput. Chem. 96 (2026) 441-452.
2. P. Hansen, D. Vukicevic, Comparing the Zagreb indices, Croat. Chem. Acta 80 (2007) 165-168 (extract only).
3. A. Ghalavand, S. Klavzar, On the Classical Zagreb Indices Conjecture of Graphs, preprint, 2026 (extract only).
4. On comparing Zagreb indices, arXiv:1104.4262.
