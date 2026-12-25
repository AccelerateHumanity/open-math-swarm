# Maximum edge sum peripherality of bipartite graphs

**Source.** L. Tang, *Extremal Bounds on Peripherality Measures*, arXiv:2306.15702, Conjecture 4.6.

**Statement.** n_G(u,v) is the number of vertices z with d(z,u) < d(z,v), and
espr(G) = sum over edges uv of the sum over x not in {u,v} of n_G(x,u) + n_G(x,v).
Conjecture: the maximum of espr(G) over bipartite n-vertex graphs is n^4/8 - O(n^2).
The paper proves this for diameter at most 3.

**Verdict.** True (proved below; Lean proof accepted, id own_arXiv_2306_15702_Conjecture_4_6_c0d9122e). For every bipartite graph G with n vertices

    espr(G) <= n^4/8 - 2|E(G)|,

and the balanced complete bipartite graph has espr = 2q(q-1) with q = floor(n^2/4), which is at least
n^4/8 - n^2. The result holds for connected graphs, and for all bipartite graphs with d = infinity
between components. `solution.lean` formalizes the statement (both readings) and the proof, with
upper bound n^4/8 (the term -2|E| is only proved in this text).

## Notation

Colour classes A, B (a class is fixed in advance if G is disconnected), a = |A|, b = |B|, n = a+b,
E = |E(G)|. For y in A write D(x) = d(x,y), d_x for the degree, c_x = b - d_x for x in A and
c_x = a - d_x for x in B (number of non-neighbours on the other side).
S = A \ {y}; W = the c_y vertices of B not adjacent to y. A vertex u in S is *far* from y if it has no
common neighbour with y. This relation is symmetric. Non-far u in S have D(u) = 2; far u have D(u) > 2.

## Step 1: a bound for one y and one edge

Exchanging the sums, espr(G) = sum over y and over edges uv of R(y,uv), where

    R = #{x: D(x)<D(u)} + #{x: D(x)<D(v)} - [D(u) differs from D(v)].

(The last term removes x = u and x = v.) Let y in A and let uv be an edge with u in A, v in B. Then

    R <= [u != y](1+d_y) + (1 if v~y, else n) - 1 + [u far](k(u) + p(u,v)),   (1)

    k(u)   = #{x in S: D(x)<D(u)} - #{x in S: D(x)>D(u)},
    p(u,v) = #{x in W: D(x)<D(u)} - #{x in W: D(x)>=D(v)}.

* u = y: R = 0 + 1 - 1 = 0, and the right side is 0.
* u not far, v ~ y: D(u)=2, D(v)=1, R = (1+d_y) + 1 - 1, equality.
* u not far, v not adjacent to y: 2 < D(v) <= 3. No vertex of W has D < 3, so
  R <= (1+d_y) + (1+(a-1)+d_y) - 1 = 2d_y + a <= d_y + n, because d_y <= b.
* u far: then v is in W. The first count is 1 + d_y + #{S: D<D(u)} + #{W: D<D(u)}, the second is
  n - #{S: D>=D(v)} - #{W: D>=D(v)}. So right side minus R equals
  #{S: D>=D(v)} - #{S: D>D(u)} - 1 + [D(u) differs from D(v)]. If D(u) differs from D(v) this is >= 0, as
  D(v) <= D(u)+1. If D(u) = D(v) (only possible when both are infinite), u itself is in the first set
  and not in the second, so it is >= 0 too.

## Step 2: summing the main terms

Every edge has exactly one end u in A. Summing (1) without the far terms over the edges gives
(1+d_y)(E-d_y) + s_y + n(E-s_y) - E, where s_y is the sum of the degrees of the neighbours of y.
Write D_A, D_B for the sums of squared degrees over A and B; the sum of s_y over y in A is D_B. Hence the
sum over y in A is E^2 - E + naE - D_A - (n-1)D_B. Adding the same for B,

    espr(G) <= 2E^2 - 2E + n^2 E - n(D_A+D_B) + X_A + X_B,   (2)

where X_A is the sum over y in A and over u far from y of d_u k(u) + (sum over v~u of p(u,v)).

## Step 3: the p-part

Fix y and a far u. All neighbours of u are in W. Let z = #{W: D<D(u)}, s = #{W: D>=D(u)}, z+s = c_y.
Let l, e, h be the numbers of neighbours v of u with D(v) <, =, > D(u); e+h <= s. Then p(u,v) is at most
z-s-l, z-s, z-h in the three cases (neighbours v below u all have the same D; those above also).
So the sum over v is at most l(z-s-l) + e(z-s) + h(z-h) <= (z+s)^2/4 = c_y^2/4:
if z >= s, then l(z-s-l) <= (z-s)^2/4 and
e(z-s) <= (s-h)(z-s), so the sum is at most (z-s)^2/4 + s(z-s) + h(s-h) <= (z-s)^2/4 + s(z-s) + s^2/4
= z^2/4 + zs/2 - s^2/2 <= (z+s)^2/4; if z < s, the first two terms are <= 0 and h(z-h) <= z^2/4.
There are at most a far vertices, so this part contributes at most a c_y^2/4 for each y.

## Step 4: the k-part

Fix y, c = c_y. For u far, N(u) lies in W, so d_u <= c <= b. Let F be the far set, f = |F| <= a, and
H = {u in F: k(u) > 0}, h = |H|. In the sum of k(u) over H the pairs inside H cancel, and each x in S \ H
contributes at most 1 per u, so the sum of k over H is at most h(a-h). For each far u

    4b d_u k(u) + a(c^2 - c_u^2) <= 4bc max(k(u),0) + ab(2c-b),

since c_u = b-d_u >= b-c. Summing,

    4b sum_F d_u k(u) + a sum_F (c^2 - c_u^2) <= 4bc h(a-h) + f ab(2c-b) <= (9/4) a^2 c^2.   (3)

Last step: if 2c >= b use f <= a and h(a-h) <= a^2/4: the value is at most a^2(3bc - b^2) <= (9/4)a^2c^2.
If 2c < b use f >= h: the value is at most bh(6ac - ab - 4ch). This is <= 0 if 6c <= b, and otherwise at most
a^2 b(6c-b)^2/(16c), so the claim is b(6c-b)^2 <= 36c^3, true because
32c^3 - b(6c-b)^2 = (2c-b)^2(8c-b).

Now sum (3) over y in A. As "far" is symmetric, the terms c_y^2 - c_u^2 cancel. With C_A = sum over A of c_y^2,

    X_A <= (9a^2/(16b) + a/4) C_A,   and likewise   X_B <= (9b^2/(16a) + b/4) C_B.   (4)

(If a = 0 or b = 0 there are no edges.)

## Step 5: the final inequality

Put E = ab(1-m), C_A = ab^2 g, C_B = a^2 b g'. Here 0 <= m <= 1, and m^2 <= g, g' <= m by Cauchy-Schwarz and
0 <= c_x <= (size of the other side). Since C_A = ab^2 - 2bE + D_A and similarly for B, (2) and (4) give
espr(G) <= n^4/8 - 2E - Q with

    Q = n^4/8 - 2a^2b^2(1-m)^2 - n^2 abm + ab g (nb - 9a^2/16 - ab/4) + ab g'(na - 9b^2/16 - ab/4).

Claim Q >= 0. Let a >= b. The coefficient of g' is >= 0, so replace g' by m^2.

*Coefficient of g >= 0.* Replace g by m^2. With q = ab, s = n^2 >= 4q,
Q >= s^2/8 - 2q^2(1-m)^2 - sqm + qm^2(7s/16 + 5q/8). Scale s = 1, so q <= 1/4:
this is (1-16q^2)/8 - q(1-4q)m + q(7/16 - 11q/8)m^2. It is nonnegative because the discriminant condition
q(1-4q) <= (1/2)(7/16 - 11q/8)(1+4q) reads 0 <= 7/32 - 13q/16 + 5q^2/4, whose discriminant is negative.

*Coefficient of g < 0.* Then a > 2b. Replace g by m, and write a = 2b + t, t > 0. The bound is

    b^4(17/8 - 3m/2 + 15m^2/8) + b^3 t(11/2 - 31m/4 + 103m^2/16) + b^2t^2(19/4 - 53m/8 + 19m^2/4)
      + bt^3(3/2 - 25m/16 + m^2) + t^4/8,

and each quadratic in m is positive. So espr(G) <= n^4/8 - 2E.

## Lower bound

In K_{k,n-k}, k = floor(n/2), q = k(n-k) = floor(n^2/4): for x not in {u,v}, one of n(x,u), n(x,v) is 1
and the other is the size of the side opposite to x. So each edge contributes 2q-2 and espr = 2q(q-1).
As q >= (n^2-1)/4 this is at least n^4/8 - n^2.

## Checks

`check.py` tests the bounds of Steps 2-4 and the final bound on all connected bipartite graphs with at most 7
vertices and on 4000 random ones with 8 to 22 vertices, and the inequality of Step 5 on a grid; there was no
violation. For 3 <= n <= 7 the maximum is exactly 2q(q-1). Whether this holds for every n is not proved here.

## Scope and prior art

The conjecture does not say whether graphs must be connected; both readings are covered. "n^4/8 - O(n^2)" is
proved in the strong form n^4/8 - n^2 <= max <= n^4/8. Searches (web, GitHub, trackers) found no earlier
solution. Zenodo, the Palomar registry and Semantic Scholar could not be reached, and two GitHub searches
were rate-limited.

## References

* L. Tang, Extremal Bounds on Peripherality Measures, arXiv:2306.15702.
* J. Geneson, S. Tsai, Peripherality in networks: theory and applications, arXiv:2110.04464
  (cited through the paper above, not read).
