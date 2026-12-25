# Gamma(M_{A_n},0) = A_n for n >= 8 (routeB notes)

Source: arXiv:2311.04889, Proposition 6.2 and Remark 6.9.
Statement: for every n >= 8 the map x_h -> h is an isomorphism Gamma(M_{A_n},0) -> A_n.

Verdict: **duplicate**. RouteC's Lean proof was accepted by the checker as
`own_arXiv_2311_04889_Remark_6_9_2611980b`. RouteB submitted no Lean file.
Below is routeB's own argument. It is computer-assisted: Step 3 uses a GAP coset enumeration.
The accepted Lean proof does not use it.

Write Gamma for the group; s, t, w, a, b denote transpositions, X(st) = x_{st} for disjoint s, t.

**Step 1.** For transpositions s,t put p(s,t) = X(sw)X(wt), with w disjoint from s and t.
This does not depend on w:
- s,t disjoint: X(sw)X(wt) = X(st) by the triple relation, for every w.
- s = t: X(sw)^2 = 1 for every w.
- s,t share one point, w,w' disjoint: X(sw) = X(sw')X(ww') and X(wt) = X(ww')X(w't), so the products agree.
- s,t share one point, w,w' share one point: the four cover at most 3+3 = 6 <= n-2 points, so some w''
  is disjoint from all of them; apply the previous case twice.

**Step 2.** p(s,t)p(t,r) = p(s,r): three transpositions cover at most 6 <= n-2 points, so one w is disjoint
from all three, and X(sw)X(wt)X(tw)X(wr) = X(sw)X(wr). Hence p(s,s) = 1 and p(t,s) = p(s,t)^-1.

**Step 3.** If s,t share a point, p(s,t) = p(t, tst). Choose 6 points containing both supports and a transposition w off
them. The 15 elements u_s = X(sw), s on the 6 points, are involutions, commute when disjoint, with
u_s u_t = X(st) then, and satisfy u_ab u_cd u_ac u_bd u_ad u_bc = 1. The abstract group U_6 with these relations
maps onto S_6, and GAP (script `u6.g`) finds |U_6| = 720, so U_6 = S_6. Hence u_s u_t = u_t u_{tst}.

**Step 4.** S_n is presented by all transpositions with s^2 = 1 and st = t(tst). Send an even word
s1 s2 s3 s4 ... to p(s1,s2)p(s3,s4)... . Inserting ss changes nothing, at either parity, by Step 2.
Replacing st by t(tst) changes nothing at an odd position by Step 3 (disjoint case: X(st) = X(ts)).
At an even position one needs p(a,s)p(t,b) = p(a,t)p(tst,b), which by Step 2 is p(t,s) = p(tst,t), the inverse of the same identity.
So there is a homomorphism F: A_n -> Gamma with F(st) = X(st) for disjoint s,t.

**Step 5.** By the triple relation and induction on the number of 2-cycles, x_h is a product of X(st)'s
whose arguments multiply to h. So F(h) = x_h for all h of order 2, and F is onto. The canonical map composed with F
fixes all double transpositions, which generate A_n, so it is the identity. Hence F is an isomorphism. QED

The hypothesis n >= 8 is used in Steps 1-3; Gamma(M_{A_7},0) = 3.A_7 by the paper.

Limits: no human-readable derivation of Step 3 was found on this route. The prior-art search was incomplete:
GitHub was partly rate-limited; Zenodo, Palomar and Semantic Scholar were not reachable.
