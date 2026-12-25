# Linear stability near sqrt(3) for the Banach-Mazur distance to the ball in dimension 3 (route B)

**Source.** M. Lassak, S. J. Szarek, arXiv:2611.21947, Problem 50.
**Verdict: duplicate.** Route A has an accepted Lean proof of the linear form (`own_arXiv_2611_21947_Problem_50_cf00ae0b`).
This file records a shorter argument with an explicit constant. Route C's writeup uses the same argument and builds on
the Lean lemmas from this folder, so B and C are not independent.

**Theorem.** Let K be a centrally symmetric convex body in R^3, 0 < e <= 1/10000, d_BM(K,B) >= sqrt3 - e. Then
min{d_BM(K,B_1^3), d_BM(K,B_inf^3)} <= 1/(1-100e) <= 1 + 200e.
For every e > 0 the minimum minus 1 lies in [0, 50000 e]. (Constants are not optimised.)

## Proof

Move the centre to 0. By compactness there is an optimal linear position: a norm g with unit ball a linear image of K,
g(x) <= |x| <= d g(x), d minimal over linear maps. Then d >= d_BM(K,B) >= sqrt3 - e. Put
Y = {|y|=1, d g(y)=1} and Z = {|z|=1, g(z)=1}.

1. *Contact.* For z in Z, |<z,x>| <= g(x) for all x: from 1 = g(z) <= |z-sx| + s g(x), squaring and s -> 0 gives
   <z,x> <= g(x); use -x too. Hence |d<z,y>| <= 1 for y in Y, z in Z.
2. *Ader's condition.* For each linear A some y in Y, z in Z satisfy <y,Ay> >= <z,Az>. By minimality of d, for each t > 0
   the maximiser y_t of |x+tAx|/g(x) and the minimiser z_t on the sphere satisfy
   |y_t+tAy_t| g(z_t) >= d |z_t+tAz_t| g(y_t). As d g(y_t) >= 1 >= g(z_t), |y_t+tAy_t| >= |z_t+tAz_t|. Square, divide by t
   and pass to a limit along t -> 0; the limit points lie in Y and Z.
3. *Seven points.* By 2 and separation in the 6-dimensional space of symmetric matrices,
   0 is in conv({yy^T} u {-zz^T}). Caratheodory gives at most 7 points; traces show both sides have equal weight. After
   scaling, Q = sum l_j y_j y_j^T = sum m_i z_i z_i^T with weights summing to 1. One side has at most 3 points.
   Call them a_1,a_2,a_3 (weights m_i, padding with weight 0), the others b_j (weights l_j). X_ij = d<a_i,b_j> is in [-1,1].
4. *Energy.* d^2 tr Q^2 = sum m_i l_j X_ij^2 <= 1 and tr Q^2 >= sum m_i^2 >= 1/3, so d^2 <= 3. Also d^2(1+3e) >= 3, so
   tr Q^2 = sum m_i^2 + 2 sum_{i<k} m_i m_k <a_i,a_k>^2 <= 1/3 + e. Hence m_i >= 3/10, |<a_i,a_k>| <= 1/40,
   sum_{i,j} l_j (1-X_ij^2) <= 10e, and |sum_j l_j X_ij X_kj| = d^2|<a_i,Qa_k>| <= 3/50 for i != k.
5. *All sign patterns occur.* Let s be signs, u_j = sum_i s_i X_ij, h = 100e. If |u| <= 3-h, X in [-1,1]^3, then
   h(u^2-1) <= 8 sum_i(1-X_i^2). If this held for all j, averaging would give 100e(3-10e-18/50-1) <= 80e, false.
   So some j has |u_j| > 3-h, i.e. all s_i X_ij have one sign and modulus >= 1-h. Consequently
   (*) for every t in R^3 some j has |sum_i t_i X_ij| >= (1-h) sum |t_i|.
6. *Conclusion.* If the a_i are in Z, x -> (<a_i,x>)_i maps {g<=1} into the cube, and (*) with separation shows the image
   contains (1-h) cube. If the a_i are in Y, the octahedron conv{+-d a_i} lies in {g<=1}, and (*) with step 1 gives
   g(sum t_i d a_i) >= (1-h) sum |t_i|, so {g<=1} lies in (1-h)^{-1} times it.
7. *Larger e.* octahedron, cube and B are within bounded ratios and d <= sqrt3, so the minimum is at most 6. QED

## Lean

LEANSTATUS

## Prior art and limits

arXiv:2407.08829 (Grundbacher, Kobos) proves the n=3 equality case, has stability only for n=2, asks the same question and
suggests Ader decompositions. arXiv:2607.27041 and arXiv:2602.14847 were only searched by keyword. Web results were extracts.
Zenodo, the Palomar registry and Semantic Scholar could not be reached.
