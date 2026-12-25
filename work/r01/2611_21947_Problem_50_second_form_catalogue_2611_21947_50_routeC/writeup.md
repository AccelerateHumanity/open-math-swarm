# Problem 50 (second form) of arXiv:2611.21947, route C

**Verdict: duplicate.** Route A settled the question first; its Lean proof was accepted as
`own_arXiv_2611_21947_Problem_50_cf00ae0b`. This file records a second argument, which gives explicit constants.
`draft.lean` holds it in Lean: it compiles without `sorry` in the checker's probe mode, but was not submitted.
The Lean parts from the core inequality to the few-point decomposition come from route B's working files (with
repairs to `ader` and `hull_compact`); the passage from norms to bodies and the final statement are route C's.
Routes B and C are therefore not independent. In Lean the statement is existential in the constants; the values
200 and 1/10000 are the witnesses in its proof.

**Theorem.** If K is a centrally symmetric convex body in R^3, 0 < e <= 1/10000 and d(K,B) >= sqrt3 - e, then
min{d(K,octahedron), d(K,cube)} <= 1/(1-100e) <= 1 + 200e.

**Proof.** Centre K at 0 and apply an optimal linear map, so that B in K in dB with d minimal. Then d >= d(K,B).

1. (Ader.) Let Z be the unit vectors z in bd K, and Y the unit vectors y with dy in K. For z in Z, K lies in
   {|<z,x>| <= 1}; so d|<z,y>| <= 1 for y in Y. Minimality of d and separation in the 6-dimensional space of
   symmetric matrices give 0 in conv({yy^T} u {-zz^T}). By Caratheodory 7 points suffice, and taking traces both
   sides have equal weight: Q = sum l_j y_j y_j^T = sum m_i z_i z_i^T with trace 1.
2. At most 7 points in all, so one side has at most 3. Call these a_1,a_2,a_3 (weights m_i, repeated points with
   weight 0 allowed) and the other side b_j (weights l_j).
3. Put X_ij = d<a_i,b_j>, |X_ij| <= 1. Then d^2 tr Q^2 = sum m_i l_j X_ij^2 <= 1, and tr Q^2 >= 1/3, so d^2 <= 3.
   With k = e one has d^2(1+3k) >= 3, hence tr Q^2 <= 1/3 + k. Since
   tr Q^2 = sum m_i^2 + 2 sum_{i<j} m_i m_j <a_i,a_j>^2, all m_i >= 3/10 and |<a_i,a_j>| <= 1/40.
   Also sum_i m_i (1 - sum_j l_j X_ij^2) <= 3k, so sum_{i,j} l_j (1 - X_ij^2) <= 10k, while for i != i'
   |sum_j l_j X_ij X_i'j| = d^2 |a_i^T Q a_i'| <= 3/50.
4. Every sign pattern s occurs: some j has |sum_i s_i X_ij| > 3 - 100k. Otherwise, with u_j = sum_i s_i X_ij, the
   elementary inequality 100k(u_j^2 - 1) <= 8 sum_i (1 - X_ij^2) averaged over j gives
   100k(3 - 10k - 18/50 - 1) <= 80k, which is false. For such j all s_i X_ij have one common sign and modulus
   >= 1 - 100k. Hence for all t in R^3 some j has |sum_i t_i X_ij| >= (1 - 100k) sum |t_i|.
5. If the a_i are in Z: L x = (<a_i,x>)_i maps K into the cube, and by step 4 and separation L K contains
   (1-100k) times the cube, so d(K,cube) <= 1/(1-100k).
   If the a_i are in Y: the octahedron conv{+-d a_i} lies in K, and step 4 gives
   ||sum t_i d a_i||_K >= (1-100k) sum |t_i|, so K lies in (1-100k)^{-1} times it. QED

**Remains uncertain.** Zenodo, Palomar and Semantic Scholar could not be searched; web results were extracts.
The constants are not optimised.

**References.** arXiv:2611.21947 (Problem 50); Grundbacher-Kobos, arXiv:2407.08829 (equality case, Ader
decompositions; asks the same question); arXiv:2607.27041 (introduction only: symmetric stability known for n=2).
