Unreviewed notes (route C)
1. Pairwise relaxation (k in {i,j} only) is FALSE for the conjectured bound: 15 at a=b=4 (n=6), 21 at (4,5), 56 at a=b=5 (n=8). So k different from i,j is essential. (pairmis.cpp)
2. Ground set of size n=a+b-2, linear algebra proof, also skew (i<j only): over an infinite field of char 2 put omega = sum of alpha_e x_u x_v over edges e=uv
   of G={C_k}. D = contraction by omega, L^a -> L^(a-2) (L = exterior algebra on ground set). D^2 = contraction by omega^omega = 0 in char 2.
   M_ij = coefficient of (complement of B_j) in D(A_i) is nonzero iff A_i cap B_j is an edge; so M is triangular and
   |I| <= rank D_a <= C(n,a-2) - rank D_(a-2) = C(n,a-2)-C(n,a-4)+C(n,a-6)-... = N(a,b) (when D is exact in low degrees).
   OPEN: the generic projection for larger ground sets (omega does not descend).
3. Skew version is false for a=b=4 on 7 points (15 > 14), so a purely triangular argument cannot work for large ground sets.
4. Bernoulli(p) version is true and easy: for R random, events {A_i in R, B_i-C_i out} and {A_i-C_i in R, B_i out} are 2|I| disjoint events,
   so sum_i p^(a_i-2) q^(b_i-2) <= 1/(p^2+q^2) = 1/(1-2pq). Equality structures = partitions of the cube into paired subcubes (11<->00 flip on C_i).
   For such a structure F(x,y)=sum x^(k_i-2) y^(l_i-2) = 1/(1-2xy) + (1-x-y) g(x,y) and the count at (a,b) is N(a,b)+g_(a-2,b-2):
   a counterexample = structure with a positive coefficient in g.
