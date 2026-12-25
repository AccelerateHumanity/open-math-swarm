# Notes (route A, in progress)
Lemma A (proved): for every graph, sum_{i<=k} lambda_i <= |E| + k/2 + (1/2) sum_{i<=k} d_i  (no cap).
P = projection on top k eigenvectors, p_i=P_ii. For an edge, a=1-(p_i+p_j)/2: -2P_ij <= P_ij^2/a + a, and 1/a <= (1/(1-p_i)+1/(1-p_j))/2,
so sum_E (p_i+p_j-1-2P_ij) <= (1/2)sum d_i p_i + (1/2) sum_i sum_{j~i} P_ij^2/(1-p_i) <= (1/2) sum_{i<=k} d_i + k/2. (sum_{j!=i}P_ij^2 = p_i(1-p_i)).
With Brouwer's bound: Conjecture holds unless d_1>k and d_k<k.
Induction: joining a dominating vertex and raising k by 1 preserves slack exactly.
LP dual form (numerically true, 0 = max): for every projection P (rank k,P1=0), H with |H|=r<k, t in [0,k] there is theta in [0,1]^V, theta_H=0:
 sum_{i<j}(P_ii+P_jj-2P_ij-1-(theta_i+theta_j)/2)_+ <= (1/2)[k(t+1)+r(k-t)-t sum theta].
KEY GUESS (numerically true, tight): write P=P0+P1, P0 = projection on {x in Im P : x_H=0} (rank m>=k-r), theta=diag P0. Then
 sum_{i<j}(P_ii+P_jj-2P_ij-1-(theta_i+theta_j)/2)_+ <= k(r+1)/2.  m=0 is Kothari-Tudose, r=0 is Lemma A. This implies Conjecture 7.1.
P0 may be ANY subprojection of P (numerically). Idea: M''=a1+a0/2-1 satisfies the Kothari-Tudose routing inequality with N'=C-2P1-P0 (norm<=1), v=nC(phi+theta/2);
testing x=phi=diag P1 in routing (cert2.py).
cert4.py: routing certificate with BEST x (LP) holds numerically for M_alpha = a1+alpha*a0/2-1, alpha=0,1,2. Need explicit x. alpha=2 (K-T's own M): claim becomes
 sum_{i<j}[(a_ij-1-(th_i+th_j)/2)_+ + |x_i-x_j| min(p_j-P_ij,1-p_i+P_ij)] <= k(r+1)/2 (x_i>=x_j).
c5.cpp: alpha=2, x=phi^2/(2(1-theta)) nearly/perhaps works. Write al=p_i-P_ij=al1+al0, be=p_j-P_ij=be1+be0 (0=P0 part). K-T sum_{i<j} al*be = k(k+1)/2 and
sum_{i<j} (al1*be+al*be1)/2 = r(k+1)/2, sum_{i<j} theta_ij^2 (1/(1-th_i)+1/(1-th_j))/2 <= m/2; total = target k(r+1)/2.
Try POINTWISE: (al+be-1-thbar)_+ + y min(be,1-al) <= (al1 be+al be1)/2 + theta_ij^2 avg(1/(1-th)).   (pt.py)
Better pointwise candidate with exact sum: G=(al1 be+al be1)/2 + (th_ij/2)[(P_ij-phi_i)/(1-th_i)+(P_ij-phi_j)/(1-th_j)].
(The LP over x in cert4 is trivial by homogeneity: x->0. x only matters as proof help.)
pt2.py: exact-sum family G=(phi_i p_j+phi_j p_i)/2-(phi_i+phi_j)P_ij+phi_ij^2+(B_i+B_j)phi_ij th_ij+(C_i+C_j)th_ij^2, C(1-th)<=1/2+phi(B-1/2).
lpf.py: LP over arbitrary vertex functions x,a,b,A,B,C of (phi,theta) deciding if any pointwise certificate of this quadratic type exists.
lpf: tiny violation .004 -> add PSD kernels (Gram: sum K_ij theta_ij >=0 etc.). sdp.py
