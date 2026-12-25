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
