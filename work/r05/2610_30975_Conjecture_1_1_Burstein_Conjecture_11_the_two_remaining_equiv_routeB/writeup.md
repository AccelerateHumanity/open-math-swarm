# The two remaining Destop-Wilf equivalences: 2314 ~ 3124 and 2431 ~ 3241

**Source.** Conjecture 1.1 of Z.-R. Zhang and H. Zhao, arXiv:2610.30975 (= Conjecture 11 of A. Burstein, arXiv:2306.08065).
Destop(pi) = {pi_i : i<n, pi_i > pi_{i+1}}.

**Theorem.** For all n and all S in [n], the numbers of pi in S_n with Destop(pi)=S avoiding
(A) 2314 and 3124 are equal; (B) 2431 and 3241 are equal.

With the published results (Zhou-Zang-Yan for 3142 ~ 3241 ~ 4132 and 2413 ~ 1423; Dong-Liu-Zhao and Zhang-Zhao for 2143 ~ 3421;
Zhang-Zhao for 1243 ~ 3412) this gives every equivalence asserted in the conjecture. The non-equivalences between classes are finite checks
that Burstein made; they are not redone here.

**Verdict.** Complete proof below. `verify.py` checks the four models against brute force for all S and n <= 7, and the two final
functional equations on all words of length <= 6.

## 1. Reduction to insertion of the least letter

By inclusion-exclusion it is enough to count avoiders with Destop(pi) *contained in* S. Build pi by inserting n, n-1, ..., 1.
The inserted letter i is the least one present. The letter just left of i becomes a descent top and stays one for ever. Hence
Destop(pi) is contained in S iff nothing is ever inserted immediately after a letter outside S. A *gap* is named by the letter on its left
(or 0 for the leftmost gap). It is *active* if it is 0 or its letter is in S, and inserting i there does not create the pattern.
A gap that is not active never becomes active later. Put e=1 (letter x) if i is in S and e=0 (letter y) if not.
For a gap g let P(g), Q(g) be the sets of letters left and right of g. Since i is least it can only play 1, so g is dead iff

* 2314: some b<c in this order in P(g), and some d>c in Q(g);
* 3124: some c in P(g), and b<c<d with b before d in Q(g);
* 2431: P(g) contains 132;   3241: P(g) contains 213.

In (A) the rightmost gap is never dead for pattern reasons. An insertion there gets the letter X (whether or not i is in S; if i is not in S
the rightmost gap is closed from then on, so no X follows). In (A), "gap" below means a gap that is not the rightmost one.
The admissible words in {x,y,X} depend only on S, so for (A) it suffices that for every word w the two patterns have equally many
insertion histories with word w. For (B) the word in {x,y} is determined by S.

**Transfer systems.** List the active gaps from left to right. Inserting at g (g stays, a new gap comes after i iff e=1):

* **3241.** Flag h if all letters between h and any later active gap are < min P(h) (this does not depend on the later gap). The state is the
  flag list (first flag true). At g: keep the gaps up to g, set the flag of g to true, append e + N unflagged gaps, where N is the number of gaps
  right of g if g is flagged, and N=0 if not.
* **2431.** Flag h if there is a descent of the word at h. At g: keep the gaps up to g, set the flag of g, append e+N unflagged gaps, where N is the number of
  gaps right of g up to and including the first flagged one.
* **3124.** For h <= g, rel(h,g) means P(h) > Q(g) elementwise. State: a flag list with first flag true; rel(h,g) holds iff some flagged f has h <= f <= g.
  At g, with c(g) the last flagged gap <= g: keep the gaps up to c(g), then append e + #{gaps right of g} unflagged gaps.
  X appends one flagged gap.
* **2314.** For j < h, rel(j,h) means that all letters between j and h are greater than all of Q(h). At g: keep all gaps up to g, append
  e + #{h>g : rel(g,h)} gaps. Afterwards rel is unchanged among the old gaps up to g, true among the appended ones, false between the two groups.
  X appends one gap h with rel(j,h) for all j.

*Proof.* Only patterns using i as least letter are new, and i is smaller than everything. For instance in 3241 a gap h>g dies iff i plays 1
in a 213 inside P(h), i.e. some c in P(g) and some d between g and h have c<d; that is the failure of the relation of g to h. A gap
h <= g is untouched. For the new flags: h<g keeps its flag, because letters between g and a surviving h' are less than g (as g is in P(g));
g has all later gaps related; any later gap has i in its prefix, hence is related to nothing later. In 3124 a gap h <= g dies iff i plays 2, i.e.
some c in P(h), d in Q(g) have c<d, i.e. not rel(h,g); gaps right of g survive, and have i in their prefix and a letter > i to
the right, so they are related to no gap at or after them. In 2314 a gap h>g dies iff i plays 2, i.e. some letter c between g and h is less than some
letter of Q(h), i.e. not rel(g,h); i lies between old and new gaps and is less than any letter right of h. In 2431 a gap h>g dies iff i plays 1 in a 132,
i.e. there is a descent strictly between g and h. The remaining checks are the same kind. QED

## 2. Notation

Ser = formal series over Z in noncommuting letters x, y (and X). For a transfer system and a state s let W(s) be the sum of (number of histories from s
with word w)·w. Then W(s) = 1 + sum over letters l and possible insertions of l·W(new state), and this determines W, by induction on word length.
A *column* is a sequence c=(c_0,c_1,...) in Ser, with right multiplication by Ser; S is the shift (Sc)_n=c_{n+1}; 1 is the constant column.
A series with constant term 1 is invertible. All the operators below are additive and right-linear.

## 3. Proof of (B)

**3241.** For a state s write |s| for the number of gaps after the first. For a column c let G(s,c) be the series of histories from s in which
the history that stops in state s' is weighted by c_{|s'|}: G(s,c) = c_{|s|} + sum of l·G(new state,c). Let (r) be the state with one flag followed by r
unflagged gaps, V_r c = G((r),c), and
(Rc)_r = c_r + x V_{r+1}c + y V_r c.
So (Rc)_r counts the histories from (r) that stop or begin at the flagged gap. Put K = V_0 1 = W((0)), which is the series of all 3241-histories.
Let Y_k c = V_k c - (Rc)_k: the histories from (k) that begin at one of the k unflagged gaps.

(1) **V_{r+k}c = V_r(S^k c + 1·Y_k c).** More generally, let s be any state and s^{+k} the state with k unflagged gaps inserted right after its first gap.
Then G(s^{+k},c)=G(s,S^k c+1·Y_k c). Induct on word length: an insertion at the first gap, or at any gap other than the k special ones, gives (new s)^{+k};
an insertion at a special gap keeps only the first gap and the special ones up to it, and appends e gaps, whatever s was, so these insertions contribute Y_k c; stopping gives c_{k+|s|}.

With r=0: K Y_k c = V_k c - V_0(S^k c). (2)

(3) **(S^k R c)_b = (R S^k c)_b + ((R1)_b - 1) Y_k c**, from the definition of R and (1).

(4) **V_{k+1}c - V_k c = V_0(S^{k+1}Rc) - V_0(S^k c).** By definition V_{k+1}c-V_kc = (Rc)_{k+1}-(Rc)_k + xG(s_1,c)+yG(s_0,c), where s_e is the state with flags
true, k times false, true, e times false. If a child state (e) sits on top of (k), stopping, acting at the lower flagged gap, or acting at its k
unflagged gaps contributes (Rc)_{k+1+b}+Y_k c, when the child state has b further gaps. So G(s_e,c)=V_e(d), d = S^{k+1}Rc+1·Y_kc. As d_0+xV_1d+yV_0d = V_0 d, we get
V_{k+1}c-V_kc = V_0(S^{k+1}Rc) + K Y_kc - Y_kc - (Rc)_k = V_0(S^{k+1}Rc)+KY_kc - V_kc, and (2) gives (4).

Put c^{(0)}=1, c^{(m+1)} = S R c^{(m)}, f_m = V_0c^{(m)}, phi_{m,k}=V_k c^{(m)}, a_{m,k}=V_0(S^kc^{(m)}), u_{m,k}=phi_{m,k}-a_{m,k} = K Y_k c^{(m)}.
Note f_0=K, a_{0,k}=K, u_{m,0}=0. Then

(i) a_{m,k} = f_m + sum_{i<m} (f_{i+1}-f_i) K^{-1} u_{m-1-i,k};   (ii) a_{m+1,k} = a_{m,k}+phi_{m,k+1}-phi_{m,k}.

(ii) is (4). For (i): by (3), S^kc^{(m+1)} = S S^k R c^{(m)} = SR(S^kc^{(m)}) + (c^{(1)}-c^{(0)}) K^{-1}u_{m,k}, since SR1=c^{(1)}. Iterate down to S^kc^{(0)}=c^{(0)}, and apply V_0.

Let t be a central variable, F=sum f_m t^m, a_k, phi_k, u_k the generating functions over m, and B=FK^{-1}. From (i)
a_k = F + ((1-t)B - 1)u_k, so phi_k = F+(1-t)Bu_k. From (ii) a_k - K = t(a_{k+1}+u_{k+1}-u_k). Together, with Z_k = (1-t)u_k+K,

(B-1) Z_k = t B Z_{k+1},   Z_0=K.

[Check: a_k-K+tu_k = F-K+(1-t)(B-1)u_k = (B-1)Z_k, using BK=F; and t(a_{k+1}+u_{k+1}) = t(F+(1-t)Bu_{k+1}) = tBZ_{k+1}.]
B has constant term 1 in t, hence is invertible; so Z_k=Y^kK with tY = 1-B^{-1}, and phi_k = F + B(Z_k-K) = B Z_k = B Y^k K. Therefore

sum_{k>=0} t^k phi_k = B(1-tY)^{-1}K = B·B·K = F K^{-1} F.   (5)

Finally f_a is the value W of the path state, i.e. a+1 flagged gaps: one lower flagged gap acts as SR on columns. An insertion at gap number j (0<=j<=a) of the path leads to j flagged gaps
below a state (a-j+e), of value phi_{j,a-j+e}. So f_a = 1+sum_{j=0}^{a}(x phi_{j,a-j+1}+y phi_{j,a-j}), and by (5), comparing coefficients
(sum_{k>=1}t^{k-1}phi_k = (F-K)K^{-1}F/t because phi_0=F=KK^{-1}F):

**f_a = 1 + sum_{p=0}^{a} (x f_{a+1-p} + y f_{a-p}) K^{-1} f_p, f_0=K.**   (6)

**2431.** A state is determined by the lengths a_1,...,a_k of its runs from left to right (a_i = number of steps from one run start to the next flagged gap,
a_k = steps to the last gap). Claim: W(a_1,...,a_k) = f_{a_k}K^{-1}f_{a_{k-1}}K^{-1}...K^{-1}f_{a_1}. A zero entry may be dropped consistently, as f_0=K.
Verify the defining recursion. An insertion at offset p of the top run (0<=p<=a_k) gives runs (...,p,a_k-p+e). With V' the product for a_1,...,a_{k-1},
these contribute (f_{a_k}-1)K^{-1}V' by (6). Lower insertions are those from the state (a_1..a_{k-1}) except the ones at its last gap; the latter contribute (xf_1+yf_0)K^{-1}V' = (K-1)K^{-1}V'
((6) with a=0). By induction on k the lower insertions contribute V'-1-(K-1)K^{-1}V' = K^{-1}V'-1. The sum with the 1 for stopping is f_{a_k}K^{-1}V'. (For k=1 it is (6).)
So the series of 2431-histories is W((0)) = f_0 = K, the same as for 3241. This proves (B).

## 4. Proof of (A)

**3124.** A state is a composition (r_1,...,r_k): the i-th part is a flagged gap and r_i-1 unflagged gaps. Let R_i=r_i+...+r_k. Insertion at the s-th gap of part i
gives (r_1,...,r_{i-1},R_i-s+1+e), 1<=s<=r_i; X appends a part 1. As before G(s,c) is the series with stopping weight c_{|s|}, |s| = number of gaps. Let
j(c)=G(empty,c), Phi_r c=G((r),c), Phi_0 c := j(c), and
(E_rc)_b = c_{r+b}+sum_{s=1}^r (xPhi_{r+b-s+2}c + yPhi_{r+b-s+1}c), E=E_1.
An insertion in the bottom part r_1 depends on the rest only through its size. So, by induction on word length,

(1) G((r_1,...,r_k),c)=G((r_2,...,r_k),E_{r_1}c), in particular Phi_rc=j(E_rc).

From the definition E_{r+1}c = E_rc + S^r(E-1)c, whence
(2) **j(S^k E c)-j(S^kc) = Phi_{k+1}c-Phi_kc.**

Let D be the series with D = 1+j(h), h_b=(xD+y)D^{b+1}. It exists and is unique, because the words of length <= l in j(h) involve only words of length < l of D. Note S^kh = hD^k, so
1+j(sum_{s=1}^r (b -> h_{r+b-s})) = 1+(D-1)(1+D+...+D^{r-1}) = D^r. (3)

*Uniqueness principle.* If series T_r (r>=0) satisfy T_r = T_0+j(b -> sum_{s=1}^r (xT_{r+b-s+2}+yT_{r+b-s+1})) for r>=1, then T_r=D^rT_0. Indeed D^rT_0 satisfies the same system by (3), and the system determines all T_r from T_0 by
induction on word length. Two applications:
(4) Phi_r 1 = D^rK with K=j(1) = W(empty) [as Phi_r1 = j(E_r1)]. Hence K = 1+X Phi_1 1 = 1+XDK.
(5) Phi_{r+k}c - Phi_r(S^kc) = D^r(Phi_kc-j(S^kc)) [take T_r to be the left side: E_{r+k}c-E_rS^kc = (E_kc-S^kc)+sum_{s=1}^r(x T_{r+b-s+2}+yT_{r+b-s+1}), and j(E_kc-S^kc)=T_0].
From (5): (6) **S^kEc = E S^kc + h·(Phi_kc-j(S^kc)).**

Put h^{(m)}=E^mh, n_m=j(h^{(m)}), a_{m,k}=j(S^kh^{(m)}), phi_{m,k}=Phi_kh^{(m)}, u=phi-a. Then n_0=D-1, a_{0,k}=(D-1)D^k, u_{m,0}=0, and
(i) a_{m,k}=n_mD^k+sum_{i<m}n_iu_{m-1-i,k} (iterate (6));   (ii) a_{m+1,k}=a_{m,k}+phi_{m,k+1}-phi_{m,k} (by (2)).

With generating functions in a central t over m, and N=1+sum n_mt^m (so N(0)=D), put Z_k=D^k+tu_k. (i) says a_k=(N-1)Z_k.
(ii) says a_k-(D-1)D^k = t(a_{k+1}+u_{k+1}-u_k). With M=1-t+tN this becomes

N Z_k = M Z_{k+1},  Z_0=1.

[(N-1)Z_k-(D-1)D^k+tu_k = NZ_k - D^{k+1}, and t a_{k+1}+tu_{k+1} = t(N-1)Z_{k+1}+Z_{k+1}-D^{k+1} = MZ_{k+1}-D^{k+1}.] So Z_k=(M^{-1}N)^k, and N, M commute. Also t phi_k = ta_k+tu_k = MZ_k-D^k.

First-letter recursion for n_m = j(E^mh) = G((1^m),h) [by (1)], using G((1^p,r),h)=Phi_rh^{(p)}:
n_m = (xD+y)D^{m+1} + X n_{m+1} + sum_{p<m}(x phi_{p,m-p+1}+y phi_{p,m-p}).
Now sum_m t^m(D^{m+2}+sum_{p<m}phi_{p,m-p+1}) = sum_{k>=2}t^{k-2}(D^k + t phi_k) = sum_{k>=2}t^{k-2}MZ_k = N^2M^{-1}(1-tM^{-1}N)^{-1} = N^2(M-tN)^{-1} = N^2/(1-t).
The y-sum is sum_m t^m(D^{m+1}+sum_{p<m}phi_{p,m-p}) = sum_{k>=1}t^{k-1}MZ_k = N + tN^2/(1-t). Hence

**N = 1 + yN + (x+ty)N^2/(1-t) + X(N-D)/t.**   (7)

**2314.** Define A(t)=sum A_qt^q=(1-t+tN)/(1-t) and p(t)=sum p_kt^k=1-N^{-1}. So A_0=1, p_0=1-D^{-1}. Then
(8) A_q=1+sum_{i=1}^q p_{q-i}A_i, because 1/(1-t)+p(A-1) = (1+(1-N^{-1})tN)/(1-t) = A;
(9) p_k = xA_{k+1}+yA_k+XDp_{k+1}: multiply (7) on the right by N^{-1}; note (A-1)/t = N/(1-t), and D(p-p_0)/t = D(D^{-1}-N^{-1})/t=(1-DN^{-1})/t.

For a state F (a list g_1<...<g_m of gaps with rel), anc_F(j)=#{h>j : rel(g_j,g_h)} and F_j = the first j gaps, define V(F) by
V(F)=K+sum_{j=1}^m p_{anc_F(j)}V(F_j).
The term j=m is p_0V(F), and 1-p_0=D^{-1} is invertible, so this is a legitimate recursion on m; V(empty)=K. Two facts:
(a) if P_q (q gaps, mutually related, unrelated to F) is appended to F, the value is A_qV(F): by induction on q it is V(F)+sum_{i=1}^q p_{q-i}A_iV(F) = A_qV(F) by (8);
(b) after X (the state F+): V(F+) = D(K+sum_j p_{anc_F(j)+1}V(F_j)), as the new gap has no later gap and is related to all.
The defining recursion of W holds for V:
1+X V(F+)+sum_j (xV(F_j,P_{anc(j)+1})+yV(F_j,P_{anc(j)})) = 1+XDK+sum_j (XDp_{anc(j)+1}+xA_{anc(j)+1}+yA_{anc(j)})V(F_j) = K+sum_j p_{anc(j)}V(F_j) = V(F),
by K=1+XDK and (9). So W(empty)=V(empty)=K, the same series as for 3124. This proves (A). QED

By-product: in (A) the pair (Destop, set of right-to-left maxima) is jointly equidistributed, since X marks the right-to-left maxima.

## 5. Status and what remains uncertain

* The route A run of this project proved the same two equivalences by a different and shorter argument, and its Lean file was accepted by the checker
  (id own_arXiv_2610_30975_Conjecture_1_1_Burste_868a1e4a). The proof above was found separately and is not formalized; it is a second proof by functional equations.
* The final equations were tested by computer (`verify.py`); the intermediate identities were derived by hand and not tested one by one.
* Prior art is not fully cleared. A public tracker lists pull request 55473 of lefttosolve2/open-math-agents (29 November 2026), titled "proof, outcome known", on Burstein's
  paper arXiv:2306.08065. It could not be opened (rate limits), so it is not known which result of that paper it concerns.
* Zenodo, Semantic Scholar and the Palomar registry could not be searched. The paper of Zhou, Zang and Yan was not opened; its results are quoted from
  Theorem 18 of arXiv:2306.08065v6, which does not contain (A) or (B).

## References

* A. Burstein, Distribution of sets of descent tops and descent bottoms on restricted permutations, DMTCS 26:1 (2025), arXiv:2306.08065.
* R. D. P. Zhou, Y. Zang, S. H. F. Yan, Further refinements of Wilf-equivalence for patterns of length 4, JCTA 204 (2024) 105863.
* Y. Dong, L. L. Liu, T. Zhao, arXiv:2610.01077. Z.-R. Zhang, H. Zhao, arXiv:2610.30975.
