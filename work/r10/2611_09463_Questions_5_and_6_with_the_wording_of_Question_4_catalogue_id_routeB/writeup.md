# A characterisation of the real Banach spaces with Semrl's Properties B and C

Source: R. Wang, L. Tang, J. Luo, *Step-isometries on Banach spaces*, arXiv:2611.09463, Questions 5 and 6 with the wording of Question 4 (attributed there to P. Semrl, J. Funct. Anal. 280 (2021) 108961, Problems 5.2 and 5.3; Semrl's article itself could not be opened here).

## 0. Statement

X is a real Banach space. For dense A in X, f: A -> X is a *step-isometry* if floor||x-y|| = floor||f(x)-f(y)|| for x,y in A; *almost surjective* if some delta>0 satisfies: every y in X is within delta of f(A).

* Property B: for every dense A, every almost surjective step-isometry f: A -> X extends to a surjective affine isometry of X.
* Property C: the same for every step-isometry with dense image.

The questions ask to characterise the spaces with B, and those with C. Being "characterise" questions they are open-ended; the answer below is a condition on the dual unit ball alone, in which no step-isometry occurs.

**Notation.** B* is the closed unit ball of X*, always with the weak* topology; E = E_X = weak* closure of ext B*. E is compact, symmetric and norming (Krein-Milman), so X is isometrically a closed subspace of C(E) via x(p)=p(x). N={1,2,...}.

**Definition.** A *resonant pair* for X is (W,d) with W a nonempty relatively open subset of E\{0} and d: W -> N continuous (so locally constant) such that

* (R1) if p in W, r is a nonzero real and rp in E, then rp in W and d(p)=|r| d(rp);
* (R2) every f in C(E) that vanishes on E\W and satisfies f(rp)=r f(p) whenever p, rp in W, belongs to X (there is x in X with f(p)=p(x) on E).

**Theorem 1.** For every real Banach space X the following are equivalent:
(1) X has Property B; (2) X has Property C; (3) every bijective step-isometry X -> X is an isometry; (4) X has no resonant pair.

So B = C for every real Banach space, and Theorem 5.12 of the paper (reflexive case, without its item on bijections S->S) extends to all of them.

**Theorem 2 (M-structure).** Let (W,d) be a resonant pair obtained in the proof of (4)=>(1). Then J_W={x in X: p(x)=0 for p in E\W} is a nonzero M-ideal of X, and for every p in W the line Rp is an L-summand of X*, i.e. ker p is an M-ideal of codimension 1.

**Corollary 3.** If X has no M-ideal of codimension one, X has Properties B and C.

**Corollary 4.** If X has a nonzero M-ideal isometric to C_0(L), L locally compact Hausdorff, then X fails B, C and (3). The converse is false (Section 6).

## 1. Normalisation

If f is an almost surjective step-isometry, then | ||f(x)-f(y)|| - ||x-y|| | < 1. By the theorem of Semrl and Vaisala on nearsurjective nearisometries (*Nonsurjective nearisometries of Banach spaces*, J. Funct. Anal. 198 (2003); arXiv:math/0112294, Section 3), used exactly as in Lemma 2.3 of the source paper, after a translation of A and of f there is a surjective linear isometry U such that F=U^{-1}f satisfies

(N) F: A->X is a step-isometry, 0 in A, F(0)=0, ||F(x)-x|| <= M for x in A.

If F=id_A then f extends to a surjective affine isometry. Call F with (N) *normal*. Hence X has B as soon as every normal step-isometry is the identity.

## 2. Order properties, for all p in E (no separability, no smooth points)

**Lemma 1.** Let F be normal, p in E, x,y in A.
(a) If m>=0 is an integer and p(y-x)>m, then p(Fy-Fx)>=m.
(b) If m>=1 is an integer and p(y-x)<m, then p(Fy-Fx)<=m.

*Proof.* Both statements pass to weak* limits in p, so let p be in ext B*. (a) Let eta>0 and pick kappa>0 with p(y-x)>m+3kappa. Let U be the set of q in B* with q(y-x)>m+2kappa and |q(Fy-Fx)-p(Fy-Fx)|<eta. By Choquet's lemma the open slices containing p are a base of neighbourhoods of p in B*: there are ||z||=1 and c<1 with p in {q in B*: q(z)>c}, a subset of U. For t large let q in B* norm tz-y. Then q(z)>=1-2||y||/t>c, so q in U and
||tz-x|| >= q(tz-x) = ||tz-y||+q(y-x) > ||tz-y||+m+2kappa.
By continuity choose arbitrarily large t with ||tz-y||=k-kappa, k an integer; then ||tz-x||>k+m+kappa. Pick a in A within kappa/2 of tz: ||a-y||<k and ||a-x||>k+m. So ||Fa-Fy||<k and ||Fa-Fx||>=k+m. Let q' in B* norm Fa-Fx. As ||Fa-tz||<=M+kappa, q'(z)>=1-O(1/t)>c for t large, so q' in U. And q'(Fy-Fx)=q'(Fa-Fx)-q'(Fa-Fy)>k+m-k=m. Hence p(Fy-Fx)>m-eta; let eta->0.
(b) Same argument: now q(y-x)<m-2kappa on U. With q norming tz-x, ||tz-y||>=||tz-x||-q(y-x)>||tz-x||-m+2kappa. Choose ||tz-x||=k+m-kappa, so ||tz-y||>k+kappa; a near tz gives ||Fa-Fx||<k+m, ||Fa-Fy||>=k; with q' norming Fa-Fy, q'(Fy-Fx)=q'(Fa-Fx)-q'(Fa-Fy)<m. QED

For p in E\{0} put g_p(t)=sup{p(Fx): x in A, p(x)<t}, s_p(t)=g_p(t)-t. p(A) is dense in R. By Lemma 1(a), m=0 (compare Lemma 2.7 of the paper): g_p is finite, nondecreasing, left-continuous, |s_p|<=M, and

(2.1) g_p(p(x)) <= p(Fx) <= g_p(p(x)+) for x in A.

**Lemma 2.** For p in E\{0}, r=||p||: (a) s_p(t+1)=s_p(t); (b) s_p(t+r)=s_p(t), for all t.

*Proof.* (a) If p(x)<t pick y in A with p(x)+1<p(y)<t+1; by Lemma 1(a) g_p(t+1)>=p(Fy)>=p(Fx)+1. So g_p(t+1)>=g_p(t)+1. If p(y)<t+1 pick x in A with p(y)-1<p(x)<t; by Lemma 1(b) p(Fy)<=p(Fx)+1<=g_p(t)+1.
(b) Let p(y)<t+r. The infimum of p over the open unit ball about y is p(y)-r<t, so there is x in A, ||x-y||<1, p(x)<t. Then ||Fx-Fy||<1, so p(Fy)<=p(Fx)+r<=g_p(t)+r. Hence s_p(t+r)<=s_p(t) for all t. Since s_p is bounded, measurable and 1-periodic, the integral over a period of the nonnegative function s_p(t)-s_p(t+r) is 0; so it vanishes a.e., and everywhere by left continuity. QED

Let c_p(w), w in Z, be the Fourier coefficients of the 1-periodic s_p; set c_p(w)=0 for w not in Z. As s_p has variation at most 2 on a period, |c_p(w)|<=1/(pi|w|) for w nonzero. By Lemma 2(b),

(2.2) c_p(w) nonzero implies w||p|| in Z.

**Lemma 3 (scaling).** If p and rp lie in E\{0}, r nonzero real, then c_{rp}(w)=r c_p(rw) for all integers w nonzero (the right side is 0 if rw is not an integer).

*Proof.* r>0: g_{rp}(t)=r g_p(t/r), so s_{rp}(t)=r s_p(t/r). Take the mean over [0,T], T->infinity, of s_{rp}(t)e^{-2 pi i w t}: the left side gives c_{rp}(w), the right side r times the mean of s_p(u)e^{-2 pi i wru}, which is r c_p(rw), and is 0 for rw not an integer. For r=-1: s_{-p}(t)=-s_p(-t) for almost every t by (2.1) and density. QED

Consequently, on Xi = union over n in N of nE (a subset of X*), the function

(2.3) beta(xi)=w c_p(w), where xi=wp, p in E\{0}, w a nonzero integer,

is well defined on Xi\{0}: if wp=w'p' with p'=rp then w=w'r and w'c_{rp}(w')=w'r c_p(w'r)=w c_p(w). Let S={xi in Xi\{0}: beta(xi) nonzero}. S has these properties.

* (S1) -S=S, because c_p(-w) is the conjugate of c_p(w).
* (S2) If xi in S, q in E\{0}, xi in Rq, then xi in Zq. (Write xi=wp, q=rp. By Lemma 3 with q and p=(1/r)q, c_p(w)=(1/r)c_q(w/r), and this is nonzero, so w/r is an integer.)
* (S3) ||xi|| in N for xi in S, by (2.2).
* (S4) S∩nE is open in nE for each n. Indeed p -> c_p(n) is continuous on E\{0}: let p_i->p nonzero. If a in A, p(a)<t, then p_i(a)<t eventually, so liminf g_{p_i}(t)>=g_p(t). If delta>0 choose a' in A with t<p(a')<t+delta; eventually p_i(a')>t, so by Lemma 1(a) g_{p_i}(t)<=p_i(Fa')->p(Fa')<=g_p(t+delta). So g_{p_i}->g_p at continuity points of g_p, and since all functions are monotone and uniformly bounded on [0,1], convergence on a finite grid of such points controls the L^1[0,1] distance; so g_{p_i}->g_p in L^1[0,1] (also for nets).

If F is not the identity, S is nonempty: some p in E, x in A have p(Fx) different from p(x). If s_p were a.e. constant, then g_p(t)=t+c everywhere, p(Fy)=p(y)+c on A by (2.1), and c=0 by y=0, a contradiction. So c_p(w) is nonzero for some w>=1.

## 3. The key lemma on annihilating measures

**Lemma 4.** Let F be normal and lambda a finite real Radon measure on E with ∫p(x)dlambda(p)=0 for all x in X. Let f: X*->C be weak* Borel with sum over w in Z\{0} of ∫_{E\{0}}|f(wp)c_p(w)|d|lambda|(p) finite. Then

sum over w in Z\{0} of ∫_{E\{0}} f(wp)c_p(w)dlambda(p) = 0.

*Proof.* *Step 1: a generic Gaussian vector.* There are unit vectors v_1,v_2,... in X such that |lambda|-almost every p in E\{0} has p(v_n) nonzero for some n: take a countable family maximising the measure of the union of the sets {p(v_n) nonzero}; if the rest R of E\{0} had positive measure, it would contain a compact C of positive measure, finitely many open sets {p(v) nonzero} cover C, and one of these v would increase the maximum. Let w=sum 2^{-n}xi_n v_n with independent standard normal xi_n (a.s. absolutely convergent). For p in E, p(w) is centred normal with variance q(p)=sum 4^{-n}p(v_n)^2<=1, and q(p)>0 for |lambda|-a.e. nonzero p. Extend q to X* by the same formula.

*Step 2.* Let x in X be such that for |lambda|-a.e. nonzero p the function g_p is continuous at p(x). Then ∫_{E\{0}}s_p(p(x))dlambda=0. Indeed choose a_i in A (a sequence) with a_i->x. By (2.1), p(Fa_i-a_i)->s_p(p(x)) for a.e. p nonzero, bounded by M, and ∫p(Fa_i-a_i)dlambda=0 because Fa_i-a_i is in X.

*Step 3.* (p,t)->g_p(t) is lower semicontinuous on (E\{0})×R, since {g_p(t)>c} is the union over a in A of {p(a)<t, p(Fa)>c}; so it is Borel. (The sample space R^N of the xi_n is second countable, so there is no difficulty with product sigma-algebras.) For fixed x and p with q(p)>0, p(x+w) and p(x+sqrt2 w) have continuous laws, hence a.s. avoid the countable discontinuity set of g_p. By Fubini Step 2 applies a.s. to x+w and to x+sqrt2 w. Taking expectations and subtracting, for every x in X,

∫ sum_{w nonzero} c_p(w) Theta(wp) e^{2 pi i wp(x)} dlambda(p)=0, Theta(xi)=e^{-2pi^2 q(xi)}-e^{-4pi^2 q(xi)}.

Here q(wp)=w^2q(p). For w>=1 and 0<a<=2pi^2, sum_w (1/w)(e^{-aw^2}-e^{-2aw^2}) is bounded by an absolute constant: the terms with w<=a^{-1/2} are at most aw each and add up to at most 1; for w>a^{-1/2}, 1/w<aw, and sum_w aw e^{-aw^2}<=1/2+max_u a u e^{-au^2} is bounded. So sum_w ∫|c_p(w)|Theta(wp)d|lambda| is finite. (Points with q(p)=0 contribute 0.)

*Step 4.* Let nu_w be the image under p->wp of c_p(w)Theta(wp)lambda. These are Radon measures on compact subsets of (X*,weak*) with finite sum of norms; nu=sum nu_w is a finite complex Radon measure on (X*,weak*), and Step 3 says that ∫e^{2 pi i xi(x)}dnu(xi)=0 for all x in X. A finite Radon measure on (X*,weak*) is determined by these integrals, so nu=0. So the claim holds with f replaced by f_1 Theta, f_1 any bounded Borel function. Apply this to f_1=(f/Theta)1{Theta>1/k, |f|<=k} and let k->infinity; Theta(wp)>0 for a.e. nonzero p, and dominated convergence applies. QED

## 4. (4) implies (1): a nontrivial F produces a resonant pair

Let F be normal, F not the identity, and S as in Section 2. Let D_n be the union of kE, k<=n: compact, symmetric, increasing. By (S4) S∩D_n is open in D_n (its complement is the union of the closed sets kE\S, k<=n; note 0 is not in S).

**Step 1: thinning S.** There is a symmetric nonempty S' in S with S'∩D_n open in D_n for all n, and

(4.1) if xi, s xi in S' with s real, then |s|=1.

Fix xi_0 in S∩D_{n_0} and K_{n_0}={xi_0,-xi_0}. Suppose K_n is a compact symmetric subset of S∩D_n with (4.1). Claim: K_n has an open symmetric neighbourhood V in D_{n+1} whose closure lies in S and satisfies (4.1). Otherwise, for each small symmetric neighbourhood V there are xi_V, s_V xi_V in cl V with s_V>0, s_V not 1 (use symmetry). By (S3) both norms are integers in {1,...,n+1}, so s_V lies in a finite set not containing 1. Pass to a subnet with s_V=s constant and xi_V->xi; then xi and s xi lie in K_n (the intersection of the sets cl V), against (4.1) for K_n. Put K_{n+1}=cl V, and S' = union of all K_n. S' satisfies (4.1) as an increasing union. For xi in S'∩D_m choose n>=m with xi in K_n; the V used for K_{n+1} is open in D_{n+1}, which contains D_m, so S'∩D_m is a neighbourhood of xi in D_m.

**Step 2: the pair.** W={p in E: wp in S' for some w in N}. By (4.1) w is unique; call it d(p). W is nonempty, 0 is not in W, W is open in E and d is locally constant, since S'∩wE is open in wE.
(R1): let p in W, rp in E, r nonzero. xi=d(p)p in S, so by (S2) d(p)p=k rp with k a nonzero integer. Then |k|rp is xi or -xi, in S', so rp in W and d(rp)=|k|=d(p)/|r|.
(R2): let f be as in (R2), and let lambda annihilate X. Define phi on X* by phi(wp)=w f(p)/beta(wp) for p in W, w=±d(p), and phi=0 off S'. This is well defined: if wp=w'p' in S' with p, p' in E and p'=rp, then w'=w/r and w'f(p')=w f(p). phi is Borel: S'∩nE is open in the compact set nE and phi is continuous on it. For p in W the only nonzero w with wp in S' are ±d(p), and each contributes phi(wp)c_p(w)=f(p); for p not in W there is none. So the sum in Lemma 4 converges absolutely, and Lemma 4 gives 2∫f dlambda=0. By Hahn-Banach and Riesz, f in X.

So (W,d) is a resonant pair, which proves (4)=>(1).

**Proof of Theorem 2.** Let R be a Borel subset of W such that p in R, rp in E, r nonzero imply rp in R. The computation above for the bounded Borel function p->1_R(p)p(x) (continuity of f was used only for Borel measurability) gives

(4.2) if lambda annihilates X then ∫_R p(x)dlambda=0 for all x in X.

X* = M(E)/X^⊥ with the quotient norm (X^⊥ the annihilating measures). By (4.2) P[lambda]=[lambda|_R] is well defined, a projection, and ||[lambda]||>=||P[lambda]||+||[lambda]-P[lambda]||, because every representative splits additively. So P is an L-projection. For R=E∩(R\{0})p, p in W, the range of P is Rp. It is weak* closed, so it is the annihilator of ker p, i.e. ker p is an M-ideal. For R=W the range of I-P is the set of functionals represented by measures on the compact set E\W; its unit ball is weak* compact, being the image of the unit ball of M(E\W) (norms are attained because the restriction of a representative to E\W is again a representative by (4.2)). So by Krein-Smulian it is weak* closed and equals J_W^⊥. So J_W is an M-ideal; it is nonzero because it contains the functions y_x of Section 5 for this pair. QED

## 5. (3) implies (4): a resonant pair produces a bijective non-isometric step-isometry

Let (W,d) be a resonant pair, S={d(p)p: p in W}. S is symmetric, 0 is not in S. If q in E, w in N, wq=d(p)p in S with p in W, then q=(d(p)/w)p is in W and d(q)=w by (R1). So S∩wE={wq: q in W, d(q)=w} is open in wE, and S∩D_n is open in D_n.

**Cut-off.** Fix p_0 in W, xi_0=d(p_0)p_0. By Tietze's theorem and induction on n there is b: Xi->[0,1], continuous on every D_n, b=0 off S, b(±xi_0)=1 (extend from D_{n-1}∪(D_n\S)∪{±xi_0} to D_n), and b may be made even. Put h(p)=b(d(p)p) on W. h is locally continuous on W and h(rp)=h(p) if p, rp in W.

**Fact.** Let k: [0,1]×R->R be continuous, 1-periodic and odd in the second variable, with k(0,.)=0. For x in X define y(p)=k(h(p),d(p)p(x))/d(p) on W, y=0 on E\W. Then y in X.
*Proof.* y(rp)=r y(p) by (R1) and oddness. y is continuous on W. Let p_i->q, p_i in W, q in E\W. On a subnet with d(p_i)->infinity, y(p_i)->0 as k is bounded. On a subnet with d(p_i)=w constant, wp_i->wq, and wq is not in S (else q in W), so h(p_i)=b(wp_i)->b(wq)=0, and y(p_i)->0 by uniform continuity of k. So y is in C(E) and (R2) applies.

**The map.** T_h(s)=s+h sin(2 pi s)/(4 pi), 0<=h<=1: an odd increasing bijection of R, T_h(s+1)=T_h(s)+1, slopes in [1/2,3/2]. T_h and T_h^{-1} are s plus a function k as in the Fact. Let F(x)=x+y_x, G(x)=x+z_x be the maps X->X given by the Fact for T_h and T_h^{-1}. For p in W, p(Fx)=T_{h(p)}(d p(x))/d, p(Gx)=T_{h(p)}^{-1}(d p(x))/d with d=d(p), and p(Fx)=p(Gx)=p(x) for p in E\W. As E separates points, F and G are inverse to each other.

*F is a step-isometry.* Each one-variable map t->T_h(dt)/d is increasing, commutes with t->t+1 (d is an integer) and has slopes in [1/2,3/2]. Let m>=1 be an integer. If ||x-x'||<=m-e with 0<e<1, then for every p in E: |p(Fx)-p(Fx')|<=m-e/2 (for t<=t'<=t+m-e: T(t')<=T(t+m)-e/2=T(t)+m-e/2). So ||Fx-Fx'||<m. The same holds for G, with e/2 replaced by 2e/3. Hence ||x-x'||<m iff ||Fx-Fx'||<m, for all m.

*F is not an isometry.* F(0)=0. If the bijection F were an isometry it would be linear by Mazur-Ulam. Take x with p_0(x)=1/(4d(p_0)). Then p_0(Fx)=p_0(x)+1/(4 pi d(p_0)) but p_0(F(2x))=2p_0(x). Contradiction.

This proves (3)=>(4). (1)=>(2) is trivial (dense image is almost surjective). (2)=>(3): a bijective step-isometry X->X has dense image and domain A=X, so by C it is an affine isometry. With Section 4, Theorem 1 is proved. QED

## 6. Consequences, examples, tests

**Corollary 3** follows from Theorems 1 and 2: if X fails B, then it has a resonant pair, and one can be taken from Section 4; so some ker p is an M-ideal of codimension 1. For reflexive X, an M-ideal ker p is an M-summand, so X=ker p ⊕_infinity Rv, which is condition (5.6) of the paper; and conversely such a decomposition gives the resonant pair W={±p}, d=1. So Theorem 5.12 is recovered.

**Corollary 4.** Let J be an M-ideal isometric to C_0(L), nonzero. X*=J^⊥ ⊕_1 J', J' isometric to J*, and ext B*=ext B(J^⊥) ∪ ext B(J'). For l in L let e_l in ext B* be the extension of delta_l; l->e_l is continuous (a weak* limit of e_{l_i}, l_i->l, is a norm-one extension of delta_l, and such an extension is unique). Let W={±e_l}, d=1. W={p in E: p|_J nonzero}: if p in E is a limit of extreme points e with p|_J nonzero, then eventually e=±e_{l_i}, and p|_J, a nonzero limit of ±delta_{l_i}, is ±delta_l, so p=±e_l. So W is open; (R1) is clear because rp in E with p=e_l forces r=±1 by the same argument. (R2): f in C(E), odd, zero off W: l->f(e_l) is continuous, and it vanishes at infinity on L (if f(e_{l_i})>=eps in absolute value and l_i->infinity, a limit p of e_{l_i} has p|_J=0, so p is not in W, but |f(p)|>=eps). So it is some j in J, and p(j)=f(p) on E. So Theorem 1 applies.

**The converse of Corollary 4 fails.** Let T be the tree of finite sequences of natural numbers, |s| the length, s^t concatenation, and

X={f in l_infinity(T): for every s, sup_t |f(s^i^t)-2^{-1-|t|}f(s)| -> 0 as i->infinity}, sup norm (closed in l_infinity(T)).

(a) X fails B and C. With tau(t)=t+sin(2 pi t)/(4 pi) let (Ff)(s)=2^{-|s|}tau(2^{|s|}f(s)). F maps X into X: for u=s^i^t we have |u|=|s|+1+|t| and 2^{-1-|t|}(Ff)(s)=2^{-|u|}tau(2^{|u|}·2^{-1-|t|}f(s)), so |(Ff)(u)-2^{-1-|t|}(Ff)(s)|<=(3/2)|f(u)-2^{-1-|t|}f(s)|. The same with tau^{-1} (Lipschitz constant 2) gives the inverse. As in Section 5, F is a bijective step-isometry, and it is not an isometry.
(b) X has no nonzero M-ideal J isometric to a C_0(L). Let f_s(s^t)=2^{-|t|}, f_s=0 at the other nodes; f_s is in X. Let e_s be evaluation at s. On the weak* closure of {±e_u} the function |f_s| is <=1/2 except at ±e_s, so e_s is the only point of B* with value 1 at f_s, and e_s in ext B*. If J is as stated, take f in J and s with f(s) nonzero. For i large f(s^i) is nonzero as f(s^i)->f(s)/2. So e_s and e_{s^i} do not vanish on J, hence they are extreme points of the summand J' and restrict on J to ±delta_l, ±delta_{l_i}. Then |h(l_i)|->|h(l)|/2 for all h in C_0(L). Apply this to h>=0 with h(l)=1 and to h^2: h(l_i)->1/2 and h(l_i)^2->1/2, a contradiction.

So the integer function d in Theorem 1 cannot be dropped: here d(e_s)=2^{|s|}.

**Two spaces with Property B, as a test.** (i) If E is all of B* and X is nonzero (Gurarii's space), X has B: for p in W, rp in E for all r in (0,1), and d(rp)=d(p)/r cannot always be an integer. (ii) X=A(K), K the Poulsen simplex: E=K∪(-K) and rp in E for r>0 only if r=1. If (W,d) were resonant, W∩K (after a sign) would contain a segment, and every odd continuous function on E supported in W would be affine on K, which is absurd (take one that vanishes at the ends of the segment and not in the middle). So A(K) has B, although all its extreme functionals span L-summands.

**Numerical checks** (check.py, not part of the proof): 200000 random pairs show no violation of floors for maps T(dt)/d in sup norms; the sum in Lemma 4, Step 3 stays below about 0.347; Lemma 3 was checked for a 1/2-periodic s_p with r=2/3.

## 7. What is uncertain

* Whether readers accept Theorem 1(4) as the characterisation asked for: the questions do not say in which terms it should be given. The condition is on the dual ball only and can be checked in examples.
* Property A (Question 4 itself) is not treated.
* External inputs: the Semrl-Vaisala theorem on nearsurjective nearisometries; Choquet's lemma on slices; Mazur-Ulam; Krein-Smulian; uniqueness of a Radon measure on (X*,weak*) with given characteristic function; standard facts on M-ideals. No Lean proof of the theorem exists; draft.lean contains the statement.
* The searches for prior art could not reach Zenodo, the Palomar registry, citation services, or Semrl's article, and part of the GitHub search was rate-limited.
* The routeC folder of this project contains a parallel proof, found separately, of the same equivalence with a formally weaker condition on d (d(q) divides d(p) for q near p, instead of d locally constant). Both conditions are equivalent to failure of B, hence to each other. The two arguments differ in the choice of d (a thinning of the frequency set here, a gcd there) and in the Fourier step (Gaussian averaging here, cylinder functions there). That proof was read, not checked line by line.

## References

* R. Wang, L. Tang, J. Luo, arXiv:2611.09463.
* P. Semrl, J. Funct. Anal. 280 (2021) 108961 (known here through the previous item).
* P. Semrl, J. Vaisala, *Nonsurjective nearisometries of Banach spaces*, arXiv:math/0112294.
* P. Harmand, D. Werner, W. Werner, *M-ideals in Banach spaces and Banach algebras*, LNM 1547 (background, cited from memory).
