# Question 5.11 of arXiv:2512.10442: a negative answer

**Source.** H. del Rio, *Bollobas-type theorems for range strongly exposing operators*, arXiv:2512.10442v1, Question 5.11:
"Suppose that X has finite dimension and Y is uniformly convex. Does the pair (X,Y) have the BPBp(-RSE)?"

**Verdict.** No. For K = R and for K = C there are a 3-dimensional Banach space X and a uniformly convex Banach space Y (a closed subspace of an l_4-sum of 2-dimensional Hilbert spaces) such that (X,Y) fails the BPBp, hence also the BPBp-RSE.
The proof is checked in Lean 4 with Mathlib: `solution.lean`, accepted as `own_arXiv_2512_10442_Question_5_11_66b8fc40`; axioms propext, Classical.choice, Quot.sound only. The file proves the failure over each field separately (`not_statementOver`) and also for the BPBp-RSE (`not_rse`).

**Definition (BPBp).** For every e > 0 there is 0 < h < e such that whenever T in L(X,Y), ||T|| = 1, x in S_X and ||Tx|| > 1-h, there are S in L(X,Y), u in S_X with ||S|| = ||Su|| = 1, ||S-T|| < e, ||x-u|| < e. The BPBp-RSE also asks that S be range strongly exposing.

## The spaces

*Range.* Let t_n = 1/(n+1), and let Y be the l_4-sum over n = 0, 1, 2, ... of the planes K^2 with the norms

    N_n(a,b)^4 = (|a|^2 + t_n^2 |b|^2)^2 + |b|^4.

The map (a,b) -> ((a, t_n b), b) embeds each plane in an l_4-sum of Hilbert spaces, so Y is a closed subspace of an l_4-sum of Hilbert spaces H_i. In a Hilbert space ||z+w||^4 + ||z-w||^4 <= (||z+w||^2+||z-w||^2)^2 = 4(||z||^2+||w||^2)^2 <= 8(||z||^4+||w||^4). Summing, the same inequality holds in Y, so Y is uniformly convex: for ||z|| = ||w|| = 1, ||z+w||^4 <= 16 - ||z-w||^4.

*Domain.* Let A_+ = {0} u {±4^{-k} : k >= 0}, A_- = 2 A_+, r(s) = (1+s^4)^{-1/4}. Let G be the compact set of all

    th r(s) (1, s, σ),  |th| = 1,  σ = ±1,  s in A_σ.

X is K^3 with unit ball conv(G). This is a balanced convex neighbourhood of 0: it contains (1,0,0), (0,0,1) and (0,1/2,0).

*Operators.* L_n(x0,x1,x2) = (x0,x1) in the n-th plane, T_n = L_n/||L_n||, x = (1,0,0). On G, ||L_n(th r(s)(1,s,σ))||^4 = ((1+t_n^2 s^2)^2+s^4)/(1+s^4) <= (1+t_n^2)^4, and ||L_n x|| = 1 = ||x||. So 1 <= ||L_n|| <= 1+t_n^2 and ||T_n x|| -> 1.

**Claim.** Let t_n <= 10^{-4}. There are no S, u with ||S|| = ||u|| = ||Su|| = 1, ||S-T_n|| < 1/5000, ||x-u|| < 1/5000.
Given any h > 0, choosing n with t_n < min(h,10^{-4}) gives ||T_n x|| > 1-h, so the BPBp fails at e = 1/5000.

## Proof of the claim

Suppose S, u exist. Fix n and write (a(y),b(y)) for the n-th coordinates of y in Y.

**Step 1: norming generators of both types.** Take a norm-one functional psi with psi(Su) = 1. Then f = Re psi∘S satisfies f <= 1 on G and f(u) = 1. As u is a convex combination of points of G, each of those with positive weight has f = 1. For σ = ±1 let p_σ(v) = Re v_0 + (σ/4000) Re v_2. The coordinates v_0, v_2 are bounded by the norm, so p_σ(u) >= 1 - (1+1/4000)/5000, and some k in G with f(k) = 1 has p_σ(k) >= p_σ(u). If k = th r(s)(1,s,σ') then p_σ(k) = Re(th r(s)) (1+σσ'/4000). This forces σ' = σ and Re(th r(s)) >= 0.9995.

So there are k_σ = c_σ (1,s_σ,σ), c_σ = th_σ r(s_σ), with f(k_σ) = 1, |c_σ| <= 1, Re c_σ >= 0.9995; hence |c_σ - 1| <= 0.032, and |s_σ| < 1/4 because r(1/4) < 0.9995. Moreover ||S k_σ|| = 1 and ||S k_+ + S k_-|| = 2, so S k_+ = S k_- by strict convexity.

**Step 2: a three-point identity.** For z, w in a Hilbert space, R = Re<z,w>, and t1, t2 > 0, d = t1-t2, M = t1^2 - t1 t2 + t2^2:

    t2||z+t1 w||^4 + t1||z-t2 w||^4 - (t1+t2)||z||^4
      = t1 t2 (t1+t2) [4R^2 + 2||z||^2||w||^2 + 4R||w||^2 d + ||w||^4 M].

The bracket is (2R + d||w||^2)^2 + 2||z||^2||w||^2 + t1 t2 ||w||^4 >= 2||z||^2||w||^2.
Summing over all components of Y, keeping the bracket for the component b of the n-th plane and only the lower bound for the component (a,t_n b), and dropping the remaining nonnegative terms, for v, w in Y with B = b(v), beta = b(w), R = Re(conj(B) beta):

    t2||v+t1 w||^4 + t1||v-t2 w||^4 - (t1+t2)||v||^4
      >= t1 t2 (t1+t2)[4R^2 + 2|B|^2|beta|^2 + 4R|beta|^2 d + |beta|^4 M + 2|a(v)|^2 t_n^2 |beta|^2].   (1)

**Step 3: contact at one generator.** Fix σ, put q = s_σ, v(s) = S(1,s,σ) = v(0) + s w, w = S(0,1,0). As ||S|| = 1 and G lies in the unit ball, ||v(s)||^4 <= 1+s^4 for s in A_σ, with equality at s = q since ||S k_σ|| = 1. Let beta = b(w), X = |beta|^2, B = b(v(q)). From ||S-T_n|| < 1/5000 and ||(0,1,0)|| <= 2 we get 0.998 <= X <= 1.002, and likewise a(v(q)) != 0.

*q != 0.* If q = 0, use (1) at v(0) with t1 = t2 = s in A_σ, s > 0. The left side is <= 2s·s^4, so X^2 s^2 + 2|a(v(0))|^2 t_n^2 X <= s^2. Letting s -> 0 gives a contradiction.

*B is close to q.* Let q != 0. Since |q| < 1/4, the points 0, 4q, -16q lie in A_σ. Apply (1) at v(q) with qw in place of w and (t1,t2) = (3,1), then (3,17), corresponding to the points 4q, 0 and 4q, -16q. As (q+tq)^4 - q^4 = q^4(4t+6t^2+4t^3+t^4), the left side is at most t1 t2(t1+t2) q^4 (6+4d+M). With g = Re(conj(B) beta)/q and F = |B|^2 X/q^2 >= g^2, dividing by q^4 gives

    4g^2 + 2F + 8gX + 7X^2 <= 21,        (d = 2, M = 7)
    4g^2 + 2F - 56gX + 247X^2 <= 197.    (d = -14, M = 247)

The second yields 56gX >= 49 + 6g^2, so g > 0 and g >= 0.87; the first yields g <= 1.05; inserting g >= 0.87 in 49+6g^2 improves the lower bound to g >= 0.9. Then the first gives F <= 2, i.e. |B|^2 <= 2.1 q^2.

**Step 4: contradiction.** Let B_σ, g_σ, q_σ be the data of Step 3. From S k_+ = S k_-, c_+ B_+ = c_- B_-, so |B_- - B_+| <= (0.064/0.9995)|B_+| <= 0.065·1.45|q_+|. As |beta| <= 2, |g_- q_- - g_+ q_+| = |Re(conj(B_- - B_+) beta)| <= 0.2|q_+|. With 0.9 <= g_± <= 1.05 this gives 0.6|q_+| <= |q_-| <= 1.5|q_+|. But |q_+| = 4^{-i}, |q_-| = 2·4^{-j}, so |q_-|/|q_+| = 2·4^{i-j} is either >= 2 or <= 1/2. Contradiction. QED

## Remarks

* The scout's draft used two bodies in an l_1-sum (real dimension 4) and an l_2-sum of planes. The version above has dim X = 3, and uses an l_4-sum and scales of ratio 4.
* The Lean `Statement` is the affirmative answer for the classical BPBp over both fields; a failure of the BPBp implies a failure of the BPBp-RSE.
* Whether 2-dimensional domains always work is not addressed here.

## Prior art

The paper's text was read. The lookup in GitHub issues, repositories, the tracker copy and recent arXiv, and several web searches, found no earlier answer. arXiv:2606.12080 was opened and only searched by keyword. Zenodo, the Palomar registry and Semantic Scholar could not be reached from this machine, so citing papers were not checked.

## References

* H. del Rio, arXiv:2512.10442.
* M. D. Acosta, R. M. Aron, D. Garcia, M. Maestre, *The Bishop-Phelps-Bollobas theorem for operators*, J. Funct. Anal. 254 (2008) (definition and finite-dimensional case, as quoted in arXiv:2512.10442).

## Verification

`python3 cloud/leancheck.py --slice p10 --lean solution.lean --own "arXiv:2512.10442, Question 5.11" --mode disproof` prints PASS.
