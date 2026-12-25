# The bound d(A(n)) <= (1 - 1/n) d(A) for Minkowski averages

**Source.** P. van Hintum, *The sharp threshold for Hausdorff convexification under Minkowski addition*, arXiv:2606.10815, question after Theorem 1.4: "it would be interesting to know whether Theorem 1.4 remains true with 1-(n-1)/(n(2n-1)) replaced by 1-1/n".

**Statement.** For non-empty compact A in R^n let d(A) = sup_{x in conv A} dist(x,A) (Euclidean) and A(k) = (A+...+A)/k. Then for all n >= 2 and all non-empty compact A in R^n

    d(A(n)) <= (1 - 1/n) d(A).

**Verdict: true for every n >= 2** (proof below, by hand, not formalized; Lemmas S(2), S(3), 3 and 4 were also tested numerically). The case n = 2 is Conjecture 1.1 of M. Meyer, arXiv:2608.13738. The constant cannot be improved for any n (Section 5).

## 0. Conventions

Let K = conv A. If d(A) = 0 then A = K and all is trivial, so scale to d(A) = 1: **every point of K is within distance 1 of A.** Since conv A(n) = K, we must show for each x in K

    (*)  there are a_1,...,a_n in A with |a_1+...+a_n - n x| <= n-1.

**0.1 (known).** If n x = a + (n-1) z with a in A, z in K, then (*) holds: take a' in A with |a'-z| <= 1 and use a + (n-1)a'.

**0.2 (known).** If x is a convex combination of at most n points of A then some weight is >= 1/n, so 0.1 applies. By Caratheodory this covers dim K < n and x in the boundary of K (x lies in a proper face, which is the hull of the points of A in it).

So from now on K has interior and x is an interior point of K.

## 1. n >= 3: reduction to a facet statement

Write m = n-1 >= 2, h = dist(x, bd K) > 0. Let q in A be nearest to x and k = |q-x| <= 1. If k = 0 then x in A and we are done. If x - (q-x)/(n-1) in K, then 0.1 applies. So assume it is not in K; hence

    (1)  h < k/m <= 1/m.

Let b in bd K with |x-b| = h. The ball B(x,h) lies in K, so the supporting hyperplane H of K at b is tangent to that ball, i.e. orthogonal to x-b. Choose coordinates R^n = R^m x R with H = R^m x {0}, b on H, and second coordinate ("depth") >= 0 on K; so x = (b,h). F = K ∩ H is a face, F = conv(A ∩ F), b in F. By Caratheodory in H, b is a convex combination of at most m+1 = n points of A ∩ F, one weight is >= 1/n, so

    n b = v + m y,  v in A ∩ F,  y in F.

Put c = n h; by (1) c < (m+1)/m. As n x = (v + m y, c), property (*) follows from:

**Lemma S(m).** Let m >= 2, y in F, 0 <= c <= (m+1)/m, and if m = 2 also c <= 1.104. Then there are a_1,...,a_m in A with |a_1+...+a_m - (m y, c)| <= m.

(Used: A has depth >= 0; F in R^m x {0} is compact convex with F = conv(A∩F); each point of F is within 1 of A.)

*Proof.* Points of A near a point z of F are written z + (l,d), with l in R^m, d >= 0 and |l|^2+d^2 <= 1. Take a' = y + (l,d) in A of this kind.

(i) If c <= 2 m d, use m copies of a': the squared error is m^2(|l|^2+d^2) - 2mdc + c^2 <= m^2.

So let c > 2md; in particular 0 <= c-d <= c.

(ii) If y - l/(m-1) in F, take a'' = y - l/(m-1) + (l'',d'') in A near it, and use a' + (m-1)a''. The error is ((m-1)l'', (m-1)d'' - (c-d)); as d''(c-d) >= 0 its square is <= (m-1)^2 + c^2 <= m^2, because c^2 <= ((m+1)/m)^2 <= 9/4 <= 3 <= 2m-1.

(iii) Otherwise there is t with 0 <= t < 1/(m-1) such that b' = y - t l is a boundary point of F relative to H (possibly t = 0, for example if dim F < m and l is not parallel to F). Then b' lies in a face of F of dimension <= m-1, so it is a convex combination of at most m points of A∩F, and m b' = v' + (m-1)y' with v' in A∩F, y' in F.

  - *Option alpha.* Take a'' = y' + (l'',d'') in A near y' and use v' + (m-1)a''. The error is ((m-1)l'' - m t l, (m-1)d'' - c), whose square is <= (m-1)^2(|l''|^2+d''^2) + 2(m-1)mt + m^2t^2 + c^2 <= (m-1+mt)^2 + c^2.
  - *Option beta.* Take a'' = b' + (l'',d'') in A near b' and use a' + (m-1)a''. With s = 1-(m-1)t in (0,1] the error is (s l + (m-1)l'', (m-1)d'' - (c-d)), whose square is likewise <= (m-1+s)^2 + c^2.

  The minimum of mt and 1-(m-1)t is at most m/(2m-1) (value at t = 1/(2m-1)). So one option has squared error at most (m-1+m/(2m-1))^2 + c^2, and

      m^2 - (m-1+m/(2m-1))^2 = (m-1)(1 + m/(2m-1)^2).

  For m >= 3 this is >= m-1 >= 2 > 16/9 >= ((m+1)/m)^2 >= c^2. For m = 2 it is 11/9 > 1.2189 > 1.104^2 >= c^2. ∎

**This proves (*) for n >= 4, and for n = 3 when h <= 0.368** (c = 3h <= 1.104).

## 2. n = 3 and h > 0.368

Keep q, k, h of Section 1; m = 2, so 2h < k <= 1 by (1). Let g = (q-x)/k. Since B(x,h) is in K, z = x - h g in K; let a = z + e in A, |e| <= 1, and w = 3x - q - a = x - (k-h)g - e. If dist(w,K) <= 1, choose p in K with |w-p| <= 1 and a2 in A with |a2-p| <= 1; then |q+a+a2-3x| = |a2-w| <= 2, which is (*). So suppose dist(w,K) > 1. As B(x,h) is in K, |w-x| > 1+h. Put j = k-h > 0, X = <e,g>, E = |e|^2 <= 1:

    j^2 + E + 2 j X > (1+h)^2.

Also a is no nearer to x than q: k^2 <= |e - h g|^2 = E + h^2 - 2hX. Multiply the first by h, the second by j and eliminate X:

    j k^2 < jE + jh^2 + h( j^2 + E - (1+h)^2 ) <= j + jh^2 + h( j^2 - 2h - h^2 )   (using E <= 1).

With k = j+h this reads Q(j) := j^3 + h j^2 - j + 2h^2 + h^3 < 0. But Q increases with h, and for h = 0.368 and j >= 0 its minimum is > 0.035 (at j = 0.4675...). Contradiction. **So the theorem holds for all n >= 3.** ∎

(Inequality Q > 0 is proved in Lean in `draft.lean`, lemma `cubic_pos`.)

## 3. n = 2: preparation

**Reduction to finite A.** Let x be interior to K and eps > 0. There is a finite A' in A with x interior to conv A' and each point of A within eps of A'. Then each point of conv A' is within d(A)+eps of A'. If the claim holds for finite sets, dist(x,A(2)) <= dist(x,A'(2)) <= (d(A)+eps)/2; let eps -> 0.

So let A be finite, K a polygon, each point of K within 1 of A, and (translating) x = 0 interior to K. Suppose for a contradiction

    (2)  |a+a'| > 1 for all a,a' in A   (a = a' allowed).

If a in A and -a in K, some a' in A is within 1 of -a, against (2). So with C = K ∩ (-K), a compact convex neighbourhood of 0, **A ∩ C is empty.** For y in the plane let N(y) be the set of points of A nearest to y.

**Lemma 3 (circle).** If y in K, then -y is not in conv N(y).

*Proof.* Let r <= 1 be the distance from y to A, and suppose -y in conv N(y). If r = 0 then y in A, N(y) = {y}, y = -y = 0 in A∩C, impossible. Otherwise N(y) consists of points y + r w_j with |w_j| = 1; put g = -2y/r, so g in conv{w_j}, and y+rw_j + y+rw_k = r(w_j+w_k-g). So it suffices to find j,k with |w_j+w_k-g| <= 1. By Caratheodory g is in the hull of at most three w's. If g = w_j take k = j. If g is in a segment [w_j,w_k], note that the unit disc about w_j+w_k contains w_j and w_k, hence g. If g is interior to a triangle w_1w_2w_3 with angles G_1,G_2,G_3, the angles at which g sees the three sides add up to 2π = Σ(π-G_l), so for some l, with {j,k} the other two indices, angle w_j g w_k >= π-G_l. The unit disc about w_j+w_k is the reflection of the circumscribed disc in the line w_jw_k; on the side of that line containing w_l (and g) it consists exactly of the points that see w_jw_k at an angle >= π-G_l. So it contains g. ∎

**A minimum.** For a in A let f(v) = max_{a in A}(<a,v> - |a|^2/2). As <a,v>-|a|^2/2 = (|v|^2-|v-a|^2)/2, the maximum is attained exactly for a in N(v), so the subdifferential of the convex function f at v is conv N(v). Let y minimise |v|^2/2 + f(v) over C. By the optimality condition there is a* in conv N(y) such that

    z := -a* - y  belongs to the normal cone N_C(y).

If z = 0 we contradict Lemma 3. So z ≠ 0, y in bd C. As 0 is interior to K and -K, N_C(y) = N_K(y) + N_{-K}(y); write z = p + u' accordingly. Since -a* in -K, <z,u'> = <-a*-y,u'> <= 0. So |z|^2 <= <z,p>, whence p ≠ 0 and <z,p> > 0; in particular y in bd K. As y in C, y is not in A, so y is not a vertex of K, and y is relatively interior to an edge F = [v1,v2] of K, v1,v2 in A. Choose coordinates with 0 still the origin, F in the line {second coordinate = H}, H > 0, K below it, y = (c,H), v1 to the left of y, v2 to the right. For a point w write T(w) for its first coordinate and **depth** D(w) = H - (second coordinate); D >= 0 on K. Now p is a positive multiple of (0,1), so <z,p> > 0 says

    (3)  D(a*) > 2H.

**Claim: T(a*) = -c.** Suppose u' = (u1,u2) ≠ 0. From <z,u'> <= 0, z = (0,s)+u', s > 0, we get s u2 + |u'|^2 <= 0, so u2 < 0. As u' is normal to -K at y, <u',-v> <= <u',y>, i.e. <u',v+y> >= 0, for v in K. For v = v_i, v_i+y = (T(v_i)+c, 2H), so u1(T(v_i)+c) >= 2H|u2| > 0 for i = 1,2. If u1 > 0, then T(v1) > -c, and T(v1) < c, so c > |T(v1)|; also u1 = T(z) = -T(a*)-c gives T(a*) < -c. Hence |a*-y| >= |T(a*)-c| and D(a*) > 2H give |a*-y|^2 > 4c^2+4H^2 > 4|v1|^2 > 1 by (2). But |a*-y| <= 1, because N(y), hence conv N(y), is in the unit disc about y. Contradiction. If u1 < 0 argue in the mirror with v2 (T(v2) < -c, T(v2) > c). So u' = 0, z = p and T(z) = 0. ∎

## 4. n = 2: the edge F

Call w in A *deep* if D(w) > 2H and *shallow* otherwise. Let A_F be the set of points of A that are nearest (in A) to some point of F, and order it by T: a_0,...,a_r. All points of A lie on or below the line of F, so of two points of A with the same T the higher one is nearer to every point of F; thus the T(a_i) are strictly increasing. Elementary facts on nearest points on a line: if s < s', a in N((s,H)), a' in N((s',H)) then T(a) <= T(a'); consecutive a_i, a_{i+1} are both nearest to a common point (c_i,H) of F, so both are within 1 of it; N(y) is a run of consecutive elements. Also a_0 = v1, a_r = v2, both of depth 0, hence shallow; and D <= 1 on A_F.

**(E) Quarter circle inequality.** Let (W,q), (w,D), (G,g) be points of the unit circle with non-negative coordinates and D <= q. Then (G-(w-W))^2 + (g-(q-D))^2 <= 1.

*Proof.* Let δ = 1-wW-qD >= 0. Expanding, the claim is G(w-W) + g(q-D) >= δ. As G+g >= 1, it suffices that w-W >= δ and q-D >= δ, i.e. (1-w)(1+W) <= qD and (1-q)(1+D) <= wW. As W <= w and D <= q: (1+w)(1-w)(1+W) = D^2(1+W) <= Dq(1+w), and (1+q)(1-q)(1+D) = W^2(1+D) <= Ww(1+q). ∎ (In Lean: `quarter_circle` in `draft.lean`.)

**Lemma 4 (edge lemma).** Let f in A be shallow and let a, a' be consecutive in A_F, at least one of them deep. Then T(f+a) and T(f+a') are both positive or both negative.

*Proof.* Otherwise T(f+a) <= 0 <= T(f+a') (a to the left of a'). For any g in A, f+g has first coordinate T(f+g) and second coordinate -(D(f)+D(g)-2H); so (2) says T(f+g)^2 + (D(f)+D(g)-2H)^2 > 1. Let (s,H) be the common point, a = s+l, a' = s+l' in first coordinates, so l^2+D(a)^2 <= 1, l'^2+D(a')^2 <= 1. If g is deep then 0 < D(f)+D(g)-2H <= D(g).

*Both deep.* If T(f)+s >= 0, then l <= T(f)+s+l = T(f+a) <= 0, so |f+a|^2 <= l^2+D(a)^2 <= 1. If T(f)+s < 0, then 0 <= T(f+a') < l' and |f+a'| <= 1. Both contradict (2).

*One deep.* By reflection let a be deep, a' shallow. Let q = D(a), D = D(f)+q-2H in (0,q], g = D(a'), and W, w, G the non-negative numbers with W^2+q^2 = w^2+D^2 = G^2+g^2 = 1. By (2) for f+a, T(f+a) < -w. By the common point, T(a')-T(a) <= W+G. So 0 <= T(f+a') < G-(w-W). Moreover D(f)+D(a')-2H = g-(q-D). By (E), |f+a'| <= 1, contradicting (2). ∎

**End of the proof for n = 2.** By (3), N(y) contains a deep point. N(y) lies on a circle centred on the line of F, below that line; so among points of N(y), ordered by T, those between two deep ones are deep. Hence the deep points of N(y) lie in one maximal run a_i,...,a_j of consecutive deep points of A_F. As a_0, a_r are shallow, L = a_{i-1} and R = a_{j+1} exist and are shallow. Apply Lemma 4 along L,a_i,...,a_j,R, with f = L and with f = R: all of T(2L), T(L+a_i), ..., T(L+R) have the same strict sign, and so have T(R+L), ..., T(2R). So T(L), T(R) have the same sign; by reflection assume it is positive. Then

    T(L) > 0 and T(L+a_i) > 0.

Let y_L = (c_L,H) be a common point of L and a_i, and let e be the point of the segment [L,a_i] with depth exactly 2H (L is shallow, a_i is deep). The disc B of radius 1 about P = L+a_i-y_L contains L and a_i, hence e. The point -y_L = (-c_L,-H) also has depth 2H, and |-y_L-P| = |L+a_i| > 1, so it is outside B. On the line of depth 2H, B cuts out an interval symmetric about T(P) = T(L+a_i)-c_L > -c_L; so -c_L is to the left of this interval, and

    (4)  c_L + T(e) > 0.

Finally we show c + T(a*) > 0, contradicting the Claim. N(y) contains some a_s, i <= s <= j; since T(a_s) > T(L), monotonicity gives c >= c_L.

- If N(y) has no point to the left of a_i, then T(a*) >= T(a_i) >= T(e), and c+T(a*) >= c_L+T(e) > 0.
- Otherwise the run N(y) contains L and a_i, and c = c_L (c > c_L would give T(a_i) <= T(L)). The points of N(y) are on the lower half of a circle about y, and L, a_i are neighbours on it among N(y); so conv N(y) lies on or above-right of the line La_i. This line goes down to the right. Since D(a*) > 2H = D(e), T(a*) >= (first coordinate of the line at depth D(a*)) > T(e). So c+T(a*) > c_L+T(e) > 0.

This contradiction disproves (2): some a,a' in A have |(a+a')/2 - x| <= 1/2, which is (*) for n = 2. **The theorem is proved for all n >= 2.** ∎

## 5. Sharpness

Let T be a regular (n-1)-simplex in R^{n-1} with vertex set V, and A = (V x {0}) ∪ (T x {-1}), so conv A = T x [-1,0]. A point (t,s) of it is at distance s+1 <= 1 from (t,-1), so d(A) <= 1. Let x = (x',0), where x' in T has first barycentric coordinate slightly larger than 1/n and all others smaller than 1/n. A sum of n points of A with j summands in V x {0}, divided by n, has height -(n-j)/n. For j <= 1 it is at distance >= (n-1)/n from x. For j >= 2 its projection to T lies in the closed set of points with Σ floor(n λ_i) >= 2; x' is not in this set, so for T large enough it is at distance > 1 from it. Hence d(A(n)) >= (n-1)/n >= (1-1/n) d(A), and equality holds by the theorem.

## 6. Verification, and what remains uncertain

- `check_lemmas.py`: random tests of Lemma 3, Lemma 4, S(2), S(3), and the constants. All pass; the maxima for Lemmas 3 and 4 approach 1 (they are sharp) and do not exceed it.
- `search.cpp`: annealing search for counterexamples (exact computation of d(A) for finite A) over x outside the easy case 0.1. n = 2, 3 to 6 points: supremum 0.500000. n = 3, 4 to 7 points: best 0.5217, below 2/3.
- `draft.lean`: the exact statement, inequality (E) and the inequality Q > 0 compile. The main theorem is **not** formalized (`sorry`). The proof has not been refereed by a second person.
- Prior art: web searches found no solution. arXiv:2608.13738 (August 2026) states n = 2 as a conjecture; arXiv:2611.32879 cites the question's paper, and a keyword search of its text showed no treatment of this bound. GitHub search was rate-limited, and Zenodo, Semantic Scholar and the Palomar registry could not be opened.

## References

1. P. van Hintum, arXiv:2606.10815.
2. M. Meyer, *Norm rigidity and equality cases for the Dyn-Farkhi inequality*, arXiv:2608.13738.
3. M. Fradelizi, M. Madiman, A. Marsiglietti, A. Zvavitch, *The convexification effect of Minkowski summation*, EMS Surv. Math. Sci. 5 (2018) 1-64 (cited through 1 and 2, not opened).
4. *Convexification effects of L_p-sums*, arXiv:2611.32879 (keyword search only).
