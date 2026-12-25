# Conjecture 1.3 of arXiv:2609.05058 (dense regular graphs are Maxwell-sharp): no counterexample found; proof outside a window n - 4D = O(sqrt n)

**Source.** J. Haslegrave, P. Michaeli, A. Nixon, *Rigidity of complements of bounded-degree graphs*, arXiv:2609.05058, Conjecture 1.3
(regular dense case of a conjecture of Krivelevich, Lew and Michaeli).

**Statement.** rig(G) is the largest 0<=d<=n-1 with G generically d-rigid, M(G) the largest 0<=d<=n-1 with dn - C(d+1,2) <= |E(G)|.
Always rig(G) <= M(G). Conjecture: rig(G)=M(G) for every k-regular G on n vertices with k >= (3n-6)/4.

**Verdict: partial.** Write F for the complement of G; F is D-regular, D = n-1-k, and k >= (3n-6)/4 means n >= 4D-2.
Let r be the least integer with |E(F)| <= r(r+1)/2. Then M(G) = n-1-r.

> **Theorem A.** Let F be any graph with maximum degree <= D and |E(F)| <= r(r+1)/2, r >= 4D-4, r <= n-1. Then the complement of F is generically (n-1-r)-rigid.
>
> **Theorem B.** Let F be D-regular, r as above, t = r-2D >= 1. If 2t^2+t >= r+2, then the complement of F is Maxwell-sharp.
>
> **Theorem C.** The conjecture holds whenever 1 <= D <= n/4 - sqrt(n).

Consequences.
1. Every G with minimum degree >= n-3 is Maxwell-sharp: the exclusion of C3 and C4 components in Theorem 1.4 of the paper is not needed (computer check for |E(F)|<=6).
2. The conjecture holds for all k >= n-4 (exhaustive computer check for n<=18, D=3), and for k = n-5 except possibly n=18.
3. Conjecture 1.7 of the paper holds: if max degree of F is <= D=o(n), then rig(complement) >= n-1-max(4D-4, ceil(sqrt(nD))) = (1-o(1))n.
4. What stays open in Conjecture 1.3 is a window -2 <= n-4D < 4 sqrt(n). `table.py` lists it exactly for D<=40 (e.g. D=10: only n in 38..42).

The search (section 7) found no counterexample.

## 1. Duality

**Lemma 1.** Let 0<=d=n-1-r. The complement of F is generically d-rigid iff for generic a_1,...,a_n in K^r the products a_i a_j (ij in E(F)) are linearly independent in Sym^2(K^r). (K=R.)

*Proof.* For generic p, the stresses of K_n in R^d are the symmetric n x n matrices S with S(p,1)=0 (off-diagonal entries are the stress, the diagonal is then forced). The column space of (p,1) has dimension d+1, so these are the matrices S=A^T X A, where the rows of the r x n matrix A span its orthogonal complement and X is a symmetric r x r matrix.
The complement of F is d-rigid iff deleting E(F) from K_n keeps the rank, i.e. iff E(F) is independent in the dual matroid, i.e. iff the restriction S -> (S_ij)_{ij in E(F)} is onto. With a_i the columns of A, S_ij = a_i^T X a_j; so this says that the a_i a_j are independent. As p varies, A runs over the matrices whose row space is a generic r-space orthogonal to 1. Scaling the a_i by nonzero factors does not change independence, and a generic r x n matrix (r<n) can be scaled so that its columns sum to 0. ∎

A linear dependency is a symmetric C != 0 with zero diagonal and support in E(F) such that A C A^T = 0.

It is enough to find one A over one finite field F_Q for which the products are independent: a maximal minor, a polynomial with integer coefficients, is then not zero.

## 2. Counting

Let Q run through the powers of a fixed odd prime. For p>=2 write h=floor(p/2) and

- cod(p) = hr - h(h-1)/2 if p=2h, h<r;
- cod(p) = (h+1)r - h(h+1)/2 if p=2h+1, h<r;
- cod(p) = r(r+1)/2 if h>=r.

**Lemma 2.** For a symmetric C of rank p over F_Q, the number of r x n matrices A with A C A^T=0 is at most c Q^{rn-cod(p)}, c=c(n).

*Proof.* C defines a nondegenerate form on a p-dimensional quotient of F_Q^n, so the number is Q^{r(n-p)} times the number of r-tuples of vectors of F_Q^p that span a totally isotropic space. If the span has dimension k (k<=min(h,r)), choose which k vectors form a basis, then choose them one after the other: the i-th is an isotropic vector of the orthogonal space of the previous ones, a space of dimension p-i+1 on which the form is not zero (its radical has dimension i-1 <= h-1), so there are at most 2Q^{p-i} choices.
The other r-k vectors have Q^k choices each. The exponent is f(k)=kp-k(k+1)/2+k(r-k), and f(k)-f(k-1)=p+r+1-3k >= 1 for k<=min(h,r). So the maximum is at k=min(h,r), and rp-f(min(h,r)) = cod(p). ∎

**Lemma 3.** Suppose that for each p>=2, the number of symmetric C over F_Q with zero diagonal, support in E(F) and rank p is at most c Q^{N(p)} with an integer N(p) <= cod(p), c independent of Q. Then the products are generically independent.

*Proof.* A and C, and A and sC (s != 0), have the same equation. So the number of A that admit some C is at most sum_p c'Q^{N(p)}/(Q-1) * Q^{rn-cod(p)} <= c''Q^{rn-1} < Q^{rn} for large Q. ∎

Always N(p)=|E(F)| is allowed, and |E(F)|<=r(r+1)/2. So only p <= 2r-1 matters (and p=1 cannot occur, the diagonal being 0).
Also p=2r-1 is fine: cod(2r-1)=r^2-r(r-1)/2=r(r+1)/2.

## 3. Theorem A

Let C have rank p and let B be a set of p rows that is a basis of the row space. As C is symmetric, C[B,B] is nonsingular and C=C[V,B]C[B,B]^{-1}C[B,V]. So C is determined by its entries on the edges that meet B; there are at most pD-e(B) of these.
C[B,B] has no zero row and zero diagonal, so F[B] has no isolated vertex and e(B)>=ceil(p/2). There are at most 2^n sets B, so N(p)=pD-ceil(p/2) is allowed.

- p=2h, h<=r-1: 2hD-h <= hr-h(h-1)/2 iff 2D-1 <= r-(h-1)/2; the worst case h=r-1 is r>=4D-4.
- p=2h+1, h<=r-2: (2h+1)D-(h+1) <= (h+1)(2D-1), and this is <= (h+1)(r-h/2) if 2D-1 <= r-(r-2)/2, i.e. r>=4D-4.
- p>=2r-1: see section 2. ∎

*Consequence 1.* Let max deg F<=2. For r>=4 use Theorem A (D=2). If r<=3 then |E(F)|<=6; isolated vertices play no role, so finitely many F remain, and all were checked (section 7).
*Consequence 2.* D=1: r>=0 always suffices. D=2: consequence 1. D=3: r>=8 if 3n>56, i.e. n>=20 (n is even); n=10,...,18 were checked exhaustively. D=4: `table.py` (sections 4-6) covers every n>=14 except 14 and 18; n=14 was checked exhaustively.
*Consequence 3.* Take r = max(4D-4, ceil(sqrt(nD))) in Theorem A, as |E(F)|<=nD/2.

## 4. A better count

Let F have maximum degree <=D, m edges, and let C be as before, of rank p. Fix a real number lambda in [0,1].

**Lemma 4.** C is determined by a choice of vertex sets (at most 2^{5n} choices) and by its entries on a set of edges of size at most

  (1-lambda)Dp + lambda^2 m + L,  where L = max over 0<=q<=p of q(1-q/n)/2.

So N(p) = floor of this number is allowed.

**Set-up.** For T in V let rho(T) = rank C[T,V], a matroid rank function on V. Let S maximise lambda|S|-rho(S), and U=V\S. Choose

- P1 in S: a basis of the rows of C[S,S], |P1|=a. As C[S,S] is symmetric, C[P1,P1] is nonsingular;
- B1 in S: a basis of the rows of C[S,V], |B1|=rho(S);
- P2 in U: columns of C[S,U] that extend the columns of C[S,S] to a spanning set of the column space of C[S,V], minimal, so |P2|=rho(S)-a;
- B2 in U: such that B1 ∪ B2 is a basis of the rows of C, |B2|=p-rho(S).

**C is determined** by its entries on (i) edges inside S that meet P1, (ii) edges between S and U that meet B1 or P2, (iii) edges inside U that meet B2:
(i) gives C[S,S] as in section 3. The columns P1 ∪ P2 are a basis of the column space of C[S,V] and B1 is a basis of its rows, so C[S,V]=C[S,P1∪P2] C[B1,P1∪P2]^{-1} C[B1,V], and all entries on the right are known by (i), (ii). Now all of C[S,V] and C[V,S] is known, with (iii) also C[B2,V], hence C[B,V] for B=B1∪B2, and C=C[V,B]C[B,B]^{-1}C[B,V].

**The four matroids.** B1 runs over the bases of M1, the matroid of rho on S. B2 runs over the bases of M2, the contraction rank rho(S∪T)-rho(S) on U. P1 runs over the bases of N1, with rank r1(T)=rank C[T,S] on S. P2 runs over the bases of N2, with rank r2(T) = rank C[S,S∪T]-rank C[S,S] on U.
The four sets can be chosen independently of each other. For a vector x and a set T write x(T) for the sum over T. Recall that max{z(E): z in the independent polytope of a matroid with rank function f, z<=u} = min_T f(T)+u(E\T).

- *There is x in the base polytope of M1 with x<=lambda:* rho(T)+lambda|S\T| >= rho(S) for T in S, as S is a maximiser.
- *There is y in the base polytope of M2 with y>=lambda:* rho(S∪T)-rho(S) >= lambda|T| for T in U, as S is a maximiser. So the constant vector lambda is in the independent polytope, and it extends to a base.
- *There is z in the base polytope of N1 with z<=x:* x(S\T) = rho(S)-x(T) >= rho(S)-rho(T) >= r1(S)-r1(T). The last step: the rows of C[S,S] are the images of the rows of C[S,V] under a linear map, and a linear map does not increase the dimension of a quotient.
- *There is w in the base polytope of N2 with w<=y:* the same argument, as N2 comes from M2 (columns of C modulo the columns in S) by restricting columns to the rows in S.

Also z(S)=a, x(S)=rho(S), w(U)=rho(S)-a, y(U)=p-rho(S). With c=x-z >= 0 we get c(S)=w(U).

**Rounding.**

**Lemma 5.** Let z be in the base polytope of a matroid on E and H a graph on E. There is a random basis P with P(v in P)=z_v and
E #{uv in E(H): u,v not in P} >= sum_{uv in E(H)}(1-z_u)(1-z_v) - (1/2) sum_v z_v(1-z_v).

*Proof* (swap rounding of Chekuri, Vondrák and Zenklusen). Write z as a convex combination of bases with weights b_l. While two different bases B, B' with weights b,b' remain, take i in B\B' and j in B'\B such that B-i+j and B'-j+i are bases (symmetric exchange). With probability b/(b+b') replace B' by B'-j+i, otherwise replace B by B-i+j. The current vector Z changes by b'(e_i-e_j) with probability b/(b+b') and by -b(e_i-e_j) with probability b'/(b+b'), so the mean change is 0. The process ends almost surely in a single basis (|B\B'| drops by one in every step), so E P = z.
Let g(Z)=sum_{uv in E(H)}(1-Z_u)(1-Z_v). Along Z+s(e_i-e_j), g is linear in s if ij is not an edge, and linear minus s^2 if it is. So the expected loss of g in a step is at most E s^2. In the same step E sum Z_v^2 grows by 2E s^2. Its total growth is sum z_v - sum z_v^2, so the total loss is at most half of this. ∎

Choose P1, B1, P2, B2 independently with marginals z,x,w,y, where P1 and B2 come from Lemma 5 (H=F[S] and H=F[U]). The expected number of edges in (i)-(iii) is at most W + L', where

W = sum_{uv in E(S)} [1-(1-z_u)(1-z_v)] + sum_{uv, u in S, v in U} [1-(1-x_u)(1-w_v)] + sum_{uv in E(U)} [1-(1-y_u)(1-y_v)],

L' = (1/2)sum_S z(1-z) + (1/2)sum_U y(1-y) <= q(1-q/n)/2 with q=a+p-rho(S) <= p (concavity of s(1-s)). So L'<=L.

**Main inequality:** W <= (1-lambda)Dp + lambda^2 m.

*Proof.* As p=x(S)+y(U), and each vertex u has D slots, deg(u) of them used by edges, the difference of the two sides is Sum1+Sum2+Sum3+Rest with

- Sum1 over edges uv in S of (1-z_u)(1-z_v)-1+lambda^2+(1-lambda)(x_u+x_v);
- Sum2 over edges uv, u in S, v in U, of (1-x_u)(1-w_v)-1+lambda^2+(1-lambda)(x_u+y_v);
- Sum3 over edges uv in U of (1-y_u)(1-y_v)-1+lambda^2+(1-lambda)(y_u+y_v);
- Rest >= (1-lambda) sum_{u in S} x_u(D-deg u).

We use the identity (1-s)(1-s')-1+lambda^2+(1-lambda)(s+s') = (s-lambda)(s'-lambda).

*Sum3* = sum (y_u-lambda)(y_v-lambda) >= 0.
*Sum1:* with z=x-c, (1-z_u)(1-z_v) = (1-x_u)(1-x_v)+c_u(1-x_v)+c_v(1-x_u)+c_uc_v, and x<=lambda. So Sum1 >= (1-lambda) sum over these edges of (c_u+c_v).
*Rest* >= (1-lambda) sum_{u in S} c_u(D-deg u).
Together, Sum1+Rest >= (1-lambda)[D c(S) - sum_{cross edges} c_u] and D c(S)=D w(U) >= sum_{cross edges} w_v. So Sum1+Rest >= (1-lambda) sum_{cross edges uv}(w_v-c_u).
*Sum2* = sum_{cross edges}[(x_u-lambda)(w_v-lambda)+(1-lambda)(y_v-w_v)].
So it is enough that for each cross edge

  (1-lambda)(w-c)+(x-lambda)(w-lambda)+(1-lambda)(y-w) >= 0,  where 0<=c<=x<=lambda<=y<=1, 0<=w<=y.

If w<=lambda, the second term is >=0, and the first and third add up to (1-lambda)(y-c) >= 0.
If w>lambda, put A=w-lambda in [0,1-lambda] and B=lambda-x>=0. The first term is >= (1-lambda)(w-x)=(1-lambda)(A+B), the second is -AB >= -(1-lambda)B, the third is >=0. ∎

As the expected number of edges is at most W+L, some choice has at most that many. This proves Lemma 4. ∎

## 5. Theorem B

Let F be D-regular, m=nD/2, 2<=p<=2r-1, and take lambda=p/n. (nD>r(r-1) and 2D<=r-1 give n>2r, so p<n.) With h=p/2 (now possibly a half-integer) Lemma 4 gives N(p) <= 2hD(1-h/n)+L.

*Bound for L:* L<=h-3h^2/(2n). If lambda<=1/2, then L=h(1-lambda) with lambda=2h/n. If lambda>=1/2, then L=n/8, and the claim reads 1<=4lambda-3lambda^2, i.e. (3lambda-1)(1-lambda)>=0.

*Bound for cod:* cod(p) >= hr-h(h-1)/2 for all p<=2r-1. This is an equality for even p. For odd p the difference is r/2+1/8-p/4 >= 0.

So it is enough that, after division by h, 2D(1-h/n)+1-3h/(2n) <= r-(h-1)/2, i.e.

  (2D-r+1/2) + h(1/2 - (2D+3/2)/n) <= 0  for 0<=h<=r.

The left side is linear in h. At h=0 it is 1/2-t<0. At h=r use r/n >= D/(r+1) (from nD<=r(r+1)) and D=(r-t)/2: it is at most
2D-r/2+1/2-D(2D+3/2)/(r+1) = [r/2+1-t/2-t^2]/(2(r+1)), and this is <=0 iff 2t^2+t>=r+2. ∎

## 6. Theorem C

Let g=n/4-D>=sqrt(n), D>=1; so n>=24. Put s=2 sqrt(D/n) in (0,1); so sqrt(nD)=ns/2 and g=n(1-s^2)/4. From r(r+1)>=nD we get r+1/2>=sqrt(nD), and from r(r-1)<nD, r <= 1/2+sqrt(nD+1/4) < sqrt(nD)+0.6.
Let T=t+1/2. Then T >= sqrt(nD)-2D = 2gs/(1+s), and 2t^2+t=2T^2-T. We need t>=1 and 2T^2-T >= sqrt(nD)+2.6.

- s>=1/2: g>=sqrt n gives 2T^2 >= 8ns^2/(1+s)^2 >= (16/9)ns, as 8s/(1+s)^2 is increasing on (0,1). With X=ns>=12, 2T^2-T >= (16/9)X-sqrt(8X/9) >= X/2+2.6.
- s<1/2: T >= ns(1-s)/2 >= ns/4 = X/2 with X=sqrt(nD)>=sqrt 24, and 2T^2-T >= X^2/2-X/2 >= X+2.6.

In both cases T>=2.4, so t>=1.9. Theorem B applies. ∎

`table.py` evaluates, for D-regular F, the bound min(floor of Lemma 4 with lambda=p/n, pD-ceil(p/2), nD/2) <= cod(p) for all p directly, and also tests Theorem C for all D<3000 (n in a range above the threshold). Pairs (n,D) not covered, for small D:
D=2: n=6; D=3: n=10,14; D=4: n=14,18; D=5: n=18,22; D=6: n in 22..26; D=10: n in 38..42; D=40: 7 values in 158..170.
The cases with D=2, D=3 and (14,4) are settled by exhaustive computation. So the first open case is D=4, n=18.

## 7. Computations (search for a counterexample)

By Lemma 1, independence of the a_i a_j for one choice of a_i over F_p (p=2^31-1) proves Maxwell-sharpness. `exh.cpp` reads graphs in graph6 format from nauty's geng; `fam.cpp` treats structured families.

- All D-regular F: D=2, n in {6,...,10,12}; D=3, n=10,12,14,16,18 (21, 94, 540, 4207, 42110 graphs); D=4, n=14 (88193 graphs). All Maxwell-sharp.
- All F without isolated vertices with max degree <=2 and at most 6 edges: all sharp.
- All circulant and bicirculant F with n<=34 and D<=(n+2)/4 (89890 connection sets): all sharp.
- 781181 further structured F with n<=50 (blow-ups, disjoint unions of unequal pieces, these with a few random edge switches): all sharp.
- Annealing over bipartite 5-regular F with n=18 (the tight case r=9, 45 edges, dimension 45), minimising ranks in dimensions r-1 and r-2: about 5*10^5 graphs, no counterexample.
- Control: the program does report the complement of K_{3,3} (n=6, outside the range of the conjecture).
- `ineq.py`: 6*10^5 random tests of the main inequality of section 4; smallest slack 0 up to rounding.

The first two items are complete finite lists, and only they are used in the proofs above; the rest is evidence.

## 8. What is open

The window left by `table.py`, in particular the tight cases n=4D-2 (r=2D-1, |E(F)| = r(r+1)/2). There the main term of Lemma 4 agrees with cod(p) up to terms of order h, and the loss in Lemma 5 is too large. A proof would have to use the relations between rows outside the basis (nonadjacent pairs and the zero diagonal), which are not used here.
The proof is not formalised in Lean; `draft.lean` contains the statement.

## References

- arXiv:2609.05058 (source; read). M. Krivelevich, A. Lew, P. Michaeli, *Minimum degree conditions for graph rigidity*, arXiv:2412.14364; T. Jordán, X. Liu, S. Villányi, *Degree sum conditions for graph rigidity*, arXiv:2510.25689 (both seen only as search extracts and as cited in the source).
- C. Chekuri, J. Vondrák, R. Zenklusen, *Dependent randomized rounding via exchange properties of combinatorial structures*, FOCS 2010 (swap rounding; quoted from memory, the proof is given above).
- Prior-art check: cloud/prior.py (partly rate-limited; Zenodo, Palomar and Semantic Scholar not reachable) and three web searches found no solution.
