# A uniform upper bound for the Favard length of iterated grids

**Source.** "Favard length and rectifiability" (survey), arXiv:2610.35502, Problem 5.5:
"Is it possible to estimate from above Fav(G_n(K)) in terms of n?" The survey adds that no upper bound
whatsoever is known which works simultaneously for all K, and that even for constant sequences
a bound independent of the constant would be interesting.

**Statement proved.** For K=(k_j)_{j>=1}, k_j>=2 integers, let G_n(K) be the iterated grid of the survey. Then

> **Theorem.** f(n) := sup_K Fav(G_n(K)) tends to 0 as n -> infinity.

**Verdict.** Affirmative answer, in the qualitative form "there is f(n)->0 with Fav(G_n(K)) <= f(n) for all K, n".
The proof uses a compactness argument and gives **no explicit rate** for general K. For fast growing K it does (Remark 4).
The only cited deep result is the classical Besicovitch projection theorem. The argument is AI-generated and has not
been refereed; there is no accepted Lean proof.

## 0. Conventions

s_n=(k_1...k_n)^{-2}. G_n(K) is a union of 1/s_n closed squares Q of side s_n (the family 𝒬_n), nested in n. In fact
G_n=A_n x A_n where A_n = { sum_{j<=n} s_{j-1} i_j/k_j : 0<=i_j<k_j } + [0,s_n]. A_n is symmetric about the centre of its
convex hull, so G_n is invariant (up to translation) under x<->y and under reflection in a vertical line. With
P_t(x,y)=x+ty, therefore

  Fav(G_n) = (4/π) ∫_0^1 |P_t(G_n)| (1+t²)^{-3/2} dt,  so  (√2/π) F_n <= Fav(G_n) <= (4/π) F_n,  F_n(K):=∫_0^1 |P_t(G_n(K))| dt <= 2.

If σ denotes the shift of sequences, G_{n+m}(K) is the union of 1/s_n translates of s_n G_m(σ^n K), hence

  (0.1) F_{n+m}(K) <= F_m(σ^n K),  and F_{n+1}(K) <= F_n(K).

For 0<t<=1 let h=h_t be the density of U+tV, U,V independent uniform on [0,1]: a trapezoid, supported on [0,1+t],
0<=h<=1, Lipschitz with constant 1/t, and {h>=1/2}=[t/2,1+t/2] has length 1. For Q in 𝒬_n let a_Q=P_t(lower left corner), and

  g_n(x)=Σ_Q h((x-a_Q)/s_n),  N_n(x)=#{Q: x∈P_t(Q)}.

So g_n is the density of the projection of the uniform probability on G_n; ∫g_n=1, ∫N_n=1+t<=2, 0<=g_n<=N_n, E_n:=P_t(G_n)={N_n>=1}.

**(0.2)** With k=k_{n+1} and ν=ν_{n,t} the uniform law on the k² numbers s_n(a+tb)/k², 0<=a,b<k: **g_n=g_{n+1}*ν.**
Indeed if i,a are uniform on {0..k-1} and U' uniform on [0,1], independent, then i/k+a/k²+U'/k² is uniform on [0,1]; apply this
in both coordinates inside each Q.

## 1. The one-level estimate

**Proposition 1.** For every 0<c<=2 there are R<∞ and c_2>0, depending only on c, and for each A>0 a function φ=φ_A, with A=A(c), such that
Φ_n(K):=∫_0^1∫ φ(g_n) dx dt lies in [0,1], is nonincreasing in n, and: if n>=1, k_{n+1}>=Rn and F_n(K)>=c, then
Φ_n(K)-Φ_{n+1}(K) >= c_2/n.

Here φ(s)=s-s²/(4A) for 0<=s<=2A and φ(s)=A for s>=2A: concave, C¹, nondecreasing, 0<=φ(s)<=s. (So 0<=Φ_n<=1.)

*Parameters.* τ=c/16, B=⌈64/c⌉, w=c/48, M=⌈16/c⌉, 2A=(B+1)M, c_1=τc/(16(B+1)), C_0=5500,
κ=min(w/2, 1/4, (c_1/(4C_0))²), R=max(4, 12/w, 18M/τ, 2/(κτ)).
Fix n>=1 with k:=k_{n+1}>=Rn, and set j_0=⌊κk/n⌋, ρ=j_0/k. As κk/n>=2/τ>=2,

  j_0>=1/τ,  κ/(2n)<=ρ<=κ/n,  j_0<=k/4,  j_0<=kw/2,  kw>=12.  Put s'=s_{n+1}=s_n/k².

**Step 1 (defect).** Write f=g_{n+1}. For a random variable X>=0 with mean m,
φ(m)-Eφ(X)=E[φ(m)+φ'(m)(X-m)-φ(X)]; the bracket is always >=0 and equals (X-m)²/(4A) if X,m<=2A.
By (0.2), used at each y with X=f(y-ζ), ζ~ν, and by translation invariance of dy (put x=y-ζ), for each fixed t

  (1.1) ∫φ(g_n)-∫φ(g_{n+1}) >= (1/4A) ∫ D(x) dx,  D(x):=∫ 1[f(x)<=2A, g_n(x+ζ)<=2A] (f(x)-g_n(x+ζ))² dν(ζ).

In particular Φ_n is nonincreasing.

**Step 2 (cells).** For *all* integers (i,j) let the cell (Q,i,j) be the square of side s' with lower left corner that of Q plus
s_n(i/k,j/k). For (i,j)∈[0,k)² these are the squares of 𝒬_{n+1}. With w_Q=k²(x-a_Q)/s_n the cell lies over x iff w_Q-k(i+tj)∈[0,1+t].

*Multiplicity.* Let T be the set of t∈[τ,1] such that no integer 1<=j<=k/B has dist(jt,Z)<=2/k. Then |[0,1]\T|<=τ+4/B. If two
cells of the same Q lie over the same x then |Δi+tΔj|<=2/k, so Δj≠0 (k>=4), and for t∈T, |Δj|>k/B. So for t∈T at most B+1 cells of
a given Q with j in a given interval of k consecutive integers lie over a given x. In particular f<=(B+1)N_n.

**Step 3 (a shift).** Fix t∈T. Let m=m(t) be an integer nearest to tj_0; 0<=m<=j_0. Let z=s_n(tj_0-m)/k, |z|<=s_n/(2k).
Over x+z the child (i',j') has argument w_Q+k(tj_0-m)-k(i'+tj')=w_Q-k(i+tj) with (i,j)=(i'+m,j'-j_0). Hence

  (1.2) f(x+z)-f(x)=Σ_Q [ Σ_{Enter} - Σ_{Lost} ] h(w_Q-k(i+tj)),

where Enter=S\[0,k)², Lost=[0,k)²\S, S=[m,k+m)x[-j_0,k-j_0). For every t,
- Enter ⊂ E*:={0<=i<k+j_0, -j_0<=j<k, and (i>=k or j<0)}, #E*<=2j_0k+j_0²<=4j_0k;
- Lost ⊂ L*:={(i,j)∈[0,k)²: i<j_0 or j>=k-j_0}, #L*<=2j_0k. E* and L* are disjoint and do not depend on t.

**Step 4 (double events are rare).** Let 𝓓⊂{(x,t)} be the set where for some Q,Q' (possibly equal), e∈E*, l∈L*, the cells (Q,e) and
(Q',l) both lie over x. Then

  (1.3) |𝓓| <= C_0(ρ^{3/2}+nρ²).

*One pair.* Let two cells of side s' have corners differing by Δ=(Δ_1,Δ_2), |Δ|:=|Δ|_∞>=4s'. Both lie over x only if
|Δ_1+tΔ_2|<=2s'. If this happens for some t∈[0,1], |Δ_1|<=|Δ_2|+2s', so |Δ_2|>=|Δ|/2. The set of such t has length <=4s'/|Δ_2|<=8s'/|Δ|, and
for each t the x-section has length <=2s'. So the pair contributes at most 16s'²/|Δ|.

*Q=Q'.* |Δ|=s_n|e-l|_∞/k>=ks'>=4s'. For fixed e, with r=⌈√(j_0k)⌉, Σ_{l∈L*}1/|e-l|_∞ <= Σ_{q<=r} 8q/q + 2j_0k/r <= 18√(j_0k).
Total over e, l and the 1/s_n squares: (1/s_n)·16s'²(k/s_n)·4j_0k·18√(j_0k)=1152 ρ^{3/2}.

*Q≠Q'.* Let d=d(Q,Q') be the sup-distance of the corners. d>=2s_n: if Q,Q' first separate at level a, their level-a ancestors have corners at
distance >=s_{a-1}/k_a=s_ak_a>=2s_a, and the corners of Q,Q' are displaced within these by at most s_a-s_n in each coordinate; so
d>=2s_n if a=n, and d>=s_a>=4s_n if a<n. As j_0<=k/4, |Δ|>=d-(5/4)s_n>=(3/8)d>=(3/4)s_n>=4s'. The contribution is at most
8j_0²k²·16s'²·(8/3)Σ_{Q≠Q'}1/d <= 342 ρ² Σ_{Q≠Q'} s_n²/d.

*Energy.* Σ_{Q≠Q'} s_n²/d(Q,Q') <= 16n. Take ordered pairs separating at level a whose level-a ancestors have index difference v∈Z²,
|v|_∞=q, 1<=q<k_a. Then d>=s_{a-1}q/k_a-s_a>=s_{a-1}q/(2k_a), since s_a=s_{a-1}/k_a²<=s_{a-1}/(2k_a). There are 8q vectors v, 1/s_{a-1} parents,
at most k_a² pairs of ancestors for each v, and (s_a/s_n)² descendant pairs. The sum is at most
(1/s_{a-1})·k_a²·(s_a/s_n)²·s_n²·Σ_{q<k_a}8q·2k_a/(s_{a-1}q) <= 16k_a⁴(s_a/s_{a-1})²=16. Sum over a<=n.
Together, |𝓓|<=1152ρ^{3/2}+5472nρ², which is (1.3).

**Step 5 (entering cells are not rare).** Fix t∈T. Divide the line into intervals I of length ws_n. Call I *clean* if neither I nor its
two neighbours contain an endpoint of any P_t(Q), Q∈𝒬_n; let 3I be the union of the three. There are at most 2/s_n endpoints, so the
non-clean intervals have total length <=6w. On 3I, I clean, the family {Q: x∈P_t(Q)} is constant. Since |{N_n>M}|<=2/M, the clean I with
1<=N_n<=M on 3I have total length at least |E_n(t)|-6w-2/M. For such I choose Q with 3I⊂P_t(Q), and write
I=a_Q+s_n[α,α+w]; thus w<=α and α+2w<=1+t. Claim: at least τj_0kw/8 cells (i,j)∈Enter of Q satisfy
(i+tj)/k∈[α,α+w-1/k].

- If α+w/2<=1: take -j_0<=j<=-1 and i+tj∈[kα,k(α+w/2)-2]. Then i>=kα>=kw>=j_0>=m, and i<=k-2+tj_0<k+m-1, so (i,j)∈S, j<0. For each j
 there are >=kw/2-3>=kw/4 values of i. Total >=j_0kw/4.
- If α+w/2>1: take k<=i<k+m and i+tj∈[k(α+w/2)+1,k(α+w)-1]. Then tj>=k+1+1-k-m=2-m>-tj_0, as m<=tj_0+1/2; and tj<=k(1+t-w)-1-k<k(t-w), so
 j<k-kw<=k-j_0. So (i,j)∈S, i>=k. For each i there are >=(kw/2-2)/t-1>=kw/4 values of j; and m>=τj_0-1/2>=τj_0/2. Total >=τj_0kw/8.

For each such cell the set {h>=1/2} is an interval of length s' contained in I (the cell's projection starts at relative position (i+tj)/k and has relative
length <=2/k²<=1/k). At most B+1 of them overlap at a point (Step 2, j in [-j_0,k-j_0)). So the set
𝒜_t of x lying in some such clean I, for which some Q has a cell in Enter with h>=1/2 at x, satisfies |𝒜_t∩I|>=τj_0kws'/(8(B+1))=(τρ/(8(B+1)))|I|, and

  |𝒜_t| >= (τρ/(8(B+1))) (|E_n(t)|-6w-2/M).

Integrating over t∈T, using |E_n(t)|<=2 and F_n>=c,

  (1.4) ∫_T|𝒜_t|dt >= (τρ/(8(B+1)))(c-2τ-8/B-6w-2/M) >= (τρ/(8(B+1)))·c/2=c_1ρ.

**Step 6 (conclusion).** By (1.3) and ρ<=κ/n, |𝓓|<=C_0ρ(κ^{1/2}+κ)<=2C_0κ^{1/2}ρ<=c_1ρ/2. So ∫_T|𝒜_t\𝓓_t|dt>=c_1ρ/2.
Let t∈T, x∈𝒜_t\𝓓_t, x∈I as above. Some Enter cell has h>=1/2 at x, hence no cell of L* of any Q' lies over x, and (1.2) gives f(x+z)-f(x)>=1/2.
All points x+ζ, x+z, x+z+ζ (ζ∈supp ν⊂[0,2s_n/k]) are within 2.5s_n/k<=ws_n of x, so lie in 3I. There N_n<=M, so f<=(B+1)M=2A, g_n<=M<=2A,
and g_n is a sum of the same at most M functions with Lipschitz constant 1/(τs_n); its values at any two of the points x+ζ_1, x+z+ζ_2 differ by at most
3M/(kτ)<=1/6. So for all ζ_1,ζ_2, |f(x)-g_n(x+ζ_1)|+|f(x+z)-g_n(x+z+ζ_2)|>=1/3. Hence either |f(x)-g_n(x+ζ)|>=1/6 for all ζ, or
|f(x+z)-g_n(x+z+ζ)|>=1/6 for all ζ, so D(x)>=1/36 or D(x+z)>=1/36. As z depends only on t, |{D>=1/36}|>=½|𝒜_t\𝓓_t| for each t∈T. By (1.1),

  Φ_n-Φ_{n+1} >= (1/4A)(1/36)(1/2)(c_1ρ/2) >= c_1κ/(1152 A n)=:c_2/n. ∎

**Corollary 2.** If 0<c<=2 and F_N(K)>=c then Σ{1/n : 1<=n<N, k_{n+1}>=Rn} <= 1/c_2, with R, c_2 depending only on c.
(F_n>=F_N>=c for n<N; telescope Φ_1<=1.)

## 2. A single sequence

**Lemma 3.** For each fixed K with finite entries, F_n(K)->0. (Known; stated in the survey.)
*Proof.* G(K)=∩G_n=𝐀x𝐀 with 𝐀=∩A_n, |𝐀|<=|A_n|<=1/(k_1...k_n)->0, and H¹(G(K))<=√2. If γ is a Lipschitz curve and S=γ^{-1}(𝐀x𝐀), then both coordinates of γ map S into
the null set 𝐀, so γ'=0 a.e. on S and H¹(γ(S))=0: G(K) is purely unrectifiable. By Besicovitch's projection theorem |P_t(G(K))|=0 for a.e. t. The compact sets G_n decrease
to G(K), so |P_t(G_n)|->|P_t(G(K))| and dominated convergence gives F_n(K)->0. ∎

## 3. Proof of the Theorem

F_n<=F_{n-1}, so sup_K F_n(K) is nonincreasing in n. Suppose it is >=2c>0 for all n; then for every n some K has F_n(K)>=c.
Let X=({2,3,...}∪{∞})^ℕ, compact metrizable (one-point compactification in each factor). Let Ω be the set of ω∈X such that

 for all n, r there is K with integer entries, F_n(K)>=c, and for j<=n: k_j=ω_j if ω_j<∞, k_j>=r if ω_j=∞.

- Ω≠∅: take K^{(m)} with F_m(K^{(m)})>=c; every limit point is in Ω (F_n(K^{(m)})>=F_m(K^{(m)}) for m>=n).
- Ω is closed: given ω^{(i)}->ω in Ω, and n, r, choose i with ω^{(i)}_j=ω_j when ω_j<∞, and ω^{(i)}_j>=r (possibly ∞) when ω_j=∞, j<=n; use the definition for ω^{(i)}.
- σ(Ω)⊂Ω: apply the definition with n+1 and (0.1), F_n(σK)>=F_{n+1}(K).

*Case 1: some ω∈Ω has only finitely many entries ∞.* A shift ω'=σ^pω∈Ω has none; then (definition of Ω) F_n(ω')>=c for all n, contradicting Lemma 3.

*Case 2: every ω∈Ω has infinitely many entries ∞.* Let Y⊂Ω be a minimal nonempty closed set with σ(Y)⊂Y (Zorn, compactness). Y=∪_L Y_L with Y_L={ω∈Y: ω_j=∞ for some j<=L}
closed. By Baire some Y_L contains a nonempty relatively open U⊂Y. Every ω∈Y has σ^iω∈U for some i>=0: otherwise the closure of its orbit is a closed invariant nonempty
subset of Y\U, against minimality. So the open sets σ^{-i}(U)∩Y cover Y; finitely many, i<=L', suffice. Hence, with H=L+L', each block of H consecutive entries of each
ω∈Y contains an ∞. Fix ω∈Y. Then Σ{1/n: n>=1, ω_{n+1}=∞}=∞, so there is N with Σ{1/n: 1<=n<N, ω_{n+1}=∞}>1/c_2. By definition of Ω (with n=N, r=⌈RN⌉) there is K with
F_N(K)>=c and k_{n+1}>=RN>=Rn whenever n<N and ω_{n+1}=∞. This contradicts Corollary 2. ∎

In particular, for constant sequences, sup_k Fav(G_n(k,k,k,...))->0. (Here Corollary 2 and Lemma 3 suffice: if k>=RN then log N<=1/c_2, so for
N=N(c) large only finitely many k remain.)

**Remark 4 (a rate for growing sequences).** Tracing constants, c_1~c³, κ~c⁶, A~c^{-2}, so c_2>=const·c^{11} and R<=const·c^{-7}. If k_{j+1}>=j·log(j+2) for all large j,
Corollary 2 on √N<=n<N gives Fav(G_N(K))<=C(log N)^{-1/11} for N large. No attempt was made to optimise.

## 4. Checks and what remains uncertain

`check.py` (same folder) tests with floating point: identity (0.2) (error 2e-14), the shift identity (1.2) (error 2e-12), the energy bound (values 1.5 to 6.1 against 16n),
and |𝓓|/(ρ^{3/2}+nρ²) (at most 1.1 in seven cases) and |𝒜\𝓓|/ρ (at least 1.1 there). The admissible constants of Proposition 1 (R is astronomically large) are not reachable numerically,
so the Proposition itself is supported by its proof only.

Not done: a rate for all K; a complete Lean proof (`draft.lean` has the statement and the plan). Besicovitch's theorem is not in Mathlib.

Prior art: our lookup and three web searches found no solution. GitHub was only partly searched (rate limits); Zenodo, the Palomar registry and Semantic Scholar could not be opened.
Novelty is therefore not certain.

Two other agents worked in parallel. Route A (`..._routeA/writeup.md`) claims the same theorem with a different one-level lemma (a Fourier coefficient bounded below);
it was read after this proof was complete and is not used here. Route B is developing a Lean proof through another monotone potential (unfinished when last looked at).
Common to all: a concave potential of the projected density. `check.py` also tests the cell count of Step 5 (20000 random draws, those outside the admissible range skipped; minimum 7.7 times the claimed
bound) and the sum over E* x L* of Step 4 (at most 0.04 of the claimed bound).

## References
- Survey on Favard length and rectifiability, arXiv:2610.35502, Problem 5.5 (Section 5, "Iterated grids").
- P. Mattila, Geometry of Sets and Measures in Euclidean Spaces, CUP 1995, Theorem 18.1 (Besicovitch-Federer projection theorem). Cited from memory.
