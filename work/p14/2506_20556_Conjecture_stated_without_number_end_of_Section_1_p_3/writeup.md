# The independence number of Γ(n, 1, n−s) for large n

**Source.** P. Heering, *On the Erdős–Ko–Rado problem of flags with type {1, n−3} of finite sets*, arXiv:2506.20556v1, end of Section 1 (unnumbered).

**Conjecture.** For s ≥ 2 the graph Γ(n,1,n−s) has independence number C(n,s+1) + (1/s)·C(s²,s+1) if n is large enough compared to s.

**Verdict: true, and n ≥ s²+1 suffices** (n ≥ s² if s ≥ 3). The conjecture itself is proved in `solution.lean`, accepted by the checker (submission `own_arXiv_2506_20556_Conjecture_at_the_end_5ed96b78`, axioms propext, Classical.choice, Quot.sound only).
The proof also gives α = s·C(n−1,s) for 3s−1 ≤ n ≤ s²+1.
Known before: s = 2 (Metsch, arXiv:2105.06764) and s = 3 (Heering), both with computer base cases. The proof below uses no computation.

## Notation

Replace (A,B) by (a,C), A={a}, C=[n]∖B: |C|=s, a∉C. For n > 2s, (a,C) and (b,D) are opposite iff C∩D=∅, a∈D, b∈C. "Independent" means no two members are opposite. V is the (linearly ordered) ground set, |V|=n; α(n) is the maximum size; r=s−1.

**Shifting** (as in the paper, in these terms). For i<j in V, the shift replaces mark j by i, and replaces i by j in C when i∈C, j∉C. It preserves independence and size (apply it to all members whose image is not already present), and lowers Σ(a − ΣC). So some maximum independent F is stable under all shifts:

- (S1) (j,C)∈F, i∉C ⇒ (i,C)∈F.
- (S2) (j,C)∈F, i∈C ⇒ (i,C−i+j)∈F.
- (S3) (a,C)∈F, a≠i,j, i∈C, j∉C ⇒ (a,C−i+j)∈F.

## 1. A shadow lemma

For a family H of r-subsets of a P-set X let L_e(H) be the number of e-subsets of X disjoint from some member of H. H is *up-shifted* if replacing an element by a larger one stays in H.

**Lemma 1.** Let H be up-shifted and t-intersecting (|K∩K'| ≥ t for all K,K'∈H, including K=K'), t≥1, r=d+t.
(a) If P ≥ 2d+t then L_d(H) ≥ |H|.
(b) If P ≥ 2d+t+1 then (d+1)·L_{d+1}(H) ≥ (P−r)·|H|.

(This is a case of Katona's shadow theorem in complementary form; here is a short proof.)

*Proof.* If P equals the lower bound, complementation is an injection from H to the counted sets, which proves both parts (P−r=d+1 in (b)). If d=0, H has at most one member and (a) is clear. Otherwise P ≥ 2d+t+1. Let y=min X, X'=X−y, A={K∈H: y∉K}, B={K−y: y∈K∈H}. Both are up-shifted in X'.

- B is t-intersecting: if |K∩K'| = t−1 for K,K'∈B, then |K∪K'| = 2d+t−1 < |X'|, so there is z∈X' outside K∪K'; then K+y and K'+z are in H and meet in t−1 points, a contradiction.
- L_{e+1}(H) ≥ L'_{e+1}(A)+L'_e(A), where L' refers to X' (count sets without y and with y).
- L'_e(B) ≤ L'_e(A) for e≤d: if J misses K∈B, then |J∪K| ≤ 2d+t−1 < |X'|, so some z∈X' is outside J∪K, and K+z∈A misses J.

(a) By induction L_d(H) ≥ L'_d(A)+L'_{d−1}(B) ≥ |A|+|B|.

(b) Put M=L'_d(A). Then M≥|A| by (a), and d·M ≥ d·L'_d(B) ≥ (P−r)|B| by induction (B consists of (r−1)-sets on P−1 points; if d=0, B is empty). By induction also (d+1)L'_{d+1}(A) ≥ (P−1−r)|A|. Hence (d+1)L_{d+1}(H) ≥ (P−1−r)|A| + M + dM ≥ (P−r)(|A|+|B|). ∎

## 2. Peeling the smallest point

Let F be shifted and independent, y=min V, N=n−2. For a∈V−y put on X_a=V∖{y,a} (N points)

G(a)={K: |K|=r, (y,K+a)∈F},  H(a)={K: |K|=r, (a,K+y)∈F}.

Members of F not involving y form an independent family on n−1 points. Double counting gives

(1) s·|F| ≤ s·α(n−1) + Σ_{a≠y} (|G(a)| + s|H(a)|).

By (S2) H(a)⊆G(a). By independence K∩J≠∅ for K∈H(a), J∈G(a). By (S3) both are up-shifted.

**Step I: if n ≥ s²+1 then α(n) ≤ α(n−1)+C(n−1,s).** H(a) is intersecting, so Lemma 1(b) with t=1 gives r·L_r(H(a)) ≥ (N−r)|H(a)| ≥ rs|H(a)|, because N ≥ s²−1=(s+1)r. The sets counted by L_r(H(a)) are not in G(a), so |G(a)|+s|H(a)| ≤ C(N,r). Sum over n−1 values of a: (n−1)C(n−2,s−1)=s·C(n−1,s). ∎

**Step II: if s ≥ 3 and 3s ≤ n ≤ s² then α(n) ≤ α(n−1)' + s·C(n−2,s−1)**, where α(n−1)' is any upper bound for α(n−1).

Let z=max V, M=n−s−1=N−r; then 2r+1 ≤ M ≤ r²+r−1. For a≠z put Y=X_a−z (P=n−3 points), and split by z: G0,H0 are the members without z, G1,H1 the (r−1)-sets K−z for members K with z.

- *H0 is 2-intersecting.* If K,K'∈H0 and x∈K∩K', then K'−x+z∈G(a) (up-shifted) must meet K, and z∉K, so K∩K' has a second point.
- J∈G1 meets every K∈H0, and J∈H1 meets every K∈G0. With ℓ_H=L_{r−1}(H0), ℓ_G=L_{r−1}(G0) in Y: |G1| ≤ C(P,r−1)−ℓ_H, |H1| ≤ C(P,r−1)−ℓ_G.
- ℓ_G ≥ ℓ_H; M·ℓ_G ≥ r|G0| (double counting of disjoint pairs, P−r+1=M); (r−1)ℓ_H ≥ (M−1)|H0| (Lemma 1(b), t=2).

Since M ≤ rs,
s·ℓ_G−|G0| ≥ (s−M/r)ℓ_G ≥ (s−M/r)ℓ_H, so ℓ_H+sℓ_G−|G0|−s|H0| ≥ θ|H0| with θ=(s+1−M/r)(M−1)/(r−1) − s.

Now r(r−1)θ − 2(r+1)(r−1) = (r²+r−1−M)(M−r−2) ≥ 0, so θ ≥ 2s/r and Mθ ≥ s. Therefore, for a≠z,

(2) M(|G(a)|+s|H(a)|) + s|H0(a)| ≤ M(s+1)C(n−3,s−2).

For a=z: |G(z)| ≤ C(n−2,r). If K∈H(z), then by (S1) K∈H0(a) for each of the N−r=M points a∉K∪{y,z}; so M|H(z)| ≤ Σ_{a≠y,z}|H0(a)|. Add (2) over the n−2 values a≠z; the terms s|H0(a)| pay for M·s|H(z)|:

Σ_a(|G(a)|+s|H(a)|) ≤ (n−2)(s+1)C(n−3,s−2)+C(n−2,s−1) = ((s+1)(s−1)+1)C(n−2,s−1) = s²C(n−2,s−1).

Insert this in (1). ∎

## 3. Base case n = 3s−1: α(n) ≤ s·C(n−1,s)

This is the case a=1, b=n−s, a+3b=2n of Metsch's Theorem 4.1 (arXiv:2105.06764). Arrange V on a circle in any order; to each arc C of s consecutive points attach as mark the middle of the 2s−1 remaining points. An arc of length s disjoint from C contains this mark, so two such flags are opposite iff the arcs are disjoint. By Katona at most s of the n flags are in F. Averaging over all arrangements, |F| ≤ (s/n)·n·C(n−1,s). ∎

## 4. Upper bound

For s≥3, 3s−1 ≤ s². Section 3 and Step II with Pascal's rule give α(n) ≤ s·C(n−1,s) for 3s−1≤n≤s². For n=s²,

s·C(s²−1,s) = ((s+1)/s)·C(s²,s+1) = C(s²,s+1)+(1/s)C(s²,s+1).

Step I with Pascal's rule gives α(n) ≤ C(n,s+1)+(1/s)C(s²,s+1) for all n≥s². For s=2, 3s−1=5=s²+1 and 2·C(4,2)=12=C(5,3)+2; continue with Step I from n=5.

## 5. Lower bound

On m points the star {(a,C): z∈C} (z fixed) is independent with (m−s)C(m−1,s−1)=s·C(m−1,s) members. Adding a new point y and all flags (y,C), C⊆V, to an independent family on V keeps it independent, since no C contains y, and adds C(|V|,s) members. Start at m=s² and use Pascal's rule. ∎

## Checks

- The formulas agree with the values in the literature: s=2, n=5: 12; s=3, n=8,9,10: 105, 168, 252 (Table 2 of the source).
- The whole argument (Sections 1–5) is formalized in `solution.lean`. There Γ(n,1,n−s) is defined by the paper's own definition of opposite flags (all members pairwise opposite), with `SimpleGraph.indepNum`; the reduction to pairs (a,C) is part of the proof.

## Literature check

No later proof was found by web search (seen as extracts only) or in the local trackers. Zenodo, Palomar and Semantic Scholar could not be opened, and some GitHub searches hit rate limits, so priority is not certain. No classification of the extremal families is claimed.

## References

- P. Heering, arXiv:2506.20556 (read).
- K. Metsch, *Erdős–Ko–Rado sets of flags of finite sets*, JCTA 191 (2022) 105641, arXiv:2105.06764 (read in part).
- G. Katona, *Intersection theorems for systems of finite sets*, 1964 (shadow theorem; background, not consulted).
