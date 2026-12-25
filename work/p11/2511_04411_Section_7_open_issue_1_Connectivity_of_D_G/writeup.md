# D*(G) is connected for every finite non-nilpotent group G

**Source.** A. Das, A. Mandal, L. Sarkar, *The Difference Subgroup Graph of a Finite Group*,
arXiv:2511.04411v1, Section 7, open issue 1.

**Statement.** For a finite group G, D(G) has the non-trivial proper subgroups of G as vertices, and
distinct H, K are adjacent iff ⟨H,K⟩ = G and HK ≠ G. D*(G) is D(G) without its isolated vertices.
The paper believes, and leaves open: *if G is non-nilpotent, then D*(G) is connected.*

**Verdict.** True. The proof below is elementary: Frattini's argument, Sylow's theorems and Burnside's
transfer theorem. No classification result is used.

## Conventions

H ~ K means ⟨H,K⟩ = G and HK ≠ G. This forces H ≠ K and both to be non-trivial and proper.
If HK = G then H^x K^y = G for all x, y. Let 𝒩 be the set of non-normal maximal subgroups of G. It is
non-empty exactly when G is not nilpotent. For T in 𝒩 let T_G be its core. Call a subgroup X **good**
if for some T in 𝒩 we have X ≰ T_G and XT ≠ G; otherwise **bad**. So X is bad iff for every T in 𝒩
either X ≤ T_G or XT = G. Each T in 𝒩 is good.

## Step 1. A good X is adjacent to a member of 𝒩

X ≰ T^g for some g. Then ⟨X,T^g⟩ = G by maximality, and XT^g ≠ G.

## Step 2. All members of 𝒩 lie in one component

Let T1 ≠ T2 be in 𝒩. If T1T2 ≠ G they are adjacent; this covers conjugates, since TT^g = G forces
T^g = T. Let T1T2 = G, D = T1∩T2 and N_i the core of T_i. If some L has L ≰ N1, L ≰ N2, LT1 ≠ G and
LT2 ≠ G, then L is adjacent to a conjugate of T1 and to one of T2, and we are done.

* If D ≰ N1 and D ≰ N2, take L = D.
* Otherwise let D ≤ N1 (the other case is symmetric). Suppose there is L with N1 < L < T1. Then
  LT1 = T1 ≠ G. If LT2 = G, then T1 = L(T1∩T2) = LD = L, a contradiction. If L ≤ N2, then
  L ≤ T1∩T2 = D ≤ N1, a contradiction. So L works.
* If there is no such L, then T1/N1 has prime order q (take an element of prime order). If N1 ≰ T2,
  then N1T2 = G and T1 = N1(T1∩T2) = N1, which is false. So N1 ≤ T2 and D = N1. Pass to
  G/N1. There P = T1/N1 has order q and is maximal and non-normal, so P is its own normaliser. Hence P is a
  Sylow q-subgroup, and N(P) = P is abelian. By Burnside, P has a normal complement M. Now T2/N1 has
  order |G:T1| = |M|, which is prime to q, so its image in the group (G/N1)/M of order q is
  trivial. Thus T2/N1 = M is normal, a contradiction.

So it suffices to show: **(\*)** if G is non-nilpotent and H ~ K, the component of H contains a good vertex.

## Step 3. Reduction

Let G be a counterexample to (\*) of least order, and Γ a component of D(G) that has an edge and only
bad vertices.

**(3a) If H ~ K in Γ and 1 ≠ W is normal in G, then HKW = G.** Suppose HKW ≠ G. Then
H ~ KW ~ HW are edges in Γ, so we may replace H, K by HW, KW and assume W ≤ H∩K.

*Every T in 𝒩 contains W.* Suppose T does not; then TW = G. Put Z = K∩T, so K = WZ. Then
⟨H,Z⟩ ≥ ⟨H,WZ⟩ = G as W ≤ H, and HZ ⊆ HK ≠ G. So Z is in Γ and Z is bad. As ZT = T ≠ G, we get
Z ≤ T_G. Likewise H∩T ≤ T_G. So H, K ≤ W T_G and G = W T_G. Hence T = T_G(W∩T), and W∩T ≤ K∩T ≤ T_G
gives T = T_G, a contradiction.

So 𝒩 corresponds to the non-normal maximal subgroups of G/W, which is therefore non-nilpotent. In G/W the edge
H/W ~ K/W lies in a component whose preimages all lie in Γ, and a good vertex there would have a good
preimage. So G/W is a smaller counterexample, a contradiction.

**(3b) A vertex H of Γ contains no non-trivial normal subgroup W of G.** Otherwise HKW = HWK = HK ≠ G.

**(3c) For X in Γ with normal closure A and any Y ≤ G: ⟨X,Y⟩ = G iff AY = G.** Let T be a maximal
subgroup containing X. If T is normal, A ≤ T. If T is in 𝒩, then XT = T ≠ G and X is bad, so X ≤ T_G and A ≤ T.
So X and A lie in the same maximal subgroups.

## Step 4. The main argument

Choose an edge H ~ K in Γ with |H|+|K| least. Let A, B be the normal closures of H, K, and
D = A∩B. By (3c), AK = G = HB. So A = H(A∩B) = HD and B = KD. Let H0 = H∩B = H∩D and K0 = K∩A = K∩D.

**(4a) Every Sylow subgroup S of K0 is normal in K (and likewise for H0 in H).** By Frattini
K = K0 N_K(S), so A N_K(S) = AK = G and ⟨H,N_K(S)⟩ = G by (3c). Also H N_K(S) ⊆ HK ≠ G. So
H ~ N_K(S), and N_K(S) = K by minimality.

**(4b) Let R ≤ A be normal in G, S a Sylow q-subgroup of R, and S ≤ Y ≤ N_G(S) with AY = G. Then
HY = G.** If S is normal in G and S ≠ 1, then HKS = G by (3a). We do not need this case, so assume S is not
normal in G. Take a maximal T ≥ N_G(S). If M is normal in G and S ≤ M, then S is a Sylow subgroup of M∩R, so
G = (M∩R)N_G(S). Applied to M = T and to M = T_G this shows that T is not normal and S ≰ T_G. As
Y ≤ T, YT ≠ G, so Y is good. By (3c) ⟨H,Y⟩ = G. If HY ≠ G, then Y is in Γ, a contradiction.

**(4c) D = H0 N_D(S) for every Sylow subgroup S of D.** If S is normal in G this is clear. Otherwise put
Y = N_B(S) ≥ S. By Frattini B = D N_B(S), so AY ⊇ AB = G, and (4b) with R = D gives H N_B(S) = G. For d in
D write d = hy; then h = dy^{-1} is in H∩B = H0 and y is in D. Symmetrically D = K0 N_D(S).

**(4d) For each prime p, the Sylow p-subgroups of H0 and of K0 lie in O_p(D).** Let P0 be the Sylow
p-subgroup of H0 and S1 ≥ P0 a Sylow p-subgroup of D. By (4c) every Sylow p-subgroup of D is S1^h with
h in H0, and it contains P0^h = P0 by (4a).

**(4e) D ≠ 1, and D is nilpotent.** If D = 1, then A = HD = H is normal in G, against (3b).
Let F = F(D), the product of the O_p(D). By (4d) H0, K0 ≤ F. For any normal W ≠ 1 of G with W ≤ D:

  D = H0 K0 W.  (1)

Indeed write d = hkw by (3a); then h is in B and k is in A. If F ≠ 1, take W = F in (1): D = F. If
F = 1, then H0 = 1, and (4c) says every Sylow subgroup of D is normal in D, so D = F = 1, a contradiction.

**(4f) D is an r-group for some prime r.** Otherwise D = L × L' with L = O_l(D) ≠ 1 and L' the
Hall l'-subgroup, L' ≠ 1. Both are normal in G. Use (1) with W = L' and compare L-components: every x in L is
h1k1 with h1 in H0∩L, k1 in K0∩L (components of elements of H0 and K0 are powers of them). Use (1) with W = L:
every y in L' is h2k2 with h2 in H0∩L', k2 in K0∩L'. So xy = (h1h2)(k1k2) and D = H0K0. Then
HK ⊇ H(H0K0)K = HDK = AK = G, a contradiction.

**(4g) A is an r-group (and likewise B).** Let q ≠ r be a prime dividing |A|. |A:H| = |D:H0| is a power of r, so
H contains a Sylow q-subgroup S ≠ 1 of A. By (3b) S is not normal in G. Apply (4b) with R = A,
Y = N_G(S), where AY = G by Frattini: H N_G(S) = G. So every G-conjugate of S is an
H-conjugate of S and lies in H. Then the normal closure of S in G is a non-trivial normal subgroup of G
inside H, against (3b).

**(4h) End.** G = AB is a product of two normal r-subgroups, so G is an r-group and nilpotent, a
contradiction. This proves (\*).

By Step 1 and (\*) every non-isolated vertex is connected to a member of 𝒩. By Step 2 those are all in one
component. The members of 𝒩 are themselves non-isolated, so D*(G) is non-empty and connected. ∎

## Computational check

`dstar.g` (GAP with the SmallGroups library) counts the components of D*(G) on conjugacy classes of
subgroups. This is enough: a component containing H ~ K is stabilised by N(H) and N(K), hence by G. It finds two
components for SmallGroup(32,49), as the paper says. `red.g` runs it on all non-nilpotent groups of order at most
240 (1944 groups; order 192 was skipped) and found one component every time. "Bad" edges (both ends bad) do exist, first in
D24, so Steps 3 and 4 are needed. The proof does not depend on this computation.

## Lean

`solution.lean` formalizes the statement and this whole proof. The project's checker accepted it (id
`own_arXiv_2511_04411_Section_7_open_issue_5bb14cc7`; axioms propext, Classical.choice, Quot.sound only).
The formal statement also covers non-emptiness of D*(G).

## Prior art

Searched on 25 December 2026: the project's lookup script, and web searches on title, authors and content. The
later paper by the same authors, *On Connectivity of Comaximal Subgroup Graph* (arXiv:2606.22904), was read
in full; it proves connectivity for a different graph (HK = G). Nothing found settles the statement
above. Zenodo, the Palomar registry and Semantic Scholar could not be reached, and one GitHub query was
rate limited.

## References

1. A. Das, A. Mandal, L. Sarkar, The Difference Subgroup Graph of a Finite Group, arXiv:2511.04411.
2. A. Das, A. Mandal, L. Sarkar, On Connectivity of Comaximal Subgroup Graph, arXiv:2606.22904.
3. Burnside's normal p-complement theorem; in Mathlib `MonoidHom.ker_transferSylow_isComplement'`.
