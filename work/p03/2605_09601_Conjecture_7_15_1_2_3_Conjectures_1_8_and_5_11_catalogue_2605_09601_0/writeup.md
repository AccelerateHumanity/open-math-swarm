# Conjecture 7.15 of "Flip of lattices" (Ordovician lattices)

**Source.** K. Nagano, *Flip of lattices*, arXiv:2605.09601v2, Conjecture 7.15 (1), (2), (3); part (1) is also Conjectures 1.8 and 5.11.

**Verdict.** Claimed proof of all three parts. Crystallographic types (A, B, D, E, F, G and products) have a uniform proof
from published theorems on c- and g-vectors; I_2(m) is done by hand; H_3 and H_4 are done by a finite exact computation (`verify_h.py`).
Not refereed. Not proved in Lean: the full statement and a conditional reduction are (see section 10).

## 1. Statement and conventions

All posets are finite. For a flip pair `(A,B)` of `L` (no `x∈A, y∈B` with `x≥y`) the flip has the covers of `L` inside `A` and inside `B`,
and the covers between `A` and `B` reversed. For an atom `a`, `μ_a` is the flip with `B={x≥a}`. A finite-type Ordovician order is a poset with a least
element obtained from a finite-type Cambrian lattice by finitely many flips.

1. Every finite-type Ordovician order is a lattice; every finite-type Cambrian lattice is mutable.
2. For atoms `a≠b` of an Ordovician lattice, `[0,a∨b]` is a (2,m)-polygon; the lattice is polygonal.
3. Dynkin type: if `L` corresponds, by Construction 7.7, to `B(Q)`, `Q` a weighted quiver with (⋆), then `μ_i(L)` corresponds to `B(μ_i(Q))`.
   (Construction 7.7: an arrow `a→b` labelled `k≥3` when the chain of `[0,a∨b]` through `a` has length `k`, the one through `b` length 2.)

Facts used from the paper: Lemma 3.4 (the flip is a poset, its covers are exactly the kept and the reversed covers, the orders on `A` and on `B` are unchanged) and
Lemmas 4.13, 4.14 (a flip between posets with least elements is a flip at an atom, whose result has least element `a`; the trivial flip aside).
By Theorem 4.10 the Ordovician orders are therefore exactly the orders reached from `Camb` by flips at atoms.

## 2. Input from cluster theory

`B` is a skew-symmetrizable integer matrix of finite cluster type, `DB` skew-symmetric, `D=diag(d_i)>0`. `S` is the (finite) set of seeds up to
relabelling, a connected n-regular graph under mutation; in finite type it does not depend on coefficients. Fix `t0∈S` with matrix `B`; `C_t, G_t` are the matrices of
c- and g-vectors with initial seed `t0`. `e_1..e_n` is the standard basis.

* **(F1)** Every c-vector is nonzero with all entries ≥0 or all ≤0; every row of `G_t` has all entries ≥0 or all ≤0. [GHKK, Cor. 5.5, Thm 5.11]
* **(F2)** `G_t^T D C_t = D`. [NZ, (1.11): `G_t^T=(C_t^{-B^T})^{-1}`, and `-B^T=DBD^{-1}` gives `C^{-B^T}=D C D^{-1}`.]
* **(F3)** The cones `σ(t)` spanned by the columns of `G_t` are the maximal cones of a complete simplicial fan, for any initial seed, acyclic or not;
  different seeds have different cones; two cones share a facet iff the seeds are adjacent. [HPS, Thm 18]
* **(F4)** If `t1=μ_k(t0)`, the matrices `C'_t` with respect to `t1` satisfy `C'_t=(J_k+N)C_t`, where `J_k` is the identity with (k,k) entry −1, and `N` is zero outside row `k`
  and has (k,k) entry 0. [NZ, Prop. 1.4]
* **(F5)** If `C'` is the C-matrix after mutating at `l`, and `ε` is the sign of `c_l`: `c'_l=-c_l`, `c'_j=c_j+[ε b_{lj}]_+ c_l`. [NZ, (1.15)]
* **(F6)** Let `B` be an orientation of a Dynkin diagram (possibly reducible). The Hasse diagram of `Camb(c)` is the exchange graph with initial seed `t0` = least element,
  an edge `t–t'` being directed upwards from `t` to `t'` iff the c-vector at `t` is positive. [RS, Lemma 5.11, Thm 5.12, Cor. 5.18, with Thm 3.26(1)]
  Letting `B` run over all orientations gives all Coxeter elements, so sign and transposition conventions play no role below.

By (F2), `σ(t)={x : <x,n>≥0 for the n columns n of DC_t}`; each column `n` is the inner normal of the facet towards the corresponding neighbour, it has the sign of the
c-vector, and is a multiple of `e_k` iff the c-vector is. Call these the *normals* of `t`. At the neighbour across the facet the normal is a negative multiple.
`σ(t0)` is the positive orthant.

**Orientation.** `O(t0)`: orient each edge from the seed where its normal is positive to the seed where it is negative.

## 3. Change of initial seed is a flip at an atom

For the index `k` let `A_k`, `B_k` be the sets of `t` with `σ(t)⊂{x_k≥0}`, resp. `σ(t)⊂{x_k≤0}`. By (F1) (rows of G) and full-dimensionality, `S=A_k⊔B_k`.

**Lemma 1.** An edge joins `A_k` and `B_k` iff its normal is a multiple of `e_k`; it is then directed from `A_k` to `B_k`.
*Proof.* If `t∈A_k, t'∈B_k` are adjacent, the common facet lies in `{x_k=0}`, so spans it. Conversely a wall in `{x_k=0}` has its two cones on different sides.
The inner normal on the side `x_k≥0` is a positive multiple of `e_k`. ∎

**Lemma 2.** `t0` is the only seed whose normals are all ≥0; there is exactly one seed `T` whose normals are all ≤0, namely that with `σ(T)` the negative orthant.
*Proof.* If all normals of `t` are ≥0, the positive orthant is contained in `σ(t)`; interiors of different cones are disjoint, so `t=t0`. In the same way at most one seed has all
normals ≤0. The negative orthant's interior meets the interior of some `σ(t)` in a point `x`; a normal `n≥0` of `t` would give `<x,n> <0`, so all normals of `t` are ≤0,
and then `σ(t)` contains, hence (being bounded by n hyperplanes through 0 with `x_k`-signs constant) equals, the negative orthant: by one-sidedness `σ(t)⊂{x_k≤0}` for all `k`. ∎

**Proposition 3.** For every seed `t0` of a finite crystallographic type, `O(t0)` is the Hasse diagram of a poset `P(t0)` with least element `t0`, greatest element `T`,
and atoms `a_k=μ_k(t0)`. Moreover `B_k={x≥a_k}`, and the flip of `P(t0)` at `a_k` is `P(μ_k(t0))`.
*Proof.* First suppose `O(t0)` is the Hasse diagram of a poset. A minimal element has only positive normals, so by Lemma 2 `t0` is the unique minimal element, hence least; dually `T` is
greatest. The normals at `t0` are positive multiples of the `e_k`, so the atoms are its n neighbours. By Lemma 1 no directed path leaves `B_k`, so `(A_k,B_k)` is a flip pair, and by
Lemma 3.4 of the paper the flip `L'` is a poset whose Hasse diagram is `O(t0)` with exactly the edges with normal ∝ `e_k` reversed. By (F4) passing to the initial seed `t1=a_k` changes only
the k-th entry of each c-vector. If a c-vector has a nonzero entry elsewhere, its sign, by (F1), does not change; if it is a multiple of `e_k`, it is
multiplied by −1. So the Hasse diagram of `L'` is `O(t1)`. Hence `O(t1)` is the Hasse diagram of a poset, and `a_k` is its least element by the first
part. In `L'` all edges between `A_k` and `B_k` go from `B_k` to `A_k`, so for `x∈B_k` a directed path from `a_k∈B_k` to `x` in `L'` stays in `B_k`, and is a directed path in `P(t0)`: `x≥a_k`.
Conversely `x≥a_k` implies `x∈B_k`, because no path leaves `B_k`. So `L'` is the flip at the atom `a_k`.
The hypothesis holds for the acyclic Dynkin seeds by (F6), and it passes from `t0` to all its neighbours; the exchange graph is connected. ∎

**Corollary 4.** The Ordovician orders of a crystallographic type are, up to isomorphism, exactly the posets `P(t)`, `t∈S`.

## 4. The join of two atoms

Fix `t0`, `i≠j`; order `P(t0)`. Put `F=cone(e_l : l≠i,j)`, `f=Σ_{l≠i,j}e_l`, `p_M=Mf-e_i-e_j`, and `R={t : F is a face of σ(t)}`.

**Lemma 5.** There is exactly one seed `w` such that every normal of `w` that is ≤0 is supported on `{i,j}` and `σ(w)⊂{x_i≤0, x_j≤0}`. It is the join `a_i∨a_j`, it lies in `R`, and `p_M∈int σ(w)` for large `M`.
*Proof.* Let `u` be such a seed. A positive normal `n` of `u` supported on `{i,j}` would be both ≥0 and ≤0 on `σ(u)`, impossible as `σ(u)` is full-dimensional. So every positive normal has a positive entry
outside `{i,j}`, and `<p_M,n> >0` for large `M`. A negative normal `n` is supported on `{i,j}`, and `<p_M,n>=-n_i-n_j>0`. So `p_M∈int σ(u)` for all large `M`, and `u` is unique.
Now let `u` be a minimal element of `B_i∩B_j={x : x≥a_i, x≥a_j}`; this set contains `T`. A descending edge at `u` leaves `B_i` or `B_j`, so its normal at `u` is a negative
multiple of `e_i` or `e_j` (Lemma 1), and `σ(u)⊂{x_i,x_j≤0}`. So `u` is as in the lemma; the minimal element is unique, hence is the least element `w` of `B_i∩B_j`, that is, `w=a_i∨a_j`.
Finally `p_M/M→f`, so `f∈σ(w)`; `σ(w)∩σ(t0)` is a face of `σ(t0)` containing the relative interior point `f` of `F`, so contains `F`; hence `F`, a face of that common face, is a face of `σ(w)`. ∎

**Lemma 6.** `[t0,w]=R`, and it is a polygon with atoms `a_i,a_j`.
*Proof.* Let `v∈R`. The facets of `σ(v)` not containing `F` are opposite to a ray `e_l`, `l≠i,j`; the inner normal `n` satisfies `<e_l,n> >0`, so `n` is positive and the edge ascends from `v`.
So descending edges at elements of `R` stay in `R`. Since `w∈R`, everything below `w` lies in `R`. Conversely let `v∈R`. Then `v≥t0`. Ascend from `v` along edges whose facets
contain `F` (these stay in `R`) as long as possible, reaching `v*`. The two normals of `v*` whose facets contain `F` vanish on `F`, so are supported on `{i,j}`, and both are ≤0; the others are positive with positive `l`-entry
for some `l≠i,j`. So `p_M∈int σ(v*)` for large `M`, `v*=w`, and `v≤w`. Thus `R=[t0,w]`. As the fan is complete and simplicial, the star of the codimension-2 cone `F` is a cycle:
the graph on `R` whose edges are the common facets containing `F` is a cycle. Two adjacent elements of `R` have a common facet containing `F`, so this is the Hasse diagram of the interval. Its only
minimal element is `t0` and its only maximal element is `w`, so it consists of two covering chains from `t0` to `w` meeting only at the ends.
They have length ≥2: `a_i∈A_j` (cross the facet of the positive orthant in `{x_i=0}`; the cone still contains `e_j`), so `a_i≠w`, and likewise `a_j`. ∎

**Lemma 7.** If `b_ij≤0` (entries of the matrix `B` of `t0`), the chain of `[t0,w]` through `a_i` has length 2. The other chain has length `m=2,3,4,6` for `b_ij b_ji=0,-1,-2,-3`.
*Proof.* By (F5) with `c_i=e_i`, `c_j=e_j`, mutation at `i` gives `c_i=-e_i`, `c_j=e_j+[b_ij]_+e_i=e_j` and `b'_ji=-b_ji≤0`, as `b_ji≥0`. Mutation at `j` then gives `c_j=-e_j`, `c_i=-e_i+[b'_ji]_+e_j=-e_i`.
Both directions are now descending, and we stayed in `R`, so we reached `w`, after 2 steps. `R` consists of the seeds obtained by mutating in directions `i,j` only. It is the exchange graph of the rank-2
algebra with matrix the `{i,j}` part of `B`, so has 4,5,6,8 elements when `|b_ij b_ji|=0,1,2,3`; larger values do not occur in finite type [FZ2]. So `m=|R|-2`. ∎

One of `b_ij, b_ji` is ≤0, so `[t0,a_i∨a_j]` is always a (2,m)-polygon: the first claim of (2). Lemma 7 in the other form: **Construction 7.7 applied to `P(t0)` gives an arrow from `a_i` to `a_j` iff `b_ij>0`, with label
3, 4, 6 according to `|b_ij b_ji|=1,2,3`.** (*)

## 5. Lattice and polygonality: crystallographic types

**Lemma 8.** Let `z∈P(t0)`, `U={u : u≥z in P(t0)}`. All elements of `U` are ≥z in `P(z)`, and `P(t0)`, `P(z)` induce the same order on `U`.
*Proof.* Take a covering chain `t0⋖t1⋖…⋖z`. Flipping at the atom `t1` gives `P(t1)` (Prop. 3), and does not change the order on `{x≥t1}`, which contains `U` and the rest of the chain. So `t1⋖t2⋖…⋖z` in `P(t1)`,
and the elements of `U` are still ≥z. Repeat. ∎

**Lemma 9.** Let `x≠y` cover `z` in `P(t0)`. Then `x∨y` exists in `P(t0)` and `[z,x∨y]` is a (2,m)-polygon, equal to the set `R` of seeds whose cone contains the codimension-2 cone `σ(z)∩σ(x)∩σ(y)`.
*Proof.* In `P(z)` the elements `x,y` are atoms (neighbours of the least element). Let `w` be their join in `P(z)` and `R=[z,w]_{P(z)}` (Lemmas 5, 6); as a set of seeds, `R` is the star just described (the cluster variables common to `z,x,y`).
First, `R⊂U` and `w` is above all of `R` in `P(t0)`: with respect to `t0`, orient the cycle `R` by `O(t0)`. The normals of its edges are the vectors vanishing on the codimension-2 cone; an edge ascends when `<v,n> >0`,
for one fixed strictly positive vector `v`, as every normal is ≥0 or ≤0 and nonzero. In the 2-dimensional quotient by the span of the codimension-2 cone the cones of `R` form a complete fan, and the image of `v` lies on no wall;
so the cycle has a single source, the cone containing the image of `v`, and a single sink, the cone containing the image of `-v`. The element `z` is a source, since `x,y` cover it. Let `w'` be the sink; all of `R` lies on the two ascending paths from `z` to `w'`, so `R⊂U`,
and these paths ascend also in `P(z)` by Lemma 8. So `w'` is the largest element of `R` in `P(z)`, `w'=w`.
Now let `u≥x,y` in `P(t0)`. Then `u∈U`, `u≥x,y` in `P(z)`, so `u≥w` in `P(z)`, and by Lemma 8 (`u,w∈U`) in `P(t0)`. Since `w≥x,y` in `P(t0)`, `w=x∨y`. The interval: if `z≤u≤w` in `P(t0)`, the same holds in `P(z)`, so `u∈R`; conversely `R⊂[z,w]_{P(t0)}`.
The orders agree on `R`, so Lemmas 6, 7 (for the seed `z`) finish the proof. ∎

**Theorem 10.** For every seed `t0` of finite crystallographic type, `P(t0)` is a lattice, all `[x,y∨z]` (`y≠z` covering `x`) and all `[x∧y,z]` (`x≠y` covered by `z`) are (2,m)-polygons.
*Proof.* `P(t0)` is finite with least and greatest elements, and two elements covering a common element have a join (Lemma 9). By the lemma of Björner–Edelman–Ziegler [BEZ, Lemma 2.1] it is a lattice.
(Proof: we show by induction on the length of a longest chain from `z` to the top that any `x,y≥z` have a join. If `x=z` or `y=z` this is clear. Else take covers `x_1≤x`, `y_1≤y` of `z`. If `x_1=y_1`, use induction at `x_1`. Otherwise `w=x_1∨y_1` exists; by induction at `x_1`
`p=x∨w` exists, and by induction at `y_1` `q=p∨y` exists. An upper bound of `x,y` is ≥w, so ≥p, so ≥q; thus `q=x∨y`. Take `z=t0`. A finite poset with least element and all joins has all meets.) The claim on `[x,y∨z]` is Lemma 9. For
`x≠y` covered by `z`, let `R` be the star of the codimension-2 cone `σ(x)∩σ(y)∩σ(z)`. As in the proof of Lemma 9, `R` has a single source `s` and a single sink with respect to `O(t0)`, and `z` is the sink. The two neighbours of `s` in `R` cover `s`, so by
Lemma 9 `R=[s,z]` is a polygon, with `x,y` its two elements covered by `z`. Now `s≤x∧y≤x<z`, so `x∧y∈R`, below both `x` and `y`, which lie on different chains; so `x∧y=s`. ∎

**Mutability.** Let `L=P(t0)`. We show `L` is locally mutable. *`A_k` has a greatest element `T_k`, a coatom:* let `u` be a maximal element of `A_k`. Its ascending edges go to `B_k`, so its positive normals are multiples of `e_k`. A normal
that is negative has a nonzero entry outside `k` (else `σ(u)⊂{x_k≤0}`). So `e_k-MΣ_{l≠k}e_l∈int σ(u)` for large `M`: `u` is unique, `=:T_k`. For the coatom obtained from `T` by crossing the facet in `{x_k=0}`: it lies in `A_k`, hence is `≤T_k<T`, so equals `T_k`.
Hence `A_k=[0,T_k]` (it is closed downwards), `B_k=[a_k,1]`, and `(a_k,T_k)` is an AC-correspondence; all n atoms and all n coatoms occur, and each atom or coatom determines its partner. The flip is `P(a_k)`, a lattice. So `P(t0)` is locally mutable.
Every mutation (a flip between lattices) is trivial or a flip at an atom (Lemma 4.14), so everything obtained from `P(t0)` by mutations is some `P(t)`. Hence every `P(t0)`, in particular every Cambrian lattice, is mutable.

This proves (1), (2) for crystallographic types (products included, since a reducible Dynkin type is allowed in all of the above).

## 6. Part (3)

*Weighted quivers and matrices.* To `Q` with weights `d` and `n_xy` arrows `x→y` attach, with `g_xy=gcd(d_x,d_y)`, the matrix with `b_xy=n_xy d_y/g_xy`, `b_yx=-n_xy d_x/g_xy`. Then `d_x b_xy=-d_y b_yx`, and conversely every
integer `B` with `DB` skew-symmetric arises from exactly one `Q` with weights `d` (`d_x/g_xy` and `d_y/g_xy` are coprime). For `j→i→k`, `b_ji b_ik=n_ji n_ik d_i d_k/(g_ji g_ik)`, which corresponds to `n_ji n_ik g_jk d_i/(g_ji g_ik)` arrows `j→k`: this is step (1) of
Definition 7.12, steps (2), (3) are the sign change and the cancellation. So Definition 7.12 is matrix mutation.

Let `L` be a Dynkin-type Ordovician lattice; `L=P(t)` with matrix `B_t`, and let `Q_t` be the weighted quiver of `B_t` with the weights `d` of the Dynkin type (they do not change under mutation). Since `|b_ij b_ji|=n_ij² d_i d_j/g_ij²≤3`, we have `n_ij≤1`, and `d_i d_j/g_ij²=1,2,3` means that the ratio
of `d_i,d_j` is 1, 2, 3. Mutation preserves connected components (as vertex sets), and in an irreducible Dynkin type all ratios of weights are in `{1,2,3,1/2,1/3}`; so `Q_t` satisfies (⋆). By (*), Construction 7.7 applied to `L` gives `B(Q_t)`.

Let now `Q` be any weighted quiver with (⋆) and `B(Q)=B(Q_t)`. `Q` and `Q_t` have the same arrows. On a connected component the ratios of weights along arrows are 1 (label 3), `r^{±1}` (label 4 or 6, `r=2` or `3`; only one of the two labels occurs in a component,
the component being mutation equivalent to an irreducible Dynkin diagram). All ratios in the component are powers of `r` and by (⋆) lie in `{1,r,1/r}`, so the weights take at most two values `e, re`, constant along arrows labelled 3 and changing along the others.
So the weights of the component are determined up to scaling and exchanging the two values, i.e. up to scaling and `d→const/d`. Scaling does not change the matrix, and `d→const/d` replaces it by `-B^T` (on the component), because
`d'_y/gcd(d'_x,d'_y)=d_x/gcd(d_x,d_y)` for `d'=const/d`. Matrix mutation commutes with `B→-B^T`, which changes neither the signs of the `b_ij` nor `|b_ij b_ji|`. So `B(μ_i(Q))=B(μ_i(Q_t))`, and `μ_i(Q)` satisfies (⋆).

Finally `μ_{a_i}(L)=P(μ_i(t))` (Prop. 3), whose matrix is `μ_i(B_t)`, so Construction 7.7 gives `B(μ_i(Q_t))=B(μ_i(Q))` for it. ∎ (3)

## 7. Non-crystallographic types

*Products.* For `L=L_1×L_2` with least elements, the atoms are `(a,0),(0,b)`; `{(x,y)≥(a,0)}={x≥a}×L_2`, so `μ_{(a,0)}(L)=μ_a(L_1)×L_2`. The Cambrian lattice of a reducible group is the product of those of its factors. So the Ordovician orders are the products of
Ordovician orders of the factors. Products of lattices are lattices; two covers of an element in the same factor span the polygon of that factor, in different factors a (2,2)-polygon (dually for cocovers); AC-correspondences of the factors give those of the product.
So (1), (2) reduce to irreducible types.

*I_2(m).* `Camb` is a polygon with chains of lengths 2 and m (Construction 7.7). The flip of an `(p,q)`-polygon at an atom `a` of the p-chain, `p,q≥2`: the edge `0–a` and the last edge `a'–1` of the q-chain are reversed; the result has least element `a`, greatest element `a'` and chains
of lengths `(p-1)+1` and `1+(q-1)`. So all Ordovician orders are (2,m)-polygons, and (1), (2) are clear.

*H_3, H_4.* `verify_h.py` builds, for each of the 4 resp. 8 orientations, the c-sortable elements with the weak order, in exact arithmetic over Z[φ] (32 resp. 280 elements; the program lists elements having a reduced word with decreasing blocks, a set containing the c-sortable elements,
and the count equals the known number of c-sortable elements, so the sets agree). Then it computes the flip-equivalent order for every base point by flips at atoms (all of them, by Theorem 4.16) and asserts: lattice; joins of covers and meets of cocovers span polygons with a chain of length 2;
AC-correspondences match the atoms with the coatoms. All assertions pass (`h.log`). As the flips at atoms are again in the list, all these orders are locally mutable, hence mutable. ∎ (1), (2)

## 8. Independent numerical test of the crystallographic proof

`verify_seeds.py` starts from matrix mutation only and checks for every initial seed of A2, B2, C2, G2, A3, B3, C3, A4, B4, C4, D4, F4: (F1), (F2); change of seed = flip at the atom (Prop. 3); Theorem 10, with (2,m) at every element;
statement (*); and part (3) for every flip, with Definition 7.12 implemented as printed. All pass (`seeds.log`, `seeds2.log`). `verify_h.py` also accepts crystallographic types.
Run: `python3 verify_seeds.py A3 B3 G2 …`, `python3 verify_h.py H3 H4`.

## 9. What was known, and what remains uncertain

* The paper: A1, A2, A3, B2, B3 mutable; Cambrian lattices locally mutable; (3) for the first mutation.
* For simply-laced types and any initial seed, that `P(t)` is a (semidistributive) lattice is Garver–McConville, Cor. 4.7 (via torsion classes); HPS §7.1 recall this. The argument above is different, covers all crystallographic types, and connects it with flips.
* The proof relies on the cited theorems (F1)–(F6), which I did not reprove, and for H_3, H_4 on a computer check.
* [GHKK], [NZ], [HPS], [RS] were consulted in their arXiv versions at the cited places; [BEZ] (its lemma is proved above) and [FZ2] are quoted without access to the texts.
* Prior art: GitHub, a list of public trackers and web searches show no earlier resolution. Zenodo, the Palomar registry and Semantic Scholar could not be reached.
* Lean: no Lean proof of the conjecture; what is and is not checked is in section 10.

## 10. What is checked in Lean

`partial_reduction.lean` compiles without `sorry` (axioms: propext, Classical.choice, Quot.sound). It contains the full statement (`Statement`, unproved, same text as in `draft.lean`) and
the theorem `parts_one_two_of_atomData`. For a finite Coxeter system and an orientation, call *atom data* of an order `L` the following: `L` has a greatest element; `a∨b` exists and `[0,a∨b]` is a
(2,m)-polygon for distinct atoms; the dual for coatoms; every atom and every coatom lies in an AC-correspondence. The theorem says: **if every Ordovician order has the atom data, then parts (1) and (2) hold**.
The proof is purely order-theoretic and covers all types uniformly:

* Lemma 3.4 (1)-(3) and Lemma 4.13 of the paper (`flipOrder`, `IsFlipBy.le_iff`, `least_flip_atom`);
* Lemma 8 in a sharper form (`transfer`): for every `z` there is an order in the class with least element `z` in which, for `u≥z`, the set of elements `≤u` is the old interval `[z,u]`, with the old order;
* the order part of Lemma 9 (`join_of_covers`), the Björner–Edelman–Ziegler lemma (`bez`), and the dual polygons by passing to opposite orders and flipping at coatoms, through the AC-correspondences (`reduction`);
* mutability (`mutable_of_atomData`).

Not checked in Lean: the atom data themselves (sections 2, 3, 4, the AC-correspondences of section 5, and the finite check for H_3, H_4), and all of part (3). For these Mathlib lacks the weak order, sortable elements, c- and g-vectors,
sign-coherence, completeness of g-vector fans, and the identification (F6) of exchange graphs with Cambrian lattices.

## References

* [BEZ] A. Björner, P. Edelman, G. Ziegler, *Hyperplane arrangements with a lattice of regions*, Discrete Comput. Geom. 5 (1990), Lemma 2.1.
* [FZ2] S. Fomin, A. Zelevinsky, *Cluster algebras II: finite type classification*, Invent. Math. 154 (2003).
* [GHKK] M. Gross, P. Hacking, S. Keel, M. Kontsevich, *Canonical bases for cluster algebras*, arXiv:1411.1394.
* [GM] A. Garver, T. McConville, *Lattice properties of oriented exchange graphs and torsion classes*, arXiv:1507.04268.
* [HPS] C. Hohlweg, V. Pilaud, S. Stella, *Polytopal realizations of finite type g-vector fans*, arXiv:1703.09551.
* [NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
* [RS] N. Reading, D. Speyer, *Combinatorial frameworks for cluster algebras*, arXiv:1111.2652.
