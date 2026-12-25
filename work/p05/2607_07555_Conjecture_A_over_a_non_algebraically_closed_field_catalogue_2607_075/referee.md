# Referee report: Conjecture A of arXiv:2607.07555 over an arbitrary field

**Verdict: not refuted.** I found no false step. The result is conditional on the cited theorems listed below, above all Enomoto's Theorem 6.8 (a preprint).

**Statement.** Compared with the paper: k is any fixed field, Λ = kQ/I with I admissible and Λ representation-finite. "Special biserial" has to mean "has a presentation satisfying Def. 3.1"; BHK Prop. 3.3(1) and Enomoto Def. 4.22 support this reading.

**Theorem 1 (T_X = k).** Re-derived.
- Iyama math/0307392, §2.5, Lemma 2.5.1 and Thm 3.3 (5)=>(3) say what is used and cover all Artin algebras. The additive function (length) has positive left defect exactly at injectives.
- B_0 = k^n uses that Λ is split. Hom_B is graded as claimed. T_X acts on the right on each homogeneous piece, so t divides the dimension vector.
- C is split triangular, so its Euler form is integral. s strictly drops along nonzero non-isomorphisms.
- Ext vanishing: s(Z) >= s(X) for each summand Z of a syzygy (induction), s(τ^-X) >= s(Z) by the AR formula, and s(X) > s(τ^-X). This is a contradiction. Then t = t²<v,v> gives t = 1.

**Theorem 2 (base change).** Re-derived: End(X^K) is local with residue field K, minimal presentations and τ base-change, and the socle class of Ext^1(W, τW) stays a nonzero element killed by the radical. The Harada-Sai/Auslander type argument shows that no new indecomposables appear.

**Theorem 3 (descent).** Re-derived.
- (i) The band w·β'^{-1} is reduced, primitive and has no zero subpath; the case β' in soc U is excluded because Q has no parallel arrows.
- (ii) In the induction the error terms lie in N_{m+1} for m >= 2, and the socle correction is right.
- (iii) βα = βzα descends to k because (K⊗V) ∩ Λ = V. There is at most one critical β for each α, so the changes α -> (1-z_α)α are simultaneous; loops are covered.

**Theorem 4.** Follows from these and Enomoto's Theorem 6.8.

**Own computation.** `referee/recheck.py` takes the example with ρ² = 0, βα = βρα in its original presentation over F_2, F_3, F_5. It has 14 indecomposables and the magnitude of the Hom matrix is 3 = n. So the presentation-dependent reading of (2) does fail there, as claimed.

**Minor remarks (not flaws).**
- The write-up should say in its headline that it depends on Enomoto's preprint.
- Search extracts say that a note of Bo Chen (Bielefeld, ringel/opus/chen3.pdf) shows End(X) = k for representation-directed split algebras and discusses representation-finite split ones by coverings. I did not open it. Theorem 1 may therefore be partly known and should be compared with it.

**Prior art.** Enomoto's paper, and the README of his Lean repository (commit 127bbee), assume k algebraically closed. No treatment of arbitrary fields was found by web search or by `prior.py`.

**Not checked.**
- Enomoto's proof and his Lean build (not re-verified).
- Igusa-Todorov, Iyama's tau-categories I, Gordon-Green, Butler-Ringel and Skowroński-Waschbüsch (not opened; their standard results are taken as quoted).
- Zenodo, Semantic Scholar and the Palomar registry (blocked). Part of the GitHub search was rate-limited.
