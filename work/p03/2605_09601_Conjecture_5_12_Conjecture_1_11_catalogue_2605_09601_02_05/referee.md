# Referee report: Conjecture 5.12 (= 1.11) of arXiv:2605.09601v2

**Verdict: not refuted.** I re-derived every step of `writeup.md` and found no false step and no gap beyond the quoted theorems. This is a check by an AI referee, not a formal verification.

**Statement.** Compared with the text of the paper (v2): Conjectures 1.11 and 5.12, Definition 3.2 (flip) and "mutation = flip between lattices" agree with the write-up. Section 2 does say that only finite posets are considered. For infinite Tors only the bijection and the cover statement are proved, as the write-up says. No nondegeneracy is assumed in the paper or in the proof.

**Steps re-derived**
- (S4) From Keller-Yang Theorem 3.2 (read in arXiv v3; needs only no loops, no 2-cycles at i, no cycle of W starting at i): the triangle P_i -> P -> T_i gives directly U_1 = {X in U_0 : Hom(H^0 X, S) = 0} and S'_i -> S[1]. Agrees with KY Lemmas 5.4 and 3.11.
- (S1), (S2) Hom(S,S[n]) is k for n = 0, 3 and 0 otherwise. The pairing into Hom(S,S[3]) is perfect on simples, because the quadratic part of d t_i is the sum of [a,a*]; the five lemma extends this to D_fd. Valid in every characteristic, no 2-cycles in Q used.
- (S3) t(S) = cone(S -> S + S[3])[-1] = S[2].
- Lemma 1: long exact sequence and the vanishing for n < 0 and n >= 3 checked, including Hom(Y,R[3]) dual to Hom(R,Y) = 0 and Hom(tY,R) = Hom(Y,R[-2]) = 0.
- Lemma 2: both directions checked, including simplicity of S[1] in the heart of V_1 and the shifts of the two aisles.
- Lemma 3: checked; the filtration argument is correct.
- Bijections A -> B' and B -> A', crossing covers (a)-(c), direction of the reversal against Definition 3.2, and passage from right to left modules (duality exchanges the two sides and again gives the atom at S_i): checked.

**Quoted, not re-proved here:** Keller-Yang Theorem 3.2, DWZ Prop. 4.5 and Cor. 6.6 (statements located in the sources); that the twist along a spherical object is an autoequivalence (Seidel-Thomas) and tilting of t-structures (HRS), both standard and not opened.

**Computations**
- `verify_tors.py` rerun: same output as `tors.log`.
- Own code, different method (`referee/exchange.py`): oriented exchange graphs from c-vectors, for all quivers in the mutation classes of A3, A4, D4, A5, D5 and all vertices (285 cases). In each, passing from (Q,W) to mu_k(Q,W) reverses exactly the covers with c-vector +-e_k, and these are exactly the covers between the two sides. For A3, A4, D4, A5 both posets were also checked to be lattices. This uses the known identification of the oriented exchange graph with the Hasse quiver of Tors in the nondegenerate finite case; it does not test degenerate potentials (`verify_tors.py` does, for n=3, m>=2).

**Prior art**
- No proof or disproof of the conjecture found by the web searches.
- arXiv:2606.21239 (Goguet, June 2026; introduction read, rest searched by keyword) relates Tors of algebras linked by a 1-APR tilt by a Ladkani flip-flop. This is a different operation, for a simple projective module; it does not settle the conjecture.
- The "rotation lemma" for maximal green sequences (arXiv:1904.09247, Section 4.5) rests on the same mechanism. For nondegenerate W the result is close to known facts on c-vectors under change of initial seed, so novelty should be claimed cautiously there. I found no text stating it for lattices of torsion classes. The write-up should mention this.
- Not searched: GitHub issues and pull requests by phrase (API rate limit), Zenodo, Palomar registry, Semantic Scholar (blocked). `cloud/prior.py` found nothing naming the paper.

**Remarks (not flaws).** The write-up could derive (S4) in one line as above, and should cite the rotation lemma.
