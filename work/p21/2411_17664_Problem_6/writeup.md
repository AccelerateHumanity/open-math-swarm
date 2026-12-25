# Problem 6 of "On complex symmetric weighted shifts" (arXiv:2411.17664)

**Source.** C. Benhida, P. Budzynski, *On complex symmetric weighted shifts*, arXiv:2411.17664v1, Section 2.2, Problem 6; Linear Algebra Appl. 708 (2025), 217-235 (journal reference seen only in search extracts).

**Statement (verbatim up to typos).** Does there exist a complex selfadjoint T such that T^3 is complex selfadjoint while T^2 is not?

**Conventions of the paper.** H is a complex separable Hilbert space. A conjugation is an antilinear C with C^2 = I and <Cf,Cg> = <g,f>. A densely defined T is C-selfadjoint if T = C T* C, and complex selfadjoint if this holds for some conjugation C. Powers have their natural domains.

**Verdict.** Yes. The example is elementary, and it is checked in Lean (`solution.lean`, checker id `own_arXiv_2411_17664_Problem_6_9a1e2a4e`).

## The example

Let H = l^2(Z), w(i) = i for i > 0, w(0) = 1, w(i) = 1/|i| for i < 0, so that w(i) w(-i) = 1. Put

    (T f)(i) = w(i) f(-i),   D(T) = { f in l^2(Z) : (w(i) f(-i))_i in l^2(Z) }.

Up to the summand 1 at i = 0, T is the orthogonal sum over n >= 1 of the matrices [[0,n],[1/n,0]]. Let (C f)(i) = conj(f(-i)), which is a conjugation.

1. **T is densely defined.** D(T) contains all finitely supported vectors.
2. **Adjoint.** D(T*) = { g : (w(-i) g(-i))_i in l^2 } and (T* g)(i) = w(-i) g(-i). If g is in D(T*), testing against e_j and using T e_j = w(-j) e_{-j} gives (T* g)(j) = w(-j) g(-j). Conversely, if h(i) = w(-i) g(-i) is in l^2, then for f in D(T) the substitution i -> -i gives <f,h> = sum f(i) w(-i) conj(g(-i)) = sum w(i) f(-i) conj(g(i)) = <Tf,g>.
3. **T = C T* C.** By 2, Cf is in D(T*) iff (w(-i) conj f(i))_i is in l^2, iff (w(i) f(-i))_i is, iff f is in D(T). Then (C T* C f)(i) = conj((T* C f)(-i)) = conj(w(i) (Cf)(i)) = w(i) f(-i) = (T f)(i).
4. **T maps D(T) into D(T), and T T f = f there.** Indeed w(i) (Tf)(-i) = w(i) w(-i) f(i) = f(i), which is in l^2.
5. **T^3 = T.** By 4, D(T^2) = D(T^3) = D(T) and T^3 f = T f. So T^3 is complex selfadjoint.
6. **T^2 is not complex selfadjoint, for any conjugation.** By 4, T^2 is the identity restricted to D(T). This is dense, so (T^2)* = I on all of H, and K (T^2)* K = I on all of H for every conjugation K. But D(T) is not H: f(i) = 1/i (f(0) = 0) is in l^2, while w(i) f(-i) = -1 for every i > 0. Hence T^2 is different from K (T^2)* K. QED

## A constraint on every example

*This remark is proved here by hand; it is not part of the Lean file.*

**Proposition.** If T is C-selfadjoint, T^3 is densely defined and the resolvent set of T^3 is nonempty, then T^2 is C-selfadjoint. So any T answering Problem 6 has rho(T^3) and rho(T) empty.

*Proof.* Let z be in rho(T^3), and let a, b, c be the cube roots of z with multiplicity. On D(T^3), T^3 - z = (T-a)(T-b)(T-c), and the factors commute. If (T-a)x = 0, then x is in D(T^3) and (T^3 - z)x = 0, so x = 0. Since the factors commute, the range of T-a contains that of T^3 - z, which is H. T is closed, being C-selfadjoint, so a is in rho(T).

Let R = (T-a)^{-1}, which is bounded. Always (T*)^2 is contained in (T^2)*. Let y be in D((T^2)*) and z' = (T^2)* y. For every u, R^2 u is in D(T^2) and T^2 R^2 u = (I + aR)^2 u. Hence (I + conj(a) R*)^2 y = R*^2 z', that is

    y = R*^2 z' - 2 conj(a) R* y - conj(a)^2 R*^2 y.

R* is the inverse of T* - conj(a). So the right side is in D(T*), hence y is in D(T*); then R* y is in D(T*^2), hence y is in D(T*^2). So (T^2)* = (T*)^2. Also T^2 is densely defined because D(T^3) is contained in D(T^2). By Lemma 3(iii) of the paper T^2 is C-selfadjoint. The same resolvent argument for T alone gives the claim about rho(T). QED

## What is and is not settled

- Problem 6 as printed is settled.
- In the example T^2 is not closed, and that is why it fails to be complex selfadjoint. Problem 5 adds "with T^2 being closed"; Problem 6 has no such condition, and the paper's own Example 12 likewise treats a non-closed square as not complex selfadjoint. The variant of Problem 6 that also asks for T^2 closed is **not** settled here.
- No orthogonal sum of bounded operators T_n can answer that variant when each T_n is C_n-selfadjoint: the finite sums of vectors lie in D(T^2) and form a core for the direct sum of the T_n^2, so if T^2 is closed it equals that direct sum, which is complex selfadjoint by Lemma 10 of the paper.

## Prior art

Searched: the paper's text and its sequel arXiv:2503.10583 (its text searched for powers and problems; it mentions only Problem 7), the project's lookup of public trackers, and WebSearch with several phrasings. Nothing found that settles Problem 6. Not searched: GitHub issue search was mostly rate-limited; Zenodo, the Palomar registry and the Semantic Scholar citation list were unreachable. One GitHub hit, facebookresearch/atlas-lean pull request 51841, "Characterize finite weighted shifts admitting a complex symmetric basis", could not be opened; by its title it concerns finite shifts.

## Verification

`solution.lean` defines conjugations, the operator C S C with its natural domain, products and powers of partially defined operators with natural domains, and uses Mathlib's adjoint of a `LinearPMap`. It proves `Swarm.Statement`, including separability of the space. Axioms used: propext, Classical.choice, Quot.sound.

## References

- C. Benhida, P. Budzynski, *On complex symmetric weighted shifts*, arXiv:2411.17664.
- P. Budzynski, *On complex symmetric weighted shifts. II*, arXiv:2503.10583.
