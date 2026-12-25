# Open question VII.4 (first part), arXiv:2408.00262

**Statement.** Does the diamond-free fragment of CK+N+I coincide with that of CK+N+I+C (= IK)?

**Verdict: already solved. The answer is NO.**
Anupam Das, Jim de Groot, Ian Shillito, "Diamond-free parts of intuitionistic modal logics",
The Proof Theory Blog, 3 October 2025,
https://prooftheory.blog/2025/10/03/diamond-free-parts-of-intuitionistic-modal-logics/

The page could not be opened here; it was seen only through search extracts, which paraphrase it. They say that
IK^N = CK+{3,5} has diamond-free part strictly between those of CK and IK, that a formula built with
the encoding ¬□¬ separates them, and "We have now classified the ◇-free parts of all intuitionistic modal logics
between CK and IK by axioms among 3,4,5". CK+{4,5} is said there to be conservative by reading ◇A as ⊤, so 4, 5 are
C, I and 3 is N; hence CK+{3,5} is CK+N+I. One extract calls a formula in the post only a "candidate" separation;
this seems to describe an intermediate step, but the page should be opened to confirm it.
The survey arXiv:2608.29708 (Problem 6.29) still lists the question as open.

## Independent check (found here before the post was located; no novelty claimed)

Let B = □(p ∨ ¬p), E = ¬□¬p ∨ ¬□¬¬p, F = ((B → E) → B) → B. F is diamond-free.

**IK proves F.** Assume H = (B → E) → B. Assume also ◇⊤. If B, then ◇(p ∨ ¬p) by K_dia, so ◇p ∨ ◇¬p by C.
By K_dia and N, ◇A → ¬□¬A, so E. Thus B → E, and H gives B. So H proves ◇⊤ → □(p ∨ ¬p), and I gives
□(⊤ → (p ∨ ¬p)), which is B.

**CK+N+I does not prove F.** Worlds u, v, v1, v2, y, a, b (plus an isolated exploding world, if wanted).
Order (reflexive closure of): u < v, v1, v2; v < v1, v2; y < a, b.
R: u→y, v→a, v→b, v1→b, v2→a. The variable p is true only at a.
- N: no world other than the exploding one sees the exploding world.
- I: for x R y' ≤ z we need x' ≥ x with x' R z such that every s ≥ x' sees some t ≥ z. Take x' = u for z = y,
  x' = v2 for z = a, x' = v1 for z = b.
- u does not force B, since y does not force p ∨ ¬p. v, v1, v2 force B, since they and their successors see only a, b.
- v does not force E: v1 forces □¬p and v2 forces □¬¬p. So neither u nor v forces B → E.
- Hence u forces (B → E) → B but not B, and F fails at u.

`verify.py` checks the frame, all axiom instances over all pairs of upsets, and the failure of F.
`draft.lean` proves both halves (Hilbert calculus of Definition III.1); it compiles without sorry with `--probe`.
It was not submitted, because the result is not new.

**Remark.** The fragment of CK+N+I is axiomatised by CK_box plus (¬□¬A → □D) → □(A → D): reading ◇A as ¬□¬A
validates K_dia, N and I, and conversely ◇A → ¬□¬A holds in CK+N. (Finite axiomatisability of this
fragment is credited to Das and Marin, Prop. 17, in arXiv:2608.29708.) The fragment of IK is not treated here.

## Not searched
The blog page itself and the Das-Marin paper (extracts only); Zenodo, Palomar, Semantic Scholar (blocked); GitHub search (rate limited).
