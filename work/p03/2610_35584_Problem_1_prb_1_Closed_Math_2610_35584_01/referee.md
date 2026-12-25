# Referee report: arXiv:2610.35584, Problem 1

**Verdict: no flaw found (not refuted).** An AI referee re-derived the proof by hand. It is not a human review and not a Lean proof (`draft.lean` still ends in `sorry`).

## Statement
Read in the text of arXiv:2610.35584v1. Problem 1 asks for the optimal range of d, s >= 1, p in [1,infinity] for boundedness W^{s,p}(R^d;C) -> W^{s-1,p}(R^d;C^d). The claim answers exactly this. G = conj(P) grad psi with an arbitrary polar factor is the paper's realization (Section 1.2). The paper settles p = 2 and says its method is not naturally applicable to p != 2. Reading W^{s,p} as Sobolev-Slobodeckij for p != 2 is an interpretation; the paper uses that seminorm for p = 2. The write-up says so.

## Steps re-derived
- **Necessity.** Shell estimate for tp >= 1, t < 1 (the shell stays in Q); t >= 1 via W^{t,p} in W^{1,p}, including p = 1, s = 2; p = infinity by lack of a continuous representative. Correct.
- **(1).** mu_I O_I^p = l^{-d-tp} times the double integral, and the scales form a geometric series. Correct.
- **Claim 1.** Cases O_I >= |f_I|, A_I <= 4 C_2 l|f_I|, and the rest. The bound |P-e| <= 2|psi-psi_I|/|psi_I| also holds on {psi = 0}. Correct.
- **Grid averaging (2).** Separation probability <= d|x-y|/2^k <= 1/2. Correct.
- **Lemma.** The choice of eps gives all three smallness bounds; the constants 9/7, 8/9 and both parts of (4) check. Case U >= 2 sqrt(d) gives 2^{-n(1-t)p}. Case U < 2 sqrt(d) gives (n+1)2^{-n(1-tp)}, using p >= 1 and the slab bound with g = 2 sqrt(2d), which is valid for complex slopes. C_0 does not depend on n, which is essential. Correct.
- **Absorption.** X_N is finite, every J used has side >= 2^{n-N} so the sum over J is at most X_N/2 + C[f]^p, and the top n scales cost C 2^{-Ktp}||f||_p^p. n is fixed before eps, so there is no circularity. Correct.
- **Limits** N, K -> infinity and the case s = 1. Correct.

## Own computation (`referee/check_ref.py`)
- Lemma ratio (left side over right side without C_0), d = 1, 2, 3, five or six pairs (p,t), affine functions with complex slope plus a perturbation of the admitted size: largest value 1.48, no sign of unbounded growth in n.
- d = 1 ratio [G]^p/[f]^p on random trigonometric sums, grids 512 to 4096: 1.3 to 6.5. It rises slowly with refinement, most where tp is near 1 (for example 3.14 to 3.92 at p = 2, t = 0.45, a case covered by the paper's own theorem). This is neither evidence against the bound nor proof of it.

## Prior art
- Tracker lookup and the local copy of recent arXiv papers: nothing. Six web searches: only the source paper and known results on |u| (Oswald; Bourdaud-Meyer; Bourdaud-Sickel; Moussai), seen as extracts or through the source. These concern composition operators, not Im(conj(P) grad psi) for complex psi.
- **Not searched:** Zenodo, Palomar and the citation index were blocked. GitHub issue search was rate-limited in all three attempts, apart from one phrase that returned nothing. Novelty is therefore not established.

## Minor remarks
- For non-integer s and p != 2, a reader who takes W^{s,p} to mean the Bessel potential space gets a different question, which is not treated.
- Continuity (Problem 2) is not treated.
