# Conjecture 4.7 of Bényi and Ćurgus: a characterisation of the golden ratio

**Source.** Á. Bényi, B. Ćurgus, *Floor, ceiling and the space between*, arXiv:2507.14244v3, Conjecture 4.7
(published in Annals of West University of Timișoara, 2025, DOI 10.2478/awutm-2025-0010; the arXiv version was read).

**Statement.** For n in N = {1,2,...} let f_α(n) = ⌊α²n⌋ − ⌊α⌊αn⌋⌋. For all positive irrational α:
Range(f_α) = {1} if and only if α = φ = (1+√5)/2.

**Verdict.** True; complete proof below, and formalised in Lean 4 (`solution.lean`, accepted by the checker,
axioms propext, Classical.choice, Quot.sound only). The "if" direction is Proposition 4.1 of the paper.

## Proof of "only if"

Let α > 0 be irrational with f_α(n) = 1 for all n ≥ 1. Write x_n = {αn}, y_n = {α²n}, with 0 ≤ x_n, y_n < 1.

**(1) Reformulation: 0 < αx_n − y_n ≤ 1 for all n.** Let a = ⌊αn⌋, b = ⌊α²n⌋. Then f_α(n) = 1 means
⌊αa⌋ = b − 1, i.e. 0 < b − αa ≤ 1, and αx_n − y_n = α²n − αa − α²n + b = b − αa.

**(2) 1 < α < 2.** If α < 1, then f_α(1) = 0 − 0 = 0. If α > 2, take n with x_n close enough to 1 that αx_n > 2
(the x_n are dense in [0,1]); then αx_n − y_n > 1, against (1). And α ≠ 1, 2.

**(3) Setting.** By density there are m ≥ 1 with δ = {αm} > 0 as small as we like; take
4δ < min(1, α−1, 2−α). Put ε = {α²m}. By (1), 0 ≤ ε < αδ < 2δ.

**(4) Claim: |i(ε−δ)| < 2δ for every integer i ≥ 0 with iδ < 1.**
Let j = ⌈1/δ⌉, so j ≥ 2 and 1 ≤ jδ < 1+δ. Then {αjm} = jδ − 1 ∈ [0,δ), and
0 ≤ jε < α·jδ < α(1+δ) < 2, because αδ < 2δ < 2−α.
* If jε < 1, let n = (j−1)m. Then x_n = (j−1)δ ∈ [1−δ,1) and y_n = (j−1)ε ≤ jε. Also y_{jm} = jε, so (1) for jm gives
  jε < α(jδ−1) < αδ. Now (1) for n gives α(1−δ) ≤ αx_n ≤ 1 + y_n < 1 + αδ, so α − 1 < 2αδ < 4δ, a contradiction.
* So 1 ≤ jε < 2, y_{jm} = jε − 1, and (1) gives 0 ≤ jε − 1 < α(jδ−1) < 2δ. With 0 ≤ jδ − 1 < δ this yields
  |j(ε−δ)| < 2δ. If iδ < 1 then i ≤ j, and the claim follows.

**(5) α² − α is an integer.** Let i = ⌈(2−α)/δ⌉, so 2−α ≤ iδ < 2−α+δ < 1. Let n = 1 + im. Then
αn = α + iδ + i⌊αm⌋, and α + iδ ∈ [2, 2+δ), so x_n = α + iδ − 2 ∈ [0,δ). By (1), 0 ≤ y_n < αδ < 2δ.
Modulo 1, y_n ≡ α² + iε. By (4), iε is within 2δ of iδ, and iδ is within δ of 2−α. So α² + 2 − α is within
2δ + 2δ + δ = 5δ of an integer. Since δ can be arbitrarily small, α² − α is an integer.

**(6) End.** For 1 < α < 2 we have 0 < α(α−1) < 2, so α² − α = 1, and α = φ as α > 0. ∎

## Proof of "if" (Proposition 4.1 of the paper with t = 1)

φ² = φ+1. With a = ⌊φn⌋ and x = φn − a ∈ (0,1): ⌊φ²n⌋ = a + n, and
φa = φ²n − φx = a + n − (φ−1)x lies in (a+n−1, a+n), so ⌊φa⌋ = a + n − 1 and f_φ(n) = 1. ∎

## Numerical check

`check.py` uses exact integer arithmetic. Over 133164 parameters (a ± √d)/b (positive, 2 ≤ d < 150 not a square, b ≤ 12,
|a| ≤ 40; the same number may occur several times) the only ones with f_α(n) = 1 for all n ≤ 3000 are
(1+√5)/2, (2+√20)/4, (3+√45)/6, (4+√80)/8, (5+√125)/10, all equal to φ. Every other one fails at some n ≤ 89.

## What remains uncertain

Nothing in the proof. On prior art: the searches made on 2026-12-25 (web, our tracker copy, GitHub repositories) found no
earlier proof, but GitHub issue search was partly rate limited, and Zenodo, Semantic Scholar and the Palomar registry
could not be opened. The authors' follow-up, *Exact ranges of certain generalized polynomials with rational parameters*
(Annals of West University of Timișoara 62 (2026)), was seen only as a listing; its title concerns rational parameters.
Conjectures 4.3 and 4.5 of the paper are not addressed here.

## Correction (December 25, 2026): not first

Artūras Dubickas had already proved this. *Difference between two floor functions*, Monatshefte für Mathematik 209 (2026), 613-635, online March 11, 2026,
https://doi.org/10.1007/s00605-026-02173-7, settles the conjectures of Bényi and Ćurgus for irrational parameters. The authors say so on page 1 of
*Exact ranges of certain generalized polynomials with rational parameters* (Ann. West Univ. Timisoara 62 (2026), 60-71). Our proof was found
independently and is checked in Lean, but it is not the first.
