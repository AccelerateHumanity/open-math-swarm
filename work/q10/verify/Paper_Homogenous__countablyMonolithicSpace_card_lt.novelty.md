# Literature check: Homogeneous.countablyMonolithicSpace_card_lt (partial claim)

Verdict: REFUTED AS WRITTEN, on statements about prior work only. The mathematics (15 => 16; equivalence when
c < 2^{omega_1}; absorption towers) contradicts no theorem I found, and "not resolved" remains the right status.
Two corrections are needed, and one attribution should be added.

## 1. Missed: a preprint author who claims to have settled both problems
The ResearchGate profile of Edigles Guedes (https://www.researchgate.net/profile/Edigles-Guedes) lists two
preprints, dated June 2023 according to the search extract:
- "Cardinality Bounds for Homogeneous omega-Monolithic Compact Spaces": the abstract claims |X| <= 2^omega for every
  homogeneous omega-monolithic compact X. That is a claimed proof of exactly this target (Problem 16).
- "Homogeneous omega-Monolithic Compact Spaces": the abstract claims "three distinct proofs" that a homogeneous
  omega-monolithic compact space that is not first countable exists (a negative answer to Problem 15).

Seen only as search extracts; neither text was opened, and I found no peer-reviewed version.
These should not be accepted as a resolution. If both were ZFC theorems they would contradict each other under CH: by
Cech-Pospisil the second gives a homogeneous compactum with at least 2^{omega_1} > c points. This is section B of the
write-up. So at least one of them is wrong, or needs hypotheses the abstract does not show. The extracts alone do not
say which, so the claimed proof of the target is unverified, not disproved.
The write-up says "13, 15 and 16 are open as far as the sources reachable here show" and does not mention this.
The same author also lists "Existence of Infinite Homogeneous Compact Spaces Without Non-trivial Convergent
Sequences" (https://www.researchgate.net/publication/371168684), whose title concerns Problem 13. Title seen only.

## 2. "Open Math Agents settles only the separable case" is not what the cited file says
Read in full (not compiled): reductions/Homogeneous.countablyMonolithicSpace_card_lt.R1.H2.R1.lean, at 07f25616b.
Beyond the separable case it contains proofs, with no `sorry`, of
- `sequential_dense_bound`: T2, omega-monolithic, sequential, with a dense set of size <= c, implies |X| <= c;
- `locally_approximated`: |X| <= c if the sequential closure of some set of size <= c has nonempty interior;
and it reduces the non-separable case to two narrower subgoals H1 and H2.
Correct wording: the separable case is the only subgoal with a separate proof file; the second reduction also proves
these two conditional cases.

## 3. Attribution missing for section A of the write-up
Section A (homogeneous + omega-monolithic + compact + countable tightness => first countable) is known. Search extracts
of Arhangel'skii 2013 say that Problem 15 has the answer "yes" when the tightness of X is countable, and that every
omega-monolithic compact space of countable tightness is first countable at a G_delta-dense set of points.
The write-up only says "some of it may be folklore". The short claim does not list section A.
Read in arXiv text: de la Vega, math/0501076, Corollary 3.2: under 2^{aleph_0} < 2^{aleph_1}, a homogeneous compactum
of countable tightness is first countable; the paper proves |X| <= 2^{aleph_0} for all of them in ZFC.

## No resolution found otherwise
Several web searches showed no paper, apart from the Guedes preprints, that claims to settle Problem 15 or 16. Carlson's
survey (arXiv 2007.14326) and Spadaro-Szeptycki (arXiv 1605.05630) do not contain the string "monolith" in their text.
I found no source for the absorption-tower reformulation; that is not evidence that it is new.
The formal-conjectures clone (main) still tags the target `research open`.

## Not opened
ResearchGate, Zenodo, the Palomar registry, Arhangel'skii 2013 and 1987, and the Arhangel'skii-van Mill survey
(extracts only). GitHub issue and pull-request search was rate-limited and returned nothing usable.
