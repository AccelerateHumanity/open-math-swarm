# Arxiv/2606.11069/RuzsaNumbers.lean: extremal sets for Ruzsa numbers (Problems 1-3 of Ding-Li-Li-Niu-Zhao)

Targets:
- `Arxiv.«2606.11069».extremalSets_different_card` : ∃ M, ∀ m ≥ M, ∃ A₁ A₂ ∈ extremalSets m, A₁.card ≠ A₂.card
- `Arxiv.«2606.11069».extremalSets_largestGap_small` : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ A ∈ extremalSets m, largestGap m A / m ≤ ε
- `Arxiv.«2606.11069».extremalSets_even_proportion` : ∀ ε > 0, ∃ M, ∀ m ≥ M, Even m → ∀ A ∈ extremalSets m, |evenProportion A - 1/2| ≤ ε

Verdict: no_progress on all three. They are still open. No formalization flaw was found.

## Formalization check
- For m ≥ 1 the set {r | ∃ A, IsBounded m r A} is nonempty (A = range m gives σ ≡ m). So `ruzsaNumber m` is attained and extremalSets m is nonempty. The only junk case is m = 0 (R_0 = 0, A = ∅), and the "m ≥ M" quantifier makes it irrelevant.
- For a ∈ A ⊆ range m, `gap` is the true cyclic distance to the next element; it is at most m because d = m works. So `largestGap` equals the paper's G(A) (it is m when |A| = 1).
- `evenProportion` matches p_m(A). A is nonempty for m ≥ 1, so there is no division by 0.
- The quantifier structure matches lim sup_{m} sup_{A ∈ A_m} (…) = 0 for Problems 2 and 3 and "for all sufficiently large m" for Problem 1.

## Prior art
- Source paper arXiv 2606.11069v1 (read in full from the local bulk copy). It proves only partial results: Prop 5.4 gives lim sup sup G(A)/m ≤ 1/2. Prop 5.5 gives m/2 ≤ |E_A||O_A| ≤ ⌊R_m/2⌋m/2. Cor 5.3 says that if R_m = 6 eventually, then lim sup |p - 1/2| ≤ sqrt(1/8).
- arXiv 2607.06167 (Ding-Sun-Zhao, R_m ≤ 128; read). It contains nothing on extremal sets.
- Web searches (several phrasings), the fc-main git history (only the PR #9848 that added the file) and prior.py found no resolution. GitHub issue/PR search was rate-limited, and Zenodo, Palomar and Semantic Scholar were blocked, so those sources were NOT searched.

## Why the problems are hard
Disproving any of the three needs exact knowledge of A_m for infinitely many m. For m > 45 we have R_m ≥ 6 (Sándor-Yang, Prop 2.3 of the paper), so any set with σ ≤ 6 is extremal. But no infinite family with σ_A ≤ 6 is known: the best general upper bound is 128, and R_m = 6 for all m ≥ 40 is Conjecture 2.3. Proving any of the three needs structural control of all extremal sets without knowing R_m. Tractability is about 1.

## Numerical data (new computation, finite: does not settle any asymptotic statement)
I ran a local search (scratch/Arxiv_2606_11069_RuzsaNumbers/s.c). Every set below was rechecked independently by recomputing all ordered sums mod m in verify.py: min σ ≥ 1 and max σ = 6. Since R_60 = 6 (paper's table, Sándor-Yang lower bound), all of these lie in A_60.
- Different sizes in A_60: sizes 13, 14, 15 and 16 all occur, e.g.
  - {0,2,3,7,8,10,17,26,28,37,41,51,55} (13)
  - {0,8,12,13,15,16,22,25,26,28,32,37,53,55} (14)
  - {0,1,5,15,16,19,28,33,36,39,48,49,50,52,53,58} (16)
  At m = 80, sizes 16 and 17 occur.
- Large gap: {0,2,3,10,12,13,15,16,19,23,29,33,34,38,40} ∈ A_60 has G = 24 = 0.4·m (the gap from 40 to 60). At m = 80, G = 22 (0.275 m) occurs.
- Skewed parity: {0,11,17,25,27,28,32,34,35,37,41,47,55,59} ∈ A_60 has 4 even elements out of 14 (p = 0.286). {0,1,3,7,11,12,19,25,28,30,40,41,45,47,57} has p = 1/3.
- At m = 120 the naive search found no σ ≤ 6 set at all within its budget. The paper also needed deep searches for m ≥ 94.

So in small cases G/m and |p - 1/2| are far from 0. This is weak evidence that Problems 2 and 3 may have negative answers, but it says nothing about the asymptotics.

## What would make progress
An explicit infinite family with σ_A ≤ 6 (which would also prove R_m = 6 along it) that has G(A) ≥ cm or a skewed parity would disprove Problems 2 and 3.
