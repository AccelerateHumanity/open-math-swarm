# Arxiv.«1003.1454».base_sequence_conjecture — triage

Formal statement: for every n : ℕ there exist a b c d : List ℤ with IsBaseSequence n a b c d. That means ±1 lists of lengths n+1, n+1, n, n where, for every lag k in [1, n], the sum of the aperiodic autocorrelations (sum over zipWith (*) a (a.drop k)) is 0.
This is exactly BS(n+1,n) ≠ ∅ for all n ≥ 0 (Djokovic, arXiv:1003.1454, eq. (1.1)). Lags k ≥ n+1 vanish automatically (k = n+1 for the long sequences gives an empty zip). There is no formalization flaw. n = 0 is witnessed by [1],[1],[],[] (this is the file's own test).

Prior art:
- Djokovic 2010 (arXiv:1003.1454, read via paper.py): BSC holds for n ≤ 38 and for Golay numbers.
- Wang & Zhu, arXiv:2506.20296v3 (Feb 2026, read via paper.py): BS(n+1,n) built for n = 41, 42, 43. Proposition 3.1: BSC verified for n ≤ 43 and for Golay numbers. It is "still open" for n > 43. The same paper reports that NNS(42) and NNS(44) do not exist (counterexamples to Yang's conjecture, a subclass only). Those results do not affect BSC.
- arXiv:2609.25543 (read via paper.py) mentions BS(84,83) as an unknown case and reports only a failed annealing search.
- The web searches found no proof or counterexample. The GitHub issue/PR search could not run (rate limit), and prior.py timed out (Zenodo, Palomar and Semantic Scholar were blocked).

Check performed: I parsed the BS(42,41) table from the Wang–Zhu text and confirmed by computer that the sum of the autocorrelations is 0 at every lag 1..41 (script scratch/Arxiv_1003_1454_BaseSequences/chk.py). The n=42 and n=43 tables are garbled in the text extraction, so I did not check them.

Verdict: open. This is a famous hard problem (it implies the Hadamard conjecture), so tractability is 1. No progress.
