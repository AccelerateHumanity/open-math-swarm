# Wikipedia/DedekindNumber.lean: triage

## DedekindNumber.M_eq (verdict: misformalized)

Formal statement: `def M_eq.answer : ℕ → ℕ := sorry`, `theorem M_eq : M = M_eq.answer`.

Informal intent (docstring): "No closed-form expression that *allows efficient computation*
of Dedekind numbers is currently known."

Flaw: the formal statement only asks for some function `ℕ → ℕ` equal to `M`. It has no
efficiency or "closed form" constraint. The same file already contains an explicit closed
arithmetic formula `kisielewiczFormula`, and its theorem `M_eq_kisielewiczFormula : M = kisielewiczFormula`
is tagged `research solved`, with a link to a formal Lean proof (Palomar entry
PALOMAR-2026-11-24-000019; source repository github.com/joelcanary/kisielewicz-dedekind-lean,
linked in fc PR #8264, commit 13a5ca0b, author KodamaSecLabs / joelcanary). So
`M_eq.answer := kisielewiczFormula` settles the formal statement as written, as the file itself
concedes. (Also `M' ` together with `M_eq_M'` proves it in one line, but that answer is only
a restatement.) The formal statement therefore does not capture the open question. "Efficient
closed form" is not a precise mathematical notion, so it probably cannot be formalized as a
`question value`.

Not checked: I could not open the Palomar entry or the linked repository on this machine, so
I did not check the formal proof of Kisielewicz's formula myself. I submitted no Lean proof.
The repository's small-n tests (n = 0..3) agree with M. The code's upper limit `Icc 1 (2^n)`,
which differs from the docstring's `2^n - 1`, does no harm: bit `2^n` of `k < 2^(2^n)` is 0, so that factor is 1.

## DedekindNumber.Dedekind_10 (verdict: no_progress)

The exact value of M(10) is a famous open computational problem. M(9) was computed in 2023
(Jäkel; Van Hirtum et al.). Web search (Dec 2026) finds only estimates of about 8.93e78:
arXiv 2606.09795 and 2607.08446, seen as search extracts only. No exact computation turned up.
An exact computation is far beyond the resources here. Tractability 0.

Sources not opened: GitHub issues 2360/3490/3596 (the API rate limit blocked them), Zenodo, Palomar, OEIS.
