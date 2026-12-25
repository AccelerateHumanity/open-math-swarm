# arXiv:2510.24280v2, Conjectures 11 and 12: already solved

**Source.** Bhagat, Kulkarni, Larsson, Murali, *Tie-breaking in self interest cumulative subtraction games*, Definition 2 and Section 4.

**Statement.** S = {s2, s1}, s2 < s1; outcomes o_X(h) = (mover's total, other's total) as in Definition 2.
- Conjecture 11: if s1/s2 = (k+1)/k for some k in N, then o_FvF(h) = o_AvA(h) for all h.
- Conjecture 12: if s1 < 2 s2 and s1/s2 is not of that form, a heap with o_FvF(h) != o_AvA(h) exists, and the smallest is (n+2)s2 + n s1, where (n+1)/n > s1/s2 > (n+2)/(n+1).

**Verdict: already solved, both, as stated.** Credit belongs to the author of pull request 27888 of
`lefttosolve2/open-math-agents` (opened 28 Nov 2026, listed as open on 25 Dec 2026; commits by rahul-mahadik; the package names
"Codex, GPT-6 family" as its tool): <https://github.com/lefttosolve2/open-math-agents/pull/27888>, folder
`research/subtraction-conjectures-11-12`, read at commit bf2b5e07ab7e293697c03b623a41570ec34f9005.
Nothing here is a new result of ours.

## The argument there (our paraphrase)

Write a = s2, d = s1 - s2, L = 2a + d, h = tL + r with 0 <= r < L.

*Conjecture 12.* Let nd < a < (n+1)d. If td < a, and also (t+1)d <= a when r >= 2a, then for all four conventions the outcome is
- (t(a+d), ta + d min(t, floor(r/d))) if r < a,
- ((t+1)a + d min(t+1, floor((r-a)/d)), t(a+d)) if r >= a.

Induction on h in the four ranges r < a, a <= r < a+d, a+d <= r < 2a, 2a <= r. In the first, second and fourth one move is strictly
better (or is the only one, or none is legal); in the third both moves leave the opponent the same amount, so ties do not matter.
Every h < H = nL + 2a = (n+2)a + n(a+d) is covered. At H both moves give the mover a + n(a+d), and leave the opponent (n+1)a or
n(a+d). These differ by a - nd > 0, so FvF and AvA differ first at H.

*Conjecture 11.* By scaling take S = {k, k+1}. A similar closed form holds for t <= k. For the k+1 consecutive heaps
from (k-1)(2k+1) on, the outcome is the same for all conventions and the two totals sum to h. If both options of h have this property,
two moves that tie for the mover also tie for the opponent, so h has it too; induction covers all larger heaps.

## What was checked

- Both Lean statements were compared with Definition 2 and the conjectures: they match (ratios cross-multiplied, k >= 1, all heaps,
  `IsLeast` for the smallest heap, existence of n included).
- Both proof files (439 and 452 lines) were read in full. No gap was found, and there is no sorry, axiom or native_decide in them.
- `check.py`, written independently from Definition 2, tests all pairs s2 <= 40, s2 < s1 <= 2 s2: equality of all four conventions for
  158 pairs of Conjecture 11 (heaps up to (n+6)(s1+s2)), and for 662 pairs of Conjecture 12 the closed form, the first heap and both outcomes there. No exception.

## What remains uncertain

- The Lean files were **not compiled by us** (we do not run code from other repositories). Their authors report a kernel and axiom
  audit with Lean 4.33.1. The pull request says its statements are proposed, not registered or accepted by that project.
- Only the files were read, not the discussion on the pull request (API access was refused).
- Issue 45795 of `the-omega-institute/trureturing` (19 Dec 2026) announces work on Conjecture 11; only its title was seen.
- Not searchable from here: Zenodo, Palomar, Semantic Scholar; one GitHub search phrase hit the rate limit.
