# arXiv:2411.08139 (K. O'Bryant, "Visualizing the Sum-Product Conjecture"), Conjecture 2 -- disproved

## Statement (as printed, p. 2)
Let A be a set of n >= 2 positive integers. Then |A+A| + |AA| >= |A|^((1+sqrt5)/2),
where A+A = {a+b : a,b in A} and AA = {ab : a,b in A}.
(Section 3.5: the conjecture is based on the minima of log_n(|A+A|+|AA|) over the author's dataset, n <= 32;
the author calls the golden ratio "whimsical".)

## Verdict: false. Explicit counterexample, verified in Lean.
A = the 60 smallest positive 7-smooth integers
{1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,25,27,28,30,32,35,36,40,42,45,48,49,50,54,56,60,63,64,
 70,72,75,80,81,84,90,96,98,100,105,108,112,120,125,126,128,135,140,144,147,150,160,162}.
|A+A| = 296, |AA| = 444, sum 740, while 60^phi = 753.54...

Rigorous inequality: sqrt5 > 2.23 (since 2.23^2 = 4.9729 < 5), so phi > 323/200, so
60^phi > 60^(323/200), and 60^(323/200) > 740 because 60^323 > 740^200 (exact integer comparison).

Other counterexamples (exact counts, script check.py): first n 7-smooth numbers for n = 56, 58, 59, 60, 61, ...
(n = 56 is the smallest of this family: S+P = 672 < 56^phi = 673.9); 7-smooth sets fail for 136 values of
n in [20,200), 11-smooth for n from 68, 13-smooth from 86. This is consistent with the paper's own data
(min log_n(S+P) about 1.645 at n = 32 and decreasing) -- the dataset stopped at n = 32.

## Lean
solution.lean (accepted, id own_arXiv_2411_08139_Conjecture_2_01c52386, mode disproof, axioms
propext/Classical.choice/Quot.sound). Statement uses Mathlib pointwise Finset sum/product on Finset N with
positivity and card >= 2 hypotheses, conclusion in R with Real.sqrt and rpow. Proof: A+A subset of an explicit
296-element list, AA subset of an explicit 444-element list (checked by kernel Bool evaluation via
`decide +kernel`, no native_decide), so the cards are at most 296 and 444; then the real bound above.

## Prior art
prior.py (trackers, GitHub) and web searches found no earlier disproof of this conjecture; related GitHub work
(the-omega-institute/trureturing, lean4human repos) addresses other statements of the same paper (Sec 5.2, 5.7).
Bloom-Sawin-Schildkraut-Zhelezov (arXiv:2605.28781) disprove the Erdos sum-product conjecture over the reals
(seen only in extracts); it does not address this integer statement. Zenodo, Palomar and Semantic Scholar were
blocked; some GitHub searches were rate-limited.

## Side note (Conjecture 1)
As printed, Conjecture 1 has (2n+1)^2 where geometric progressions give (2n-1)^2 (likely typo); not treated here.

## Correction (December 25, 2026): follows from known results

Sets printed in the final report of the programming contest 'Sums and Products I' (Al Zimmermann's Programming Contests, February 2016), https://azspcs.com/Contest/SumsAndProducts1/FinalReport , already break the bound; so do sets plotted in Figure 11 of the source paper. We found nobody who had said so. Our file is a Lean-checked counterexample with 60 numbers.

Our file is a Lean-checked proof of this, not a new result in substance.
