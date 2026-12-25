# Working notes (route C) - proof found, Lean formalisation in progress
Claim: Theorem 8.2.1 (hence Cor 8.2.2) holds for EVERY tiling. Idea: expand A^{⊗N} = sum over assignments
tau:[N]->blocks of ⊗A_{tau(i)}; Schur-Weyl projections P_lambda (whole) and P_{tau,lambda.} (block group) concentrate
on lambda/N ~ spec|A|^2, lambda_k/N ~ spec|A_k|^2; P_{tau,.} commutes with the coordinate projections of the blocks, so
errors for different tau are orthogonal (this is where the tiling is used). Hence some P_lambda P_{tau,lambda.} != 0, which by a
Kempf-Ness maximum argument gives unitary U_k with sum U_k lambda_k U_k^* = U_0 lambda U_0^*. Let N -> infinity.
p1.lean, p2.lean, p3.lean (concatenate) compile without sorry; p4 = concentration and limit.
