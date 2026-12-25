# Kourovka 1.40 - correctness check of the partial claim

Verdict: not refuted. The partial proposition and the reduction are correct; the problem itself stays unsettled, as the claim says.

- Statement: matches the Notebook text (v51, 30 Nov 2026; read; no solution comment on 1.40). H, K normal, H ⊔ K = ⊤, n depends on x and y.
- Convention: "harmless because over all x, y" is asserted without proof in the write-up. It is true. With a_n Lean's
  commutator from x^-1 and b_n the write-up's from x, put v_n = a_n y and u_n = (b_n y^-1)^-1. Both v_n and y^(n-1) u_n y^-(n-1)
  satisfy t -> t y t^-1 with the same first term x^-1 y x, so a_n = 1 iff b_n = 1 for n >= 1. Also checked in the free group, n <= 11.
- Lemma 1: induction correct; end letters occur exactly once (script, j <= 12). A trivial n or k = 0 can be absorbed by raising k.
- Lemma 2: correct. [n^(h^j),_k h] = [n,_k h]^(h^j) = 1, so h-1 is nilpotent on S/S'; S/S' is abelian, so S<h>/S' is
  nilpotent (even if <h> meets S); Hall applies since S is normal and nilpotent. <h,n_i> = S<h>.
- Proposition: correct. G/N = H/N x K/N is Engel; [h,k] in N; N<h>, N<k> contain N and L/N is abelian, so both are normal in L;
  Hirsch-Plotkin gives L locally nilpotent; z, y in L.
- Reduction: correct. x in N keeps [x,_m y] != 1 for all m; H_0 contains h, x and K_0 contains k, x; G_0/N_0 is abelian;
  N_0 not locally nilpotent is the contrapositive of the proposition. H_0, K_0 contain N_0, so neither is locally nilpotent.
- Golod-Shafarevich paragraph: only a sketch, labelled unfinished; I agree it proves nothing about the survival of [x,_n hk].

Script: work/q02/scratch/verify/k140_corr.py (own code). One web search showed no resolution (extracts only).
Not opened: issue 1915, Zenodo, Palomar. Not formalized in Lean.
