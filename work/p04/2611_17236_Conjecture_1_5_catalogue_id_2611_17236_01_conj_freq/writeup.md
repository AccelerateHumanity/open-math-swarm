# Conjecture 1.5 of Cook and Gu (Poissonian field with a deterministic frequency cutoff)

**Source.** N. A. Cook, H. Gu, *On the maximum of Poissonian log-correlated fields*, arXiv:2611.17236v1, Conjecture 1.5, eq. (1.19).

**Verdict.** Proof of the conjecture, taking as given the lemmas of the same paper (v1) listed in Section 1. Those lemmas are quoted, not re-proved. Several of their proofs in v1 adapt proofs of Kriechbaum [K] and Mallein–Miłoś [MM1, MM2] by reference; I did not open those three papers. No Lean proof.

## 0. Statement and conventions

`f` is smooth, 1-periodic, `E f(v)=0` for `v` uniform on `[0,1)`, and the distribution function of `f(v)` is Hölder continuous. `τ_1<τ_2<…` are the arrival times of a rate-1 Poisson process, `(v_j)` iid uniform on `[0,1)`, independent of `(τ_j)`.
`Y_N(t)=Σ_{j: e^{τ_j}≤N} f(e^{τ_j}t+v_j)` and `Z_N=#{j: e^{τ_j}≤N}`.

> **Theorem.** `max_{|t|≤1} Y_N(t) = c_1 Z_N + c_2 log N − (c_3+o_P(1)) log log N` as `N→∞`, with `c_1=λ(θ*)/θ*`, `c_2=1/θ*`, `c_3=φ*/θ*`.

The abstract of the paper says "analytic", but the model is introduced in Section 1.1 for smooth `f`, and that is the standing hypothesis used here. Analyticity is used nowhere below, nor in the parts of the paper's proofs that I read (the proofs of Lemmas 3.2 and 5.2 use only smoothness).

(1.19) is printed with `log Y_N`. This is a misprint: `Y_N` is the field itself and takes negative values.

Notation: `L=log N`; `λ=λ(θ*)` when it stands alone; `c_0=λ'(θ*)`, `θ*c_0−λ=1`; `σ=θ*√λ''(θ*)`; `φ*=1/2+2γ(1/σ)`; `P*` is the tilted law, under which the `v_j` are iid with density `e^{θ* f−λ}`. `S_j=Σ_{i≤j}(θ* f(v_i)−θ* c_0)` is, under `P*`, a centred walk with bounded iid steps of variance `σ²`. `B` is a standard Brownian motion, `G=σB`. As in the paper, `p^{x;y,z}_{a,b;X}(w)` is the probability, over `X` only, that `X_j−(w_{a+j}−w_a) ≤ x` for all integers `0≤j≤b−a` and that at `j=b−a` this quantity lies in `x+[−y−z,−y]`; and `p^{x;J}` has `x+J` as end window.

**Idea.** Given `Z_N=n`, the points are `n` iid uniforms on `[0,L]`. So they have the law of `(θτ_1,…,θτ_n)` with the *random scale factor* `θ=L/τ_{n+1}=1+O_P(n^{-1/2})`. In terms of `W_j=τ_j−j`, the environment changes by a line of slope `O(n^{-1/2})` plus a small sublinear curve. The paper's comparison Lemma 6.3 is uniform over exactly such curves. Hence all quenched barrier estimates pass to the conditioned environment, and the two moment arguments can be run there. The one input that is not of this type, the fine stability Lemma 4.6, is replaced by a pigeonhole argument.

## 1. What is quoted from the paper

* **(Q1)** Lemma 3.2: with probability `≥1−n^{-10}`, `τ_i−τ_j ≥ (i−j)/2` whenever `i,j≤n`, `i−j≥C log n`.
* **(Q2)** Lemma 3.3: for `ε>0`, a.a.s. `sup_{0≤x,y≤log³n} P*(max_{j≤n}(S_j−W_j)≤x, S_n−W_n≥x−y | W) ≤ n^{-φ*+ε}`, where `W_j=τ_j−j`.
* **(Q3)** Proposition 6.1: a.a.s. `p^{10;10,1}_{0,n;B}(W/σ) ≥ n^{-φ*−ε}`.
* **(Q4)** Lemma 6.3. Fix `D',C_1,C_2,c_1',c_2',δ`. For each block `[a,b]` with `N=b−a` large there is an event of probability `≥1−δ` on which, *simultaneously* for all `x,y∈[4,(log N)^{D'}]`, `z∈[c_1',c_2']` and *all* continuous curves `h` with
 `|c|≤C_1N^{-1/2}`, `c=(h_b−h_a)/N`, and `|h_{a+s}−h_a−cs| ≤ C_2 g(s)`, `g(s)=((1+s)∧(1+N−s))^{1/6}−1`,
 one has `(xy)^{-C_δ} ≤ p^{x;y,z}_{a,b;B}((W−h)/σ) / p^{10;10,1}_{a,b;B}(W/σ) ≤ (xy)^{C_δ}`.
 (It is applied to the walk `W/σ` and the curve `h/σ`.)
* **(Q5)** Claim 6.10. Let `m=⌈C_cut log⁴n⌉`, `I=[−3log²n,−log²n]`, `log log n ≪ r_n ≪ log n`, and `h_j=min(j,n−j)^{1/6}−jA/n`. With probability `≥1−δ`, uniformly for `|A|≤M log n`, `x∈[r_n,2log²n]`, `y∈[0,log²n]`, `z∈[r_n,3log n]`,
 `p^{x;I}_{0,m;S}(W−h)` and `inf_{u∈−I} p^{u;[−y−z,−y]}_{n−m,n;S}(W−h)` are both `≥ (log n)^{-C_δ}`.
* **(Q6)** From the proof of Lemma 4.10 (displays (4.52)–(4.55)): if `log log n ≪ a ≪ log n`, there is `C` such that a.a.s., for all `1≤ℓ≤log⁷n`, `P*(max_{j≤ℓ}(S_j−W_j+j^{1/6})≤a/3, S_ℓ−W_ℓ+ℓ^{1/6}∈[−a/3,a/3] | W) ≥ (log n)^{-C}`.
* **(Q7)** Proposition 5.1 (path decoupling), used with `A=λ=2`, `K=1`. Let `T_k` be uniform on `[a_k,a_k+δ)`, `U_k` uniform on `[0,1)`, all independent, `a_1≤a_2≤…`, and `a_k−a_1≥α log k` for `k≥1/δ`. If `|s−t|≥δ^{-C}e^{-a_1}`, then the partial-sum paths `Σ_{k≤m}f(e^{T_k}u+U_k)`, `u=s,t`, satisfy
 `P(both paths in given interval tubes) ≤ (1+O(δ)) P(path s in the O(δ²)-enlarged tube) P(path t in the O(δ²)-enlarged tube)`.
* **(Q8)** The KMT coupling of `S` with `G` (Lemma 4.11): for each `q` there is `C_q` with `P*(max_{j≤n}|S_j−G_j|>C_q log n) ≤ n^{-q}`.

(Q2)–(Q6) use only that `W` is a random walk with steps `Exp(1)−1`. So they also hold for `W_j=τ_{n_0+j}−τ_{n_0}−j` with any deterministic `n_0`.

## 2. Reduction to the conditional law

`Z_N` is Poisson with mean `L`, so `P(|Z_N−L|>A√L)≤A^{-2}`. On `|Z_N−L|≤A√L`, `log Z_N=log log N+o(1)`. So it is enough to prove, for each fixed `A` and `ε`, that as `L→∞`, uniformly over integers `n` with `|n−L|≤A√L`,

(2.1)  `P( |θ* max_{|t|≤1}Y_N(t) − (λn+L−φ* log n)| > ε log n | Z_N=n ) → 0`.

**Coupling.** Given `τ_{n+1}`, the vector `(τ_1,…,τ_n)/τ_{n+1}` consists of the order statistics of `n` iid uniforms on `[0,1]`, whatever the value of `τ_{n+1}`. So if `(τ_j)` is an *unconditioned* rate-1 process and

(2.2)  `θ:=L/τ_{n+1}`, `τ'_j:=θτ_j` (`1≤j≤n`),

then `(τ'_1,…,τ'_n)` has exactly the law of `(τ_1,…,τ_n)` given `Z_N=n`. Put `κ=θ−1`. For every `η>0` there is `K=K(A,η)` such that `|κ|≤K/√n` with probability `≥1−η` for all large `n`.

From now on environment events are events of the unconditioned process `(τ_j)`, and everything is uniform over `|n−L|≤A√L`.

## 3. Barrier estimates in the scaled environment

Let `n_0=n_0(n)≥0` be deterministic with `n_0=o(n)`, `n_1=n−n_0`, and `W_j=τ_{n_0+j}−τ_{n_0}−j` for `0≤j≤n_1`. Let `m=⌈C_cut log⁴n_1⌉`, `N_0=n_1−2m`, and

`𝔅:=p^{10;10,1}_{m,n_1−m;B}(W/σ)`.

Call a path `w` on `{0,…,n_1}` **admissible** if `w_0=0` and `w_j=W_j+κj+κW_j+e_j` with `|κ|≤K/√n`, `|e_j|≤1`. Here `κ` and `e` may depend on `W` in any way. Write `h_j=ϑ min(j,n_1−j)^{1/6}−jD/n_1` with `ϑ∈{0,1}` and `|D|≤M log n`, and `Q_j=S_j−w_j+h_j`.

**Regularity event.** Let `H_K` be the event that `|W_j−W_i|≤K|j−i|^{2/3}` for `i∈{0,m}`, `j≥i`, and for `i∈{n_1,n_1−m}`, `j≤i`. Each of these four conditions concerns a random walk or a reversed one, and `sup_j|W_j|j^{-2/3}<∞` a.s. So `P(H_K)→1` as `K→∞`, uniformly in `n`.

**Lemma 1 (admissible paths are allowed curves).** On `H_K`, for every admissible `w`, every `D` and `ϑ` as above, `w−h=W−h̃`, where the linear interpolation of `h̃` satisfies the hypotheses of (Q4) on `[m,n_1−m]`, with constants depending only on `K`.

*Proof.* `h̃_j=h_j−κj−κW_j−e_j`. Put `c'=−κ−D/n_1`. For integers `1≤s≤N_0`, on `H_K`,
`|h̃_{m+s}−h̃_m−c's| ≤ s^{1/6}+(K/√n)K s^{2/3}+2 ≤ (K²+3)s^{1/6}`, because `s^{2/3}n^{-1/2}≤s^{1/6}` for `s≤n`. The same bound holds from the right end of the block, with `N_0−s`. Taking `s=N_0`, the mean slope is `c=c'+O_K(N_0^{-5/6})`, so `|c|≤C_KN_0^{-1/2}`. Hence `|h̃_{m+s}−h̃_m−cs| ≤ 2(K²+3)s^{1/6}`, and likewise with `N_0−s`; together, `≤C_K min(s,N_0−s)^{1/6}` at integers. For integers `1≤s≤N_0−1` this is `≤C'_Kg(s)`, since `((1+x)^{1/6}−1)x^{-1/6}` is increasing and positive on `[1,∞)`. At `s=0,N_0` the left side is 0. As `g` is concave, the bound extends to the linear interpolation. ∎

**Lemma 2 (upper bound).** For all `δ,K,M` there is `C` such that with probability `≥1−δ−P(H_K^c)`, for all large `n`, simultaneously for all admissible `w`, all `D,ϑ`, and all `0≤x≤3log²n`:
`P*(max_{1≤j≤n_1}Q_j≤x, Q_{n_1}≥−3log²n | W) ≤ (log n)^C 𝔅`.

*Proof.* On `H_K`, `|w_m−h_m|=O_K(m^{2/3})=O_K(log^{8/3}n)`, and the same holds for the increment of `w−h` over the last `m` steps. By Hoeffding, `|S_m|` and `|S_{n_1}−S_{n_1−m}|` are at most `½log³n` except with `P*`-probability `e^{-c log²n}`. So, up to a probability `n^{-ω(1)}`, on the event in question `Q_m` and `Q_{n_1−m}` lie in `[−log³n,x]`. By the Markov property at time `m` the probability is at most `n^{-ω(1)}` plus the supremum over `u∈[−log³n,x]` of the probability that the walk started at `u` at time `m` stays `≤x` up to `n_1−m` and ends in `[−log³n,x]`. Replace `S` by `G` with (Q8), at the cost of `n^{-q}` and of raising the barrier by `C_q log n` and widening the end window by the same amount. After division by `σ` the height is at most `log⁴n`. Raise the height by 4 and cut the end window into at most `log⁴n` unit windows. By Lemma 1 and (Q4), each has probability `≤(log n)^{C}𝔅`. By (Q3) and stationarity (the block has length `N_0~n`), `𝔅≥n^{-φ*−1}` a.a.s., so with `q>φ*+2` the additive errors are absorbed. ∎

**Lemma 3 (lower bound).** Let `log log n≪a≪log n`. In the setting of Lemma 2 with `ϑ=1`, with probability `≥1−δ−P(H_K^c)`, simultaneously for all admissible `w` and all `D`:
`P*(max_{1≤j≤n_1}Q_j≤a, Q_{n_1}∈[0,a] | W) ≥ (log n)^{-C}𝔅`.

*Proof.* Let `ℓ=log n_1`. On `H_K`, `|w_j−W_j|≤2` for `j≤m`, and `|(w_j−w_{n_1−m})−(W_j−W_{n_1−m})|≤3` for `j≥n_1−m`, because `κm→0` and `κm^{2/3}→0`.

*First block.* If the walk `S−W+h` stays `≤a−2` on `[0,m]` and ends in `(a−2)+[−3ℓ²,−ℓ²]`, then `Q` stays `≤a` and `Q_m∈a+[−3ℓ²−4,−ℓ²+4]`. By (Q5) with `r_n=a/2`, this has probability `≥(log n)^{-C}`.

*Middle block.* Let `u=a−Q_m∈[ℓ²−4,3ℓ²+4]`. I need a lower bound for the probability that the increment of `Q` over the middle block stays `≤u` and ends in `u+[−2.1ℓ²,−1.9ℓ²]`. With `d=C_q log n`, (Q8) bounds it below by the `G`-probability of staying `≤u−d` and ending in `(u−d)+[−2ℓ²−σ,−2ℓ²]`, minus `n^{-q}`. In units of `σ` this is a unit window with height and depth in `[4,log³n]`. So by Lemma 1 and (Q4) the probability is `≥(log n)^{-C}𝔅−n^{-q}≥½(log n)^{-C}𝔅`.

*Last block.* Now `u'=a−Q_{n_1−m}∈[1.9ℓ²,2.1ℓ²]`. If the increment of `S−W+h` over the last block stays `≤u'−3` and ends in `(u'−3)+[−(a−6),0]`, then `Q` stays `≤a` and ends in `[0,a]`. By (Q5), applied with height `u'−3∈[ℓ²,3ℓ²]`, `y=0`, `z=a−6`, this has probability `≥(log n)^{-C}`.

Multiply the three bounds, using the Markov property. ∎

**Lemma 4.** `𝔅=n^{-φ*+o_P(1)}`.

*Proof.* The lower bound is (Q3) on a block of length `N_0=(1+o(1))n`. For the upper bound apply Lemma 3 with `w=W`, `D=0`, and some `a` as above. Since `h≥0` and `h_{n_1}=0`, the event there is contained in `{max(S_j−W_j)≤a, S_{n_1}−W_{n_1}≥0}`, whose probability is `≤n^{-φ*+ε}` by (Q2). ∎

(A numerical check of the mechanism is in `check_scaling.py`. It computes the quenched Gaussian barrier probability for `W` and for the scaled environment on the same sample. For `n=100,400,1600` and `L=n+A√n`, `A∈{−2,0,2}`, with 12 samples each, the log-ratio stays bounded: mean between −1.9 and 0.7, largest absolute value 2.9, with no visible growth in `n`, while the log-probability itself goes from about −4 to about −9.8.)

## 4. Upper bound in (2.1)

Take `n_0=0`. Then `τ'_j−j=W_j+κj+κW_j=:w_j` is admissible with `e=0`. Let `X'_j(s)=Σ_{i≤j}f(e^{τ'_i}s+v_i)`, so that `X'_n` has the law of `Y_N` given `Z_N=n`. Let `K_j=λj+τ'_j`. Since `θ*c_0−λ=1`, `θ*X'_j(0)−K_j=S_j−w_j`.

*Mesh.* On the event of (Q1) and `θ≥1/2`, `e^{-τ'_j}Σ_{k≤j}e^{τ'_k}≤C log n`. So `|X'_j(s)−X'_j(t)|≤C` for all `j≤n` whenever `|s−t|≤e^{-τ'_j}/log n`. Let `Σ_j=[−1,1]∩(e^{-τ'_j}/log n)ℤ`; `|Σ_j|≤3e^{τ'_j}log n`.

*Barrier.* By stationarity in `s` and the change of measure,
`P(θ*X'_j(0)−K_j>½log²n | τ') = E*[e^{λj−θ*X'_j(0)};…] ≤ e^{-τ'_j−½log²n}`.
Summing over `Σ_j` and `j≤n`, a.a.s. `θ*X'_j(s)−K_j≤log²n` for all `|s|≤1`, `j≤n`.

*Endpoint.* Let `E_s={max_j(θ*X'_j(s)−K_j)≤2log²n, θ*X'_n(s)−K_n≥−(φ*−ε/2)log n}`. Then
`P(∪_{s∈Σ_n}E_s | τ') ≤ 3e^{τ'_n}(log n) E*[e^{λn−θ*X'_n(0)};E_0] ≤ 3(log n) n^{φ*−ε/2} P*(E_0 | τ')`,
and `P*(E_0 | τ')≤(log n)^C𝔅≤n^{-φ*+ε/4}` with probability `≥1−δ−o(1)−P(H_K^c)`, by Lemma 2 (`ϑ=0`, `D=0`) and Lemma 4. So the union has probability `O(n^{-ε/8})`. As `K_n≤λn+L`, off this event `θ*max X'_n≤λn+L−(φ*−ε)log n` for large `n`. Let `n→∞`, then `K→∞`, `δ→0`. ∎

## 5. Lower bound in (2.1)

**Set-up.** Let `a=(log n)^{3/4}`, `M_0=⌈Le^a⌉`, `ρ=L/M_0`, so `ρ≍e^{-a}`; `n_0=⌊C_0a⌋` with `C_0` a large constant fixed at the end; `n_1=n−n_0`. **Constants in `O(a)` below do not depend on `C_0`**, except where `O_{C_0}` is written. Powers of `log n` are `e^{o(a)}`.

Given `Z_N=n` the points are `n` iid uniforms on `[0,L]`. Divide `[0,L]` into `M_0` bins of length `ρ`. Sample first the bins, and label the points so that the lower bin ends `τ̂_1≤…≤τ̂_n` are non-decreasing, ties being labelled independently of the positions inside the bins. Let `T̂=(τ̂_j)`. Given `T̂`, the points are `τ̃_j=τ̂_j+r_j` with `r_j` iid uniform on `[0,ρ)`, independent of the iid uniform phases `v_j`. The full field is `Y=Σ_{j≤n}f(e^{τ̃_j}·+v_j)`, whatever the labelling (so no analogue of the paper's Lemma 4.1 is needed). In the coupling (2.2), `τ̂_j=ρ⌊τ'_j/ρ⌋`. Write `τ̂_{i,j}=τ̂_j−τ̂_i`, and
`V_j(s)=Σ_{n_0<i≤n_0+j}f(e^{τ̃_i}s+v_i)`, `w_j=τ̂_{n_0,n_0+j}−j`, `K̂_j=λj+τ̂_{n_0,n_0+j}`.
Then `‖Y−V_{n_1}‖_∞≤‖f‖_∞n_0=O_{C_0}(a)`. Also `w_0=0` and `w_j=W_j+κj+κW_j+e_j` with `|e_j|≤ρ`, so `w` is admissible for `W_j=τ_{n_0+j}−τ_{n_0}−j`.

Let `𝔅̂=p^{10;10,1}_{m,n_1−m;B}(w/σ)`. This is a function of `T̂`. By Lemma 1 and (Q4), `𝔅̂=(log n)^{O(1)}𝔅`. Let `M=φ*+2`, `D=max(log 𝔅̂, −M log n)≤0`, `μ_ℓ=min(ℓ,n_1−ℓ)^{1/6}`, `h_j=μ_j−jD/n_1`, and
`Z_j(s)=θ*V_j(s)−K̂_j+h_j`.
Given `T̂` and under `P*`, `(Z_j(s))_j` has the law of `(S_j−w_j+h_j)_j=(Q_j)_j`, for each `s`.

**Good environments.** Let `𝒢` be the set of `T̂` such that

* (g1) `τ̂_{i,j}≥(j−i)/4` whenever `j−i≥log²n`, `1≤i<j≤n`;
* (g2) `n_0/2≤τ̂_{n_0}≤2n_0` and `L−τ̂_n≤a`;
* (g3) `τ̂_{n_0+ℓ−1,n_0+ℓ}≤max(a,½μ_ℓ)` for `1≤ℓ≤n_1`;
* (g4) `n^{-φ*−ε}≤𝔅̂` (so `D=log 𝔅̂`), `P*(max_jQ_j≤a, Q_{n_1}∈[0,a]|T̂)≥e^{-a}𝔅̂`, and `P*(max_jQ_j≤x, Q_{n_1}≥−3log²n|T̂)≤e^{a}𝔅̂` for all `0≤x≤3log²n`;
* (g5) `P*(max_{j≤ℓ}Q_j≤a, Q_ℓ∈[−a,a]|T̂)≥e^{-a}` for `1≤ℓ≤log⁷n`.

For every `η>0`, `P(𝒢)≥1−η` for large `n`:
(g1) follows from (Q1) and `θ→1`.
(g2) follows from the law of large numbers and `L−τ'_n=θ(τ_{n+1}−τ_n)=O_P(1)`.
(g3): the gaps are at most `2(τ_{j}−τ_{j−1})+ρ`, so the failure probability is at most `CΣ_ℓe^{-max(a,μ_ℓ/2)/2}=O(a^6e^{-a/2})=o(1)`.
(g4) is Lemmas 2, 3, 4.
(g5): for `ℓ≤log⁷n`, `|w_j−W_j|≤2` and `|h_j−j^{1/6}|≤1` for `j≤ℓ`, so it follows from (Q6).

From here on `T̂∈𝒢` is fixed, and `P̂,Ê` denote conditional probability and expectation given `T̂`.

**Decoupling.** Let `0≤ℓ<n_1` and `|s−t|≥ρ^{-C}e^{-τ̂_{n_0+ℓ+1}}`. By (Q7) with `δ=ρ`, tube events for the increment paths `(Z_j(s)−Z_ℓ(s))_{ℓ<j≤n_1}` and `(Z_j(t)−Z_ℓ(t))_{ℓ<j≤n_1}` have joint probability at most `(1+O(ρ))` times the product of the probabilities of the `ρ`-enlarged tube events. The hypothesis of (Q7) holds because for `k≥1/ρ≥log²n+1`, (g1) gives `a_k−a_1≥(k−1)/4≥α log k`; and the enlargement `θ*O(ρ²)` is `≤ρ`.

**Change of measure.** For `y≥0` let `E_s(y)={max_{1≤j≤n_1}Z_j(s)≤a+y, Z_{n_1}(s)∈[−y,a+y]}` and `F(y)=P̂(E_0(y))`, which does not depend on the point `0`. Since `h_{n_1}=−D`, `θ*V_{n_1}−λn_1=Z_{n_1}+τ̂_{n_0,n}+D`. So
`F(y)=Ê*[e^{λn_1−θ*V_{n_1}(0)};E_0(y)]=e^{-τ̂_{n_0,n}−D+O(a+y)}P*(E_0(y)|T̂)`,
and by (g4)

(5.1)  `F(y)=e^{-τ̂_{n_0,n}+O(a)}` for `0≤y≤5`.

**Choice of the window (replaces the paper's Lemma 4.6).** `F` is non-decreasing, and `F(1)/F(0)≤e^{Ca}` by (5.1). Among the `⌊1/ρ⌋` consecutive ratios `F((k+1)ρ)/F(kρ)`, `0≤k<⌊1/ρ⌋`, whose product is `≤e^{Ca}`, at least one is `≤exp(Ca/⌊1/ρ⌋)`. So there is `y_0∈[0,1]`, depending only on `T̂`, with

(5.2)  `F(y_0+ρ)≤(1+O(aρ))F(y_0)`.

Let `E_s=E_s(y_0)`, `b=a+y_0`, `Σ=[−1,1]∩e^{-τ̂_n}ℤ`, `𝒩=Σ_{s∈Σ}1_{E_s}`. By (5.1),

(5.3)  `Ê𝒩=|Σ|F(y_0)=e^{τ̂_{n_0}+O(a)}`.

**Second moment.** Split the pairs `(s,t)∈Σ²` by `|s−t|`.

*Near pairs,* `|s−t|<ρ^{-C}e^{-τ̂_n}`: they contribute at most `O(ρ^{-C})Ê𝒩=e^{τ̂_{n_0}+O(a)}`.

*Far pairs,* `|s−t|≥ρ^{-C}e^{-τ̂_{n_0}}`: decoupling with `ℓ=0` and (5.2) give `P̂(E_s∩E_t)≤(1+O(ρ))F(y_0+ρ)²≤(1+O(aρ))F(y_0)²`. The total is at most `(1+O(aρ))(Ê𝒩)²`.

*Intermediate pairs,* `ρ^C|s−t|∈[e^{-τ̂_{n_0+ℓ}},e^{-τ̂_{n_0+ℓ−1}})`, `1≤ℓ≤n_1`. Let `II_ℓ` be their contribution. For integers `q≤b+1` put
`E^≤_{s,q}={max_{j≤ℓ}Z_j(s)≤b, Z_ℓ(s)∈(q−1,q]}` and
`E^>_{s,q}={Z_j(s)−Z_ℓ(s)≤b−q+2 for ℓ<j≤n_1, Z_{n_1}(s)−Z_ℓ(s)∈[−y_0−q−1,b−q+2]}`.
`E_s∩{Z_ℓ(s)∈(q−1,q]}` is contained in `E^≤_{s,q}` intersected with the version of `E^>_{s,q}` that is tighter by 1. Given `T̂`, the increments up to `ℓ` at both points are independent of those after `ℓ`. As `|s−t|≥ρ^{-C}e^{-τ̂_{n_0+ℓ+1}}`, decoupling (vacuous for `ℓ=n_1`), stationarity and `2αβ≤α²+β²` give
`P̂(E_s∩E_t) ≤ 2Σ_{q,r}P̂(E^≤_{s,q}∩E^≤_{t,r})P̂(E^>_{0,q})P̂(E^>_{0,r}) ≤ 2Σ_qP̂(E^≤_{0,q})P̂(E^>_{0,q})²`,
where the events `E^≤_{t,r}` are disjoint in `r`. By independence `P̂(E^≤_{0,q})P̂(E^>_{0,q})=P̂(E^≤_{0,q}∩E^>_{0,q})≤P̂(E_0(3), Z_ℓ(0)∈(q−1,q])`: on the intersection `Z_j≤b+2≤a+3` for all `j`, and `Z_{n_1}≥−y_0−2≥−3`.

For the last factor, `h_{n_1}−h_ℓ=−(1−ℓ/n_1)D−μ_ℓ`, so
`θ*(V_{n_1}−V_ℓ)−λ(n_1−ℓ)=Z_{n_1}−Z_ℓ+τ̂_{n_0+ℓ,n}+(1−ℓ/n_1)D+μ_ℓ`.
With `Z_{n_1}−Z_ℓ≥−q−2`, the change of measure gives
`P̂(E^>_{0,q})≤exp(q+2−τ̂_{n_0+ℓ,n}−(1−ℓ/n_1)D−μ_ℓ)P*(E^>_{0,q}|T̂)`.
By (g3), `τ̂_{n_0+ℓ,n}≥τ̂_{n_0+ℓ−1,n}−a−½μ_ℓ`. With `R_ℓ=½μ_ℓ+(1−ℓ/n_1)D` this yields
`P̂(E^>_{0,q})≤exp(q+O(a)−τ̂_{n_0+ℓ−1,n}−R_ℓ)P*(E^>_{0,q}|T̂)`.
There are at most `exp(2τ̂_n−τ̂_{n_0+ℓ−1}+O(a))` such pairs, and `F(3)=e^{-τ̂_{n_0,n}+O(a)}`. Summing over `q`,

(5.4)  `II_ℓ≤e^{τ̂_{n_0}+O(a)}·e^{-R_ℓ}·sup_{q≤b+1}e^qP*(E^>_{0,q}|T̂)`.

* *`ℓ>log⁷n`.* The supremum is `≤e^{O(a)}`. Also `(1−ℓ/n_1)|D|≤¼μ_ℓ` for large `n`: if `ℓ≤n_1/2`, `μ_ℓ≥log^{7/6}n≫|D|`; if `k=n_1−ℓ<n_1/2`, then `(k/n_1)M log n≤¼k^{1/6}`, because `k^{5/6}(log n)/n_1→0` uniformly. So `e^{-R_ℓ}≤e^{-μ_ℓ/4}`, which is summable over `ℓ` with a bounded sum.
* *`ℓ≤log⁷n`.* As `D≤0`, `e^{-R_ℓ}≤e^{-μ_ℓ/2}𝔅̂^{-1}`. If `q<−log^{3/2}n`, then `e^q≤e^{-log^{3/2}n}≤𝔅̂`. If `−log^{3/2}n≤q≤b+1`, then under `P*` the event `A_ℓ={max_{j≤ℓ}Z_j(0)≤a, Z_ℓ(0)∈[−a,a]}` is independent of `E^>_{0,q}`. On both, `max_jZ_j≤a+b−q+2≤3log²n` and `Z_{n_1}≥−a−y_0−q−1≥−3log²n`. By (g4) and (g5), `P*(E^>_{0,q}|T̂)≤e^{a}𝔅̂/P*(A_ℓ|T̂)≤e^{2a}𝔅̂`. So `II_ℓ≤e^{τ̂_{n_0}+O(a)}e^{-μ_ℓ/2}`, again summable.

Hence `Σ_ℓII_ℓ≤e^{τ̂_{n_0}+O(a)}`. Altogether, by (5.3),
`Ê𝒩²≤(1+O(aρ)+e^{-τ̂_{n_0}+C'a})(Ê𝒩)²`, with `C'` independent of `C_0`.
By (g2), `τ̂_{n_0}≥n_0/2≥C_0a/3`. Choose `C_0=6C'`. Then `Ê𝒩²≤(1+o(1))(Ê𝒩)²`, and by Cauchy–Schwarz `P̂(𝒩≥1)≥1−o(1)`, uniformly on `𝒢`.

**Conclusion.** If `𝒩≥1`, some `s∈[−1,1]` has `Z_{n_1}(s)≥−1`, that is
`θ*V_{n_1}(s)≥K̂_{n_1}−h_{n_1}−1=λn_1+τ̂_{n_0,n}+D−1`.
By (g2) and (g4), `τ̂_{n_0,n}≥L−a−2n_0` and `D≥−(φ*+ε)log n`. So
`θ*max_{|t|≤1}Y(t)≥λn+L−(φ*+ε)log n−O_{C_0}(a)`,
and `a=o(log n)`. With `P(𝒢)≥1−η` and `η→0` this is the lower bound in (2.1). Together with Section 4 and Section 2 the theorem follows. ∎

## 6. What remains uncertain

* The proof depends on (Q1)–(Q8), taken from version 1 of a recent preprint. (Q4), (Q5) and (Q2) carry most of the weight; an error in one of them would affect Theorem 1.2 of the paper as well. I read their statements and proofs in v1, but not the papers [K], [MM1], [MM2] to which those proofs refer for some steps.
* What is essential in (Q4) is the uniformity over all curves with slope up to `C_1N^{-1/2}`. This is stated explicitly in Lemma 6.3 of v1. For the linear part it is Girsanov's formula: on the event the endpoint is within `polylog(n)` of `W_N=O_P(√N)`, so the density is `e^{O(1)}`.
* (Q6) is taken from inside the proof of Lemma 4.10, not from its statement.
* The remark in the paper that Conjecture 1.6 (random permutations) is based on Conjecture 1.5 does not make 1.6 a consequence of this proof.

**Prior art check.** I found no earlier proof. The searched sources were: the project's tracker lookup, GitHub issues and pull requests naming the paper (partly rate limited), and several web searches. In the public repository `open-math-agents` I read both files that name the paper; they concern Conjecture 1.6 only. Zenodo, the Palomar registry and Semantic Scholar could not be searched from this machine. A web search extract mentions H. Gu's 2025 Duke dissertation, which has a chapter on this model; I did not open it.

**Lean.** There is no Lean proof of the conjecture. `draft.lean` compiles with the final theorem left as `sorry`. An earlier version (`draft_v1.lean`) assumed `f` real analytic, which is stronger than the paper's hypothesis; the current statement assumes `f` smooth. The file proves these deterministic or elementary steps of the text above:

* the identity for the scaled environment (`scaled_env`), and the curve bounds in the proof of Lemma 1 from one end of the block (`curve_bound`, `rpow_sixth_incr`, `admissible_curve`, `gauge`);
* the pigeonhole step behind (5.2) (`window`);
* the algebra of the change of measure after time `ℓ` and of the exponents in (5.4) (`increment_identity`, `pair_exponent`);
* the last second moment step, by Chebyshev's inequality (`second_moment`).

Not formalised: the coupling (2.2), Lemmas 2 to 4, the two moment arguments, and all of (Q1)–(Q8). The main obstacles are (Q2)–(Q8): the KMT coupling and the quenched barrier estimates are not in Mathlib, and part of their proofs is only cited in the preprint, so they would first have to be written out from [K], [MM1], [MM2].

## References

* [CG] N. A. Cook, H. Gu, *On the maximum of Poissonian log-correlated fields*, arXiv:2611.17236v1.
* [K] X. Kriechbaum, *Tightness for branching random walk in time-inhomogeneous random environment*, Electron. J. Probab. 30 (2025). Cited through [CG].
* [MM1] B. Mallein, P. Miłoś, *Brownian motion and random walk above quenched random wall*, Ann. Inst. H. Poincaré Probab. Stat. 54 (2018). Cited through [CG].
* [MM2] B. Mallein, P. Miłoś, *Maximal displacement of a supercritical branching random walk in a time-inhomogeneous random environment*, Stochastic Process. Appl. 129 (2019). Cited through [CG].
