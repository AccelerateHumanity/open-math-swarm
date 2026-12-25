# generates solution.lean from the exact certificate in verify.py
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(open("verify.py").read())
L=lambda x:f"p (.{x[0]} {x[1]})" if x!="w" else "p .w"
def q(f): return f"({f})" if f.denominator==1 else f"({f.numerator}/{f.denominator})"
hL={x:f"(({L(x)} - {L(nb[x])})^2 - (({a[x]}) - {L(nb[x])})^2)" for x in W}
def gdef(e):
    x,y=e; return f"((h{x} + h{y} - ({L(x)} - {L(y)})^2 + (({a[x]}) - ({a[y]}))^2)/2)"
Vs=["w"]+[f"u{i}" for i in range(5)]+[f"v{i}" for i in range(5)]
pat=lambda x:f".{x[0]} {x[1]}" if x!="w" else ".w"
print("-- h, g and rows")
names=[f"h{x}" for x in W]+[f"g{k}" for k in range(9)]+[f"s{x}" for x in W]
rows={}
for x in Vs:
    r0=[f"{a[x]}" if x in a else L(x)]
    for k,e in enumerate(WE):
        r0.append(str(lam[e]) if e[0]==x else (f"g{k}/{q(lam[e])}" if e[1]==x else "0"))
    for y in W: r0.append(f"s{y}" if y==x else "0")
    rows[x]=r0
resid={x:" - ".join([f"h{x}"]+[f"{q(lam[e])}^2" for e in WE if e[0]==x]+[f"(g{k}/{q(lam[e])})^2" for k,e in enumerate(WE) if e[1]==x]) for x in W}
out=[]
out.append("theorem second_realization (p : V → ℝ)")
subst=dict()
import re
def full(t):
    for k,e in reversed(list(enumerate(WE))): t=re.sub(rf"\bg{k}\b",lambda m:gdef(e),t)
    for x in W: t=re.sub(rf"\bh{x}\b",lambda m:hL[x],t)
    return t
hyps=[(f"r{x}",full(resid[x])) for x in W]
for n,t in hyps: out.append(f"    ({n} : 0 < {t})")
out.append(f"    (hne : (0 - {L('v3')})^2 + {hL['u0']} ≠ ({L('u0')} - {L('v3')})^2) :")
out.append("    ¬ UniversallyRigid p := by")
for x in W: out.append(f"  obtain ⟨h{x}, eh{x}⟩ : ∃ t, t = {hL[x]} := ⟨_, rfl⟩")
for k,e in enumerate(WE): out.append(f"  obtain ⟨g{k}, eg{k}⟩ : ∃ t, t = {gdef(e)} := ⟨_, rfl⟩")
for x in W: out.append(f"  rw [{', '.join('← eh'+y for y in W if hL[y] in dict(hyps)['r'+x])}] at r{x}")
for x in W:
    ks=[k for k,e in enumerate(WE) if e[1]==x]
    if ks: out.append(f"  rw [{', '.join(f'← eg{k}' for k in ks)}] at r{x}")
out.append(f"  rw [← ehu0] at hne")
for x in W: out.append(f"  obtain ⟨s{x}, es{x}⟩ : ∃ t : ℝ, t^2 = {resid[x]} := ⟨_, Real.sq_sqrt r{x}.le⟩")
out.append("  intro hU")
out.append("  let f : V → Fin 17 → ℝ := fun x => match x with")
for x in Vs: out.append(f"    | {pat(x)} => ![{', '.join(rows[x])}]")
out.append("  have key : ∀ x y, (∑ k, (f x k - f y k)^2 = (p x - p y)^2) →")
out.append("      dist (WithLp.toLp 2 (f x) : EuclideanSpace ℝ (Fin 17)) (WithLp.toLp 2 (f y)) = |p x - p y| := by")
out.append("    intro x y h\n    rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs, ← h]\n    simp [Real.dist_eq, sq_abs]")
for n,(x,y) in enumerate(E):
    used=[f"es{z}" for z in (x,y) if z in a]
    out.append(f"  have e{n} : ∑ k, (f ({pat(x)}) k - f ({pat(y)}) k)^2 = ({L(x)} - {L(y)})^2 := by")
    out.append("    simp only [f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]")
    if x in a and y in a:
        k=[i for i,e in enumerate(WE) if set(e)=={x,y}][0]
        l=2
        out.append(f"    linear_combination {' + '.join(used)} - 2 * eg{k}")
    elif used:
        z=x if x in a else y
        out.append(f"    linear_combination es{z} + eh{z}")
    else: out.append("    ring")
out.append("""  have hq := hU 17 (by norm_num) (fun x => WithLp.toLp 2 (f x)) (by
    intro x y hxy
    apply key
    rcases hxy with ⟨-, h | h⟩
    · cases h""")
def cs(rev):
    s=[]
    fam=[("vv",[(f"v{i}",f"v{(i+1)%5}") for i in range(5)]),("uvm",[(f"u{i}",f"v{(i-1)%5}") for i in range(5)]),("uvp",[(f"u{i}",f"v{(i+1)%5}") for i in range(5)]),("uw",[(f"u{i}","w") for i in range(5)])]
    for nme,es in fam:
        idx=[E.index(e) for e in es]
        t="first | "+" | ".join((f"exact e{i}" if not rev else f"exact swap e{i}") for i in idx)
        s.append(f"      case {nme} i => fin_cases i <;> {t}")
    return "\n".join(s)
out.append(cs(False)); out.append("    · cases h"); out.append(cs(True)[0:]+")")
out.append("""  apply hne
  have h1 := hq (.u 0) (.v 3)
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs, Real.sqrt_inj (by positivity) (by positivity)] at h1
  simp only [Real.dist_eq, sq_abs, f, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty] at h1
  linear_combination h1 - esu0""")
p0="\n".join(f"  | {pat(x)} => {p[x]}" for x in Vs)
head='''import Mathlib

namespace Swarm

/-- The eleven vertices `w, u_0, …, u_4, v_0, …, v_4` of the Grötzsch graph
(indices are taken modulo 5). -/
inductive V : Type
  | w : V
  | u : Fin 5 → V
  | v : Fin 5 → V

/-- The four families of edges of the Grötzsch graph, each listed in one direction:
`v_i v_{i+1}`, `u_i v_{i-1}`, `u_i v_{i+1}`, `u_i w`, with `i` modulo 5
(addition and subtraction in `Fin 5` are modulo 5). -/
inductive Arc : V → V → Prop
  | vv (i : Fin 5) : Arc (.v i) (.v (i + 1))
  | uvm (i : Fin 5) : Arc (.u i) (.v (i - 1))
  | uvp (i : Fin 5) : Arc (.u i) (.v (i + 1))
  | uw (i : Fin 5) : Arc (.u i) .w

/-- The Grötzsch graph, a simple graph with 11 vertices and 20 edges. -/
def groetzsch : SimpleGraph V := SimpleGraph.fromRel Arc

/-- A realization `p` of the Grötzsch graph on the line is generic if its eleven coordinates
are algebraically independent over `ℚ`. -/
def Generic (p : V → ℝ) : Prop := AlgebraicIndependent ℚ p

/-- A realization `p` of the Grötzsch graph on the line is universally rigid if every
realization `q` in any Euclidean space `ℝ^D`, `D ≥ 1`, with the same edge lengths
(an equivalent framework) has the same distance between every pair of vertices
(is congruent to `p`). -/
def UniversallyRigid (p : V → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ q : V → EuclideanSpace ℝ (Fin D),
    (∀ x y, groetzsch.Adj x y → dist (q x) (q y) = |p x - p y|) →
      ∀ x y, dist (q x) (q y) = |p x - p y|

/-- The question of Jordán and Nguyen, left open by Dantas e Moura, Jordán and Silverman,
"On generic universal rigidity on the line", arXiv:2305.14027, Section 2: is the Grötzsch graph
generically universally rigid in `ℝ^1`, that is, is every generic realization of it on the line
universally rigid? Below, this statement is disproved. -/
def Statement : Prop := ∀ p : V → ℝ, Generic p → UniversallyRigid p

theorem swap {n : ℕ} {a b : Fin n → ℝ} {c d : ℝ} (h : ∑ k, (a k - b k)^2 = (c - d)^2) :
    ∑ k, (b k - a k)^2 = (d - c)^2 := by
  rw [← neg_sub c d, neg_sq, ← h]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `V` as a finite type. -/
def vEquiv : V ≃ Option (Fin 5 ⊕ Fin 5) where
  toFun | .w => none | .u i => some (.inl i) | .v i => some (.inr i)
  invFun | none => .w | some (.inl i) => .u i | some (.inr i) => .v i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance : Finite V := Finite.of_equiv _ vEquiv.symm

/-- There is some generic realization. -/
theorem exists_generic : ∃ t : V → ℝ, AlgebraicIndependent ℚ t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hc := hs.isAlgebraic
    have h1 : Cardinal.mk (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ≤ Cardinal.aleph0 := by
      have : Countable (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        have : Countable (MvPolynomial s ℚ) := by
          rw [← Cardinal.mk_le_aleph0_iff]
          exact (MvPolynomial.cardinalMk_le_max).trans (by simp)
        exact (AlgHom.rangeRestrict_surjective _).countable
      exact Cardinal.mk_le_aleph0_iff.mpr this
    have h2 := Algebra.IsAlgebraic.cardinalMk_le_max
      (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
    rw [Cardinal.mk_real] at h2
    exact absurd (h2.trans (max_le h1 le_rfl)) (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨e⟩ : Nonempty (V ↪ s) := by
    cases nonempty_fintype V
    exact ⟨(Fintype.equivFin V).toEmbedding.trans
      ((Fin.valEmbedding).trans (Infinite.natEmbedding s))⟩
  exact ⟨fun x => e x, hs.1.comp e e.injective⟩

/-- Rational affine changes of the coordinates keep algebraic independence. -/
theorem generic_affine {t : V → ℝ} (ht : AlgebraicIndependent ℚ t) (r : V → ℚ) {c : ℚ}
    (hc : c ≠ 0) : AlgebraicIndependent ℚ (fun x => (r x : ℝ) + c * t x) := by
  let φ : MvPolynomial V ℚ →ₐ[ℚ] MvPolynomial V ℚ :=
    MvPolynomial.aeval fun x => MvPolynomial.C (r x) + MvPolynomial.C c * MvPolynomial.X x
  let ψ : MvPolynomial V ℚ →ₐ[ℚ] MvPolynomial V ℚ :=
    MvPolynomial.aeval fun x => MvPolynomial.C c⁻¹ * (MvPolynomial.X x - MvPolynomial.C (r x))
  have h1 : ψ.comp φ = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro x
    have : (MvPolynomial.C c * MvPolynomial.C c⁻¹ : MvPolynomial V ℚ) = 1 := by
      rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1]
    simp only [φ, ψ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    linear_combination (MvPolynomial.X x - MvPolynomial.C (r x)) * this
  have h2 : MvPolynomial.aeval (R := ℚ) (fun x => (r x : ℝ) + c * t x)
      = (MvPolynomial.aeval t).comp φ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [φ]
  rw [AlgebraicIndependent, h2, AlgHom.coe_comp]
  refine Function.Injective.comp ht ?_
  intro a b hab
  have := congrArg ψ hab
  simpa only [← AlgHom.comp_apply, h1, AlgHom.id_apply] using this

/-- Generic realizations are dense: there is one in every neighbourhood of a rational point. -/
theorem exists_generic_near (r : V → ℚ) {P : (V → ℝ) → Prop}
    (hP : ∀ᶠ p in nhds (fun x => (r x : ℝ)), P p) : ∃ p, Generic p ∧ P p := by
  obtain ⟨t, ht⟩ := exists_generic
  have h1 : Filter.Tendsto (fun n : ℕ => fun x => (r x : ℝ) + ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) * t x)
      Filter.atTop (nhds (fun x => (r x : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro x
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (t x)
    have h' := h.const_add (r x : ℝ)
    simpa using h'
  obtain ⟨n, hn⟩ := (h1.eventually hP).exists
  exact ⟨_, generic_affine ht r (by positivity), hn⟩

/-- The rational position near which the counterexamples lie. -/
def p0 : V → ℚ
'''+p0+'''

set_option maxHeartbeats 4000000 in
/-- The explicit second realization in `ℝ^17`, valid for every `p` satisfying seven strict
inequalities; the vertices `w, u_2, u_4, v_3` stay on the line and the others leave it. -/
'''
tail='\n\ntheorem solution : ¬ Statement := by\n  intro hS\n'
allh=hyps+[("hne",None)]
tail+="  have hP : ∀ᶠ p in nhds (fun x => (p0 x : ℝ)), ¬ UniversallyRigid p := by\n"
for n,t in hyps:
    tail+=f"    have {n} : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), 0 < {t} := by\n      have hc : Continuous fun p : V → ℝ => {t} := by fun_prop\n      refine hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)\n      norm_num [p0]\n"
t=f"(0 - {L('v3')})^2 + {hL['u0']} - ({L('u0')} - {L('v3')})^2"
tail+=f"    have hne : ∀ᶠ p : V → ℝ in nhds (fun x => (p0 x : ℝ)), {t} < 0 := by\n      have hc : Continuous fun p : V → ℝ => {t} := by fun_prop\n      refine hc.continuousAt.tendsto.eventually (gt_mem_nhds ?_)\n      norm_num [p0]\n"
hs=" ".join(n for n,_ in hyps)
tail+=f"    filter_upwards [{', '.join(n for n,_ in hyps)}, hne] with p {hs} hne\n    exact second_realization p {hs} (fun h => by linarith)\n"
tail+="  obtain ⟨p, hg, hp⟩ := exists_generic_near p0 hP\n  exact hp (hS p hg)\n\nend Swarm\n"
open("solution.lean","w").write(head+"\n".join(out)+tail)
