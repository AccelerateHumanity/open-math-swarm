# builds part3.lean: statement, evaluation lemmas and the six counterexamples
M=4000
def series(ex):
    a=[1]
    for n in range(1,M): a.append(sum(s*a[n-e] for e,s in ex if e<=n))
    return a
ex=[]
for j in range(1,60):
    s=1 if j%2 else -1; ex+=[(j*(3*j-1)//2,s),(j*(3*j+1)//2,s)]
P=series(sorted(ex)); O=series([(j*j,2 if j%2 else -2) for j in range(1,64)])
exec(open('thresholds.py').read().split('T=[')[0].split('from math import comb')[1].split('\n',2)[2])
cases=[('p',3,4,2162),('p',4,5,3898),('pbar',1,9,2151),('pbar',2,8,1860),('pbar',2,11,3873),('pbar',3,6,1129)]
def tab(T): return "[["+"],\n   [".join(", ".join(r.split()) for r in T)+"]]"
out=open('part3_head.lean').read().replace('TABP',tab(TP)).replace('TABB',tab(TB))
for f,k,m,n in cases:
    A=P if f=='p' else O; N=n+2*m+k+1; J=1
    while J*(6*J+1)<N: J+=1
    s=1
    while 2**s<N: s+=1
    B=N if f=='p' else 2*N; c='certP' if f=='p' else 'certO'
    v="["+",\n   ".join(map(str,A[n:N]))+"]"
    nm=f"{f}_{k}_{m}"
    out+=f"""
/-- values of `{f}` from `{n}` to `{N-1}` -/
def vals_{nm} : List ℕ :=
  {v}

lemma cert_{nm} : {c} {B} {N} {J} {s} {n} vals_{nm} = true := by decide +kernel

/-- `L_{m}(Δ^{k} {f})({n}) < 0` -/
theorem fail_{nm} : laguerre {m} ((fwdDiff 1)^[{k}] {f}) {n} < 0 :=
  neg_of_vals {f} {k} {m} {n} vals_{nm}
    (fun i hi => {c}_spec _ _ _ _ _ _ cert_{nm} (by norm_num) (by norm_num) (by decide) i
      (lt_of_le_of_lt hi (by decide)))
    (by decide +kernel)
"""
out+=open('part3_tail.lean').read()
open('part3.lean','w').write(out)
