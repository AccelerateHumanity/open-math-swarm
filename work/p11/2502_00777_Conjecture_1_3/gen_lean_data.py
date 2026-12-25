"""Prints the last part of solution.lean (root tables, braid-move certificates) for H3 and F4;
the order of the final theorems was changed by hand."""
import sys
from math import sqrt
phi=(1+sqrt(5))/2
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]+a[1]*b[1], a[0]*b[1]+a[1]*b[0]+a[1]*b[1])
def out(nm,cm,M,ent,w0,parts):
    n=len(M); Z=(0,0)
    C=[[(2,0) if i==j else Z for j in range(n)] for i in range(n)]
    for (i,j),(x,y) in ent.items(): C[i][j]=x; C[j][i]=y
    def refl(i,v):
        c=Z
        for j in range(n): c=add(c,mul(v[j],C[j][i]))
        return tuple(add(v[j],(-c[0],-c[1])) if j==i else v[j] for j in range(n))
    simp=[tuple((1,0) if i==j else Z for j in range(n)) for i in range(n)]
    S=set(simp); L=list(simp)
    for v in L:
        for i in range(n):
            u=refl(i,v)
            if u not in S: S.add(u); L.append(u)
    val=lambda v:sum(a+b*phi for a,b in v)
    pos=simp+[v for v in L if val(v)>0 and v not in simp]; H=len(pos)
    roots=pos+[tuple((-a,-b) for a,b in v) for v in pos]; ix={v:k for k,v in enumerate(roots)}
    assert len(ix)==len(L)==2*H
    T=[sum(ix[refl(i,v)]*64**k for k,v in enumerate(roots)) for i in range(n)]
    alt=lambda i,j,m:[ (j if (m-1-k)%2==0 else i) for k in range(m)]  # ends with j
    def toend(w,i):
        """moves turning reduced w (with right descent i) into a word ending in i"""
        w=list(w); mv=[]
        if w[-1]==i: return w,mv
        j=w[-1]; m=M[i][j]
        cur=w; a,b=i,j
        for k in range(1,m):         # last k letters are correct; fix letter k+1
            want=i if k%2==1 else j
            h,mm=toend(cur[:len(cur)-k],want); mv+=mm; cur=h+cur[len(cur)-k:]
        p=len(cur)-m; assert cur[p:]==alt(i,j,m)
        mv.append((p,i,j)); return cur[:p]+alt(j,i,m),mv
    assert len(w0)==H
    Ls=[toend(w0,i)[1] for i in range(n)]
    f=lambda mv:"["+", ".join(map(str,mv))+"]"
    print(f"""
/-! ### Type {cm} -/

/-- Reflection tables of type {cm} (roots `0..{H-1}` positive, `x + {H}` is minus `x`). -/
def {nm}Tab : Fin {n} → ℕ :=
  ![{(','+chr(10)+'    ').join(map(str,T))}]

/-- The root system of type {cm}. -/
def {nm}Model : RootModel CoxeterMatrix.{cm} where
  N := {2*H}
  f i := Function.Involutive.toPerm (look {2*H} ({nm}Tab i)) 
    (by unfold Function.Involutive; revert i; decide +kernel)
  neg x := decide ({H} ≤ x.val)
  α := ![{', '.join(map(str,range(n)))}]
  invol := by decide +kernel
  liftable := by decide +kernel
  hneg := by decide +kernel

lemma {nm}_finite : Finite CoxeterMatrix.{cm}.Group :=
  finite_of_longest {nm}Model CoxeterMatrix.{cm}.toCoxeterSystem
    {w0} (by decide +kernel)
    ![{(','+chr(10)+'      ').join(map(f,Ls))}] (by decide +kernel)
""")
    w=sum(parts,[]); k=len(parts)
    s=f"IsAncestorDecomposition.nil"
    print(f"""/-- In type {cm} the element with reduced word `{w}` has involution length {k}. -/
theorem {nm}_involutionLength : IsInvolutionLength CoxeterMatrix.{cm}.toCoxeterSystem
    (CoxeterMatrix.{cm}.toCoxeterSystem.wordProd {w}) {k} := by
  refine ⟨{parts}.map CoxeterMatrix.{cm}.toCoxeterSystem.wordProd, ?_, rfl⟩""")
    for t in range(k):
        p=parts[t]; q=sum(parts[t+1:],[])
        L=[] if p==p[::-1] else [(0,p[1],p[0])]
        close = "" 
        print(f"  refine decomposition_cons {nm}Model _ {p} {q} _ {f(L)} (by decide) (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) ?_")
    print("  · rw [wordProd_nil]; exact .nil")
phi_=((0,-1),(0,-1))
out("h3","H₃",[[1,3,2],[3,1,5],[2,5,1]],{(0,1):((-1,0),(-1,0)),(1,2):phi_},[0,1,2]*5,[[1,2,1],[2,0],[1],[2]])
out("f4","F₄",[[1,3,2,2],[3,1,4,2],[2,4,1,3],[2,2,3,1]],{(0,1):((-1,0),(-1,0)),(1,2):((-2,0),(-1,0)),(2,3):((-1,0),(-1,0))},[0,1,2,3]*6,[[0,2],[1,3],[2],[1],[0]])
print("""
/-- Conjecture 1.3 fails for the Coxeter group of type `H₃`: rank `3`, involution length `4`. -/
theorem solution : ¬ Statement := by
  intro h
  have := h3_finite
  have := h ancestorConjecture_true (Fin 3) CoxeterMatrix.H₃.Group CoxeterMatrix.H₃
    CoxeterMatrix.H₃.toCoxeterSystem _ 4 h3_involutionLength
  simp at this

/-- The bound also fails for the Weyl group of type `F₄`: rank `4`, involution length `5`. -/
theorem f4_counterexample : Finite CoxeterMatrix.F₄.Group ∧
    IsInvolutionLength CoxeterMatrix.F₄.toCoxeterSystem
      (CoxeterMatrix.F₄.toCoxeterSystem.wordProd [0, 2, 1, 3, 2, 1, 0]) 5 ∧
    Nat.card (Fin 4) < 5 :=
  ⟨f4_finite, f4_involutionLength, by simp⟩

end Swarm""")
